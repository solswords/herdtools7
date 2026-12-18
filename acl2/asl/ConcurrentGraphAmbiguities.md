# Differences between ASLv1 execution graphs in Herd and the ASL reference semantics

Source baseline: herdtools7 `db9ca08c83`, development ASLv1 assignment rules. The observations concern a single concrete execution, before applying a memory model. “Herd” below means the ASL interpreter instantiated with the Herd event backend.

## Reproducing the observations

Each ASL block is a complete program. Save it as `case.asl`. Native execution checks the language outcome. To inspect the Herd events, wrap the same declarations in an ASL litmus test. From a configured herdtools7 checkout:

```sh
aslref case.asl
{
  printf 'ASL Example\n\n{}\n\n'
  sed 's/^func main()/func probe()/' case.asl
  cat <<'ASL'
func main() => integer
begin
    let kept = probe();
    return 0;
end;
ASL
} > case.litmus
mkdir -p graphs
herd7 -show all -showevents all -o graphs case.litmus
```

The wrapper satisfies the Herd ASL frontend’s zero-return requirement. The events of the example’s original main function now have scope `probe`. Compare event identities, values, and **direct labeled dependencies**. A path through another event establishes order but need not supply the direct data edge required by the formal graph. DOT renderers may suppress redundant edges; inspect the event relation before reduction when checking such edges. [Existing ASL litmus format](../../herd/tests/instructions/ASL/data-return-02.litmus)

## Graph construction

### Branch events on control flow

An ASL program sets a local variable `x` to 1 and tests whether it equals 1 before returning its value. In the specification, reading `x` for the test produces an event. Control-dependency edges connect that event to the events in the chosen block, including the second read of `x` for the return. Herd also emits a distinct event labeled `Branching((x == 1))` for the decision itself. The same choice helper handles loop tests, so this difference can recur each time a loop evaluates its condition.

[asllib/doc/asl.spec, lines 9163–9169](../../asllib/doc/asl.spec#L9163)

```
    v =: nvbool(b);
    s' := if b then s1 else s2;
    case continuing {
      eval_block(env1, s') -> Continuing(g2, new_env) | DynErrorConfig(), DivergingConfig();
      new_g := ordered_ctrl(g1, g2);
      --
      Continuing(new_g, new_env);
```

[asllib/Interpreter.ml, lines 228–230](../../asllib/Interpreter.ml#L228)

```
  let choice_with_branch_effect_msg ~pos env m_cond msg v1 v2 kont =
    choice ~pos env m_cond v1 v2 >>= fun v ->
    B.commit msg >>*= fun () -> kont v
```

[herd/ASLSem.ml, lines 373–374](../../herd/ASLSem.ml#L373)

```
    let commit (ii, poi) msg =
      M.mk_singleton_es (Act.Branching msg) (use_ii_with_poi ii poi)
```

```asl
func main() => integer
begin
    let x = 1;
    if x == 1 then
        return x;
    end;
    return 0;
end;
```

#### Analysis

**Herd's branching nodes are missing from the specification.** Not a bug in either, but presumably Herd has a reason for adding branch nodes and so perhaps these should be added to the spec.

### Simple conditional expressions pass the guard to the consumer

Consider a function that returns 2 if `x` equals 1 and returns 3 otherwise. Reading `x` contributes an event to the condition, but evaluating either integer literal produces no events. Under the specification, the conditional takes its output events from the selected arm. The read of `x` is therefore present in the graph, but supplies no data edge to the write of the function’s return value. Herd evaluates this simple conditional through its ternary operation and records a data edge from the read of `x` to that write. Short-circuit boolean expressions lowered to simple conditionals can show the same difference.

[asllib/doc/asl.spec, lines 2706–2712](../../asllib/doc/asl.spec#L2706)

```
    eval_expr(env, e_cond) -> ResultExpr((v_cond, g1), env1);
    v_cond =: nvbool(b);
    e_next := if_then_else(b, e1, e2);
    eval_expr(env1, e_next) -> ResultExpr((v, g2), new_env);
    g := ordered_ctrl(g1, g2);
    --
    ResultExpr((v, g), new_env);
```

[asllib/Interpreter.ml, lines 612–621](../../asllib/Interpreter.ml#L612)

```
        if is_simple_expr e1 && is_simple_expr e2 then
          let*= v_cond = m_cond in
          let* v =
            (* The calls to [eval_expr_sef] are safe because [is_simple_expr]
               implies [is_pure]. *)
            B.ternary v_cond
              (fun () -> eval_expr_sef env1 e1)
              (fun () -> eval_expr_sef env1 e2)
          in
          return_normal (v, env1)
```

```asl
func main() => integer
begin
    let x = 1;
    return if x == 1 then 2 else 3;
end;
```

#### Analysis

**The specification leaves a real dependence unrepresented.** Changing `x` can change the returned value from 2 to 3. Yet the specified graph contains neither a control edge nor a data edge from the read of `x` to the return write: the chosen literal has no events and leaves no outputs. Herd captures the influence on the result, which makes sense if the graph is intended to track what determines a value. Calling that influence a *data* dependency is a separate choice with consequences for memory-model consumers. I would clarify how selection contributes to a result’s dependencies and require the ternary optimization and the general conditional to implement the same rule.

### Ordered data composition targets the inputs of the right graph

Updating element `i` of an array `a` involves three storage events in this example. The interpreter reads `i` to determine the destination, reads the old array to preserve its other element, and writes the updated array. The specification composes the graph for preparing the destination with the graph for performing the update. Its definition of ordered composition adds a direct data edge from the index read to every event in the update, including the final write. Herd connects the index read to the old-array read, which in turn feeds the write. That path preserves their order, but the direct data edge from the index read to the write is absent.

[asllib/doc/asl.spec, lines 9112–9118](../../asllib/doc/asl.spec#L9112)

```
    eval_expr(env, re) -> ResultExpr((v, g1), env1);
    eval_and_rewrite_lexpr(env1, le) -> (le', g2);
    m := (v, g1);
    eval_lexpr(env1, le', m) -> ResultLexpr(g3, new_env);
    new_g := ordered_data(g2, g3);
    --
    Continuing(new_g, new_env);
```

[asllib/doc/Semantics.tex, lines 272–275](../../asllib/doc/Semantics.tex#L272)

```
the ordered composition $\ordered{S_1}{l}{S_2}$ is defined as follows:
\[
  \ordered{S_1}{l}{S_2} \triangleq (N_1 \cup N_2,\ E_1 \cup E_2 \cup (O_1 \cartimes \{l\} \cartimes N_2),\ O_2) \enspace.
\]
```

[herd/eventsMonad.ml, lines 271–271](../../herd/eventsMonad.ml#L271)

```
    let asl_data s f = data_comp E.data_po_seq s f
```

[herd/event.ml, lines 1535–1537](../../herd/event.ml#L1535)

```
    let data_po_seq es1 es2 =
      let r = data_comp minimals sequence_data_output es1 es2 in
      Some
```

```asl
func main() => integer
begin
    var a: array[[2]] of integer;
    let i = 1;
    a[[i]] = 7;
    return a[[1]];
end;
```

#### Analysis

**The whole-array write consumes both inputs.** The [definition of data dependency](../../asllib/doc/Semantics.tex#L219) describes one effect handing its data to another. Here the [array update](../../asllib/doc/asl.spec#L3446) reads the whole array from a fixed location. The index determines which element `set_index` replaces. The read would need the index if it accessed an individually addressed element. With a whole-array read, changing the index leaves both the location and the value read unchanged.

Herd's path through the array read preserves reachability from the index to the write. This can suffice for a consumer computing transitive closure. But the intermediate edge also introduces dependencies into other computations. For example, in `a[[i]] = next();`, let `next` assign 1 to global `i` and return 7. The index read observes 1. Herd gives that read a data edge back to the write of 1 inside `next`. The [ordinary assignment rule](../../asllib/doc/asl.spec#L9112) also produces that edge because the right-hand graph is part of `g3`.

For a single destination, combining the selector graph with the replacement graph in parallel before applying the update would send both directly to the write along with the old array. For destructuring, each selector should travel with its own destination. Preparing all destinations before any writes still matters when an earlier target overwrites a later target's index.

### An event-free right operand can retain an earlier output

A declaration initializes `y` by reading `x` and checking that its value lies between 0 and 5. The bounds are constants, so the check itself performs no storage accesses. Under the specification, the graph of a successful conversion contains the read of `x` and takes its output events from the subsequent type check. With no output from that check, the conversion supplies no data edge to the write of `y`. Herd preserves the earlier read as an output of the conversion and draws that edge.

[asllib/doc/asl.spec, lines 2860–2866](../../asllib/doc/asl.spec#L2860)

```
    eval_expr(env, e1) -> ResultExpr((v, g1), new_env);
    is_val_of_type(env, v, t) -> (b, g2);
    case okay {
      b = True;
      g := ordered_data(g1, g2);
      --
      ResultExpr((v, g), new_env);
```

[asllib/Interpreter.ml, lines 523–527](../../asllib/Interpreter.ml#L523)

```
    | E_ATC (e1, t) ->
        let** v, new_env = eval_expr env e1 in
        let* b = is_val_of_type e1 env v t in
        (if b then return_normal (v, new_env)
         else
```

[herd/event.ml, lines 1213–1215](../../herd/event.ml#L1213)

```
          let out2 = get_output es2 in
          if EventSet.is_empty out2 then Some out
          else Some out2 in
```

```asl
func main() => integer
begin
    var x: integer = 3;
    let y = x as integer{0..5};
    return y;
end;
```

#### Analysis

**Herd’s behavior makes more sense for a successful conversion.** The value assigned to `y` is the value read from `x`. Replacing a dynamically evaluated bound with an equivalent constant should not erase that value flow. The conversion rule should preserve the operand’s contribution to the result while separately accounting for any events needed to check the type. This calls for a local change to the conversion rule.

### A throwing callee retains its formal-binding prefix

A caller passes 4 to a procedure whose parameter is named `x`. The procedure immediately throws an exception carrying 7, and the caller catches it. Binding the argument writes 4 to `x`, although the exception uses only a literal. Under the specification’s rule for abrupt completion, a throwing body propagates its throwing configuration directly. The normal subprogram rule that combines the parameter bindings with the body never reaches its conclusion. Herd sequences the bindings before the body and retains the write to `x` in the execution graph that reaches the handler.

[asllib/doc/ASLFormal.tex, lines 858–860](../../asllib/doc/ASLFormal.tex#L858)

```
If the transition results in the first of the alternative output \configurationsterm{}, the following premises are considered.
However, if the result is the second, short-circuit output \configurationterm{}, then the following premises are ignored
and the conclusion transitions into the short-circuit output \configurationterm{}.
```

[asllib/doc/asl.spec, lines 10440–10448](../../asllib/doc/asl.spec#L10440)

```
  case returning {
    eval_stmt(env3, func_body) -> Returning((vs, body_g), body_env);
    match_func_res(Returning((vs, body_g), body_env)) -> ResultCall((res_vs, new_genv), res_g)
      @math_layout [_];
  }
  case continuing {
    eval_stmt(env3, func_body) -> Continuing(body_g, body_env);
    match_func_res(Continuing(body_g, body_env)) -> ResultCall((res_vs, new_genv), res_g)
      @math_layout [_];
```

[asllib/Interpreter.ml, lines 1692–1697](../../asllib/Interpreter.ml#L1692)

```
           List.fold_left2 declare_arg (return env1) arg_names args
           |: SemanticsRule.AssignArgs
         in
         let param_names = List.map fst param_decls in
         let*| env3 = List.fold_left2 declare_arg env2 param_names params in
         let**| res = eval_stmt env3 body in
```

```asl
type Signal of exception {payload: integer};
func fail(x: integer)
begin
    throw Signal {payload = 7};
end;

func main() => integer
begin
    try
        fail(4);
    catch
        when Signal => return 1;
    end;
    return 0;
end;
```

#### Analysis

**Herd’s retention of earlier events makes more sense.** Binding the argument is work the call has already performed by the time its body throws. Dropping an unused parameter write has little visible effect here, but the same propagation convention can lose a shared access from an earlier premise. An abnormal result should carry the accumulated execution prefix and skip the premises that would have followed the throw.

### An unmatched catcher repeats the protected block

When an exception passes through a try statement with no matching catcher and
no otherwise clause, the outer handler should see the original throw. The
specification carries the same graph `sg` from premise to conclusion.
[CatchNone](../../asllib/doc/asl.spec#L4381)

```
  case catch_none {
    s_m =: Throwing(v, v_ty_name, sg, env_throw);
    otherwise_opt = none;
    find_catcher(v_ty_name, catchers) -> none;
    --
    Throwing(v, v_ty_name, sg, env_throw)
```

ASLRef first runs the protected computation `s_m` to inspect its outcome.
Its unmatched arm then returns that computation to the backend for execution
a second time. [ASLRef catcher dispatch](../../asllib/Interpreter.ml#L1550)

```ocaml
    B.bind_seq s_m @@ function
    (* ... *)
            | None -> s_m |: SemanticsRule.CatchNone))
```

```asl
type Signal of exception {x: integer};
type Other of exception {x: integer};

func main() => integer
begin
    try
        try
            throw Signal {x = 1};
        catch
            when Other => return 0;
        end;
    catch
        when e: Signal => return 1;
    end;
    return 2;
end;
```

#### Analysis

**The specification preserves the execution history correctly.** The source
executes one explicit throw. Herd emits two synthetic exception writes to
distinct locations and the named handler reads the second. Any accesses
earlier in the protected block can also appear twice. Returning the already
evaluated throwing outcome from the unmatched arm preserves the original
location and avoids repeating those effects.

### Global declarations emit an initialization write

A program declares a global integer `g` with initial value 3 and later reads it in its main function. In the specification, evaluating the literal 3 produces an empty graph. Declaring `g` installs that value in the environment, and global initialization adds only the events from evaluating the initializer. The program’s first access event for `g` is consequently the read in main. The executable initializer also invokes the backend’s write hook, so Herd records a write of 3 to `g` before that read.

[asllib/doc/asl.spec, lines 4659–4664](../../asllib/doc/asl.spec#L4659)

```
    envm =: (env, g1);
    eval_expr(env, e) -> ResultExpr((v, g2), env2);
    declare_global(name, v, env2) -> env3;
    g := ordered_po(g1, g2);
    eval_globals(decls', (env3, g)) -> (new_env, new_g);
    --
```

[asllib/Interpreter.ml, lines 320–325](../../asllib/Interpreter.ml#L320)

```
        in

        let scope = B.Scope.global ~init:true in
        let* () = B.on_write_identifier name scope v in
        let env3 = IEnv.declare_global name v env2 in
        return env3
```

```asl
var g: integer = 3;

func main() => integer
begin
    return g;
end;
```

#### Analysis

**I favor Herd’s explicit write if the graph must explain where reads obtain their initial values.** It gives the first read of `g` a source with a location and a value. The specification’s environment-only declaration is also coherent if the memory model supplies initial values independently. The specification should identify which component owns initialization so that the initial value has exactly one source.

### Multi-field collection writes carry extracted values

A collection has a two-bit field named `hi` and a one-bit field named `lo`. Assigning the three-bit value `'101'` to the two fields together stores `'10'` in `hi` and `'1'` in `lo`. Both implementations of the update agree on those stored bits. The written rule labels each field’s write event with the entire assignment value, so both events carry `'101'`. Herd labels each event with the bits stored in that field, giving the two events different values and widths. If field-sized labels are intended, the operand passed to `write_identifier` in the rule needs revision.

[asllib/doc/asl.spec, lines 3496–3503](../../asllib/doc/asl.spec#L3496)

```
    denv.dynamic_envs_G.storage(base) =: record;
    assign_bitvector_fields(v, record, field_names, slices) -> record1;
    field_ids := list_map(f, field_names, concat(base, dot_str, f));
    INDEX(i, field_ids: write_identifier(field_ids[i], v) -> gs[i]);
    g_zero := parallel_graphs(gs);
    updated_storage := map_update(denv.dynamic_envs_G.storage, base, record1);
    new_gdenv := denv.dynamic_envs_G(storage: updated_storage);
    new_denv := denv(dynamic_envs_G: new_gdenv);
```

[asllib/Interpreter.ml, lines 985–994](../../asllib/Interpreter.ml#L985)

```
    | LE_SetCollectionFields (base, fieldnames, slices) ->
        let onwrite field_name m =
          let* v = m in
          let* () =
            let scope = B.Scope.global ~init:false in
            let id = collection_field_effect_var base field_name in
            B.on_write_identifier id scope v
          in
          return v
        in
```

```asl
var bank: collection {hi: bits(2), lo: bits(1)};

func main() => integer
begin
    bank.[hi, lo] = '101';
    return 0;
end;
```

#### Analysis

**Herd’s field-sized write values make more sense.** Each event names a particular storage location. A reader of the one-bit field can observe the one bit written there, whereas a three-bit value on that event cannot describe the contents of the location. The formal write rule should pair each field identifier with the same extracted value that the storage update installs there.

### A discard can drop the RHS graph

A program passes a local variable `x` to an identity function and discards the returned value. The specification first evaluates the call, including the read of the argument and the accesses inside the function. Assigning the result to a discard leaves storage unchanged and returns the graph produced by the call. In the executable interpreter, the expression graph is carried by a delayed computation. The discard returns the environment without consuming that computation, so the argument read and call events disappear from Herd’s graph. The later, independent read of `x` for the program’s own return remains visible.

[asllib/doc/asl.spec, lines 3406–3410](../../asllib/doc/asl.spec#L3406)

```
  case LEDiscard {
    le = LE_Discard;
    m =: (v, g);
    --
    ResultLexpr(g, env);
```

[asllib/Interpreter.ml, lines 1275–1281](../../asllib/Interpreter.ml#L1275)

```
    | S_Assign (le, re) ->
        let**| new_env =
          if not C.version_eac2_or_before then
            let*^ m, env1 = eval_expr env re in
            let* le' = eval_and_rewrite_lexpr le env1 in
            eval_prepared_lexpr s.version le' env1 m
          else
```

[asllib/Interpreter.ml, lines 904–905](../../asllib/Interpreter.ml#L904)

```
    (* Begin EvalLEDiscard *)
    | LE_Discard -> return_normal env |: SemanticsRule.LEDiscard
```

```asl
readonly func ident(x: integer) => integer
begin
    return x;
end;

func main() => integer
begin
    let x = 4;
    - = ident(x);
    return x;
end;
```

#### Analysis

**The specification makes more sense.** Discarding the result determines what happens after the expression has been evaluated. The identity call still reads its argument, and a more general call could write shared storage. The executable discard should retain the computation’s graph even when the destination requires no write.

### Normal procedure calls and bare return

A procedure writes 11 to a local variable named `marker` and then executes a bare return. Its caller goes on to return 7. Herd includes the write to `marker` and orders it before the caller’s return-value write. Two formal rules bear on this observation. Within the procedure, sequencing the declaration with an event-free return retains the declaration event but takes the sequence’s outputs from the return, leaving no output to order a later write. At the call boundary, the normal procedure-call statement explicitly yields an empty graph. Read literally, that second rule also removes the declaration event from the caller’s graph. Clarifying which procedure effects should escape a normal call would resolve both the event and ordering questions.

[asllib/doc/asl.spec, lines 9151–9158](../../asllib/doc/asl.spec#L9151)

```

  case SCall {
    s =: S_Call(call);
    eval_call(env, call.call_name, call.params, call.call_args) -> (_, new_env)
      @math_layout [_];
    --
    Continuing(empty_graph, new_env);
  }
```

[asllib/doc/Semantics.tex, lines 272–275](../../asllib/doc/Semantics.tex#L272)

```
the ordered composition $\ordered{S_1}{l}{S_2}$ is defined as follows:
\[
  \ordered{S_1}{l}{S_2} \triangleq (N_1 \cup N_2,\ E_1 \cup E_2 \cup (O_1 \cartimes \{l\} \cartimes N_2),\ O_2) \enspace.
\]
```

[asllib/Interpreter.ml, lines 1312–1316](../../asllib/Interpreter.ml#L1312)

```
    | S_Call { name; params; args } ->
        (* pass [params] and [args] as labelled arguments to avoid confusion *)
        let**| returned, env' = eval_call (to_pos s) name env ~params ~args in
        let () = assert (returned = []) in
        return_continue env' |: SemanticsRule.SCall
```

```asl
func work()
begin
    let marker = 11;
    return;
end;

func main() => integer
begin
    work();
    return 7;
end;
```

#### Analysis

**Herd makes more sense in preserving the procedure’s effects.** Replace the local `marker` with a global that the caller subsequently reads: an empty call graph would hide the write that explains that read. The specification should carry the body graph through normal procedure completion. It should also state which events order the caller’s continuation when a bare return contributes no event of its own. Preserving the body establishes which events occurred; it does not by itself settle every outgoing edge.

### Writes inside a function become control sources in its caller

The identity function below copies its argument into its return slot. The caller tests the returned value and reads `y` on success. The call rule constructs each result graph by reading the corresponding return slot. The conditional therefore gets a control edge from that read to the read of `y`. Herd also gives the write to `arg` and the write to the return slot direct control edges to the read of `y`.

[asllib/doc/asl.spec, lines 10379–10387](../../asllib/doc/asl.spec#L10379)

```
    eval_subprogram(env2', name, vparams, vargs) -> ResultCall((values_read, global), g)
      @math_layout [_];
    ( INDEX(i, values_read: read_value_from(values_read[i]) -> ms2[i]) )
      @math_layout ([_]);
    decr_pending_calls(global, name) -> genv2;
    new_denv := denv2(dynamic_envs_G: genv2);
    new_env := (tenv, new_denv);
    --
    (ms2, new_env);
```

[asllib/doc/asl.spec, lines 10546–10549](../../asllib/doc/asl.spec#L10546)

```
  vrf =: (v, id);
  read_identifier(id, v) -> g;
  --
  (v, g);
```

[asllib/doc/asl.spec, lines 2704–2711](../../asllib/doc/asl.spec#L2704)

```
  case ECond {
    e =: E_Cond(e_cond, e1, e2);
    eval_expr(env, e_cond) -> ResultExpr((v_cond, g1), env1);
    v_cond =: nvbool(b);
    e_next := if_then_else(b, e1, e2);
    eval_expr(env1, e_next) -> ResultExpr((v, g2), new_env);
    g := ordered_ctrl(g1, g2);
    --
```

Herd takes implicit control outputs from events maximal under intra-instruction causality. Program order between a local write and a later read of that location does not disqualify the write. Both writes consequently survive as control sources alongside the return read.

[herd/event.ml, lines 927–931](../../herd/event.ml#L927)

```
    let iico es =
      EventRel.union3
        es.intra_causality_data
        es.intra_causality_control
        es.intra_causality_order
```

[herd/event.ml, lines 1150–1152](../../herd/event.ml#L1150)

```
    let get_ctrl_output es = match es.ctrl_output with
    | None -> maximals es
    | Some o -> o
```

[herd/event.ml, lines 1678–1682](../../herd/event.ml#L1678)

```
    let bind_ctrl_sequence_data_po es1 es2 =
      let r =
        control_comp get_ctrl_output minimals sequence_data_output es1 es2
      in
      Some { r with partial_po = seq_partial_po es1 es2 }
```

```asl
func F(arg: integer) => integer
begin
    return arg;
end;

func main() => integer
begin
    let x = 3;
    let y = 5;
    return if F(x) == 3 then y else 0;
end;
```

#### Analysis

**The extra control edges look like a Herd bug.** The formal write would qualify even if the function ignored its argument and returned a constant. The return reads provide a natural boundary for both data and control dependencies. The specification separately leaves the callee graph `g` unused in the normal call rule. Retaining that graph for its effects need not expose every maximal event as a source for the caller's decision.

## Dynamic outcomes and a specification gap

### Array accesses outside the declared bounds

An array with two elements admits indices 0 and 1. The example reads it at index 2, held in a variable so that the check takes place during execution. The specification requires the dynamic error `DE_BI`, which native ASLRef reports. Herd initially constructs a candidate with a symbolic result for the read. When herd7 processes that candidate, it reports `Illegal arch operation Get[2] on {0,0} (User error)`. Thus the invalid access is diagnosed later and as a backend operation error. Setting the index to -1 exercises the lower bound. Replacing the return with `a[[i]] = 7; return 0;` exercises the corresponding write rule.

[asllib/doc/asl.spec, lines 7127–7132](../../asllib/doc/asl.spec#L7127)

```

  case error {
    binary_or(i < zero, i >= list_len(values));
    --
    DynamicError(DE_BI);
  }
```

[asllib/doc/asl.spec, lines 7148–7153](../../asllib/doc/asl.spec#L7148)

```
  case error {
    binary_or(i < zero, i >= list_len(values));
    --
    DynamicError(DE_BI);
  }
;
```

[herd/ASLSem.ml, lines 523–524](../../herd/ASLSem.ml#L523)

```
    let get_index i v = M.op1 (Op.ArchOp1 (ASLOp.GetIndex i)) v >>= unfreeze
    let set_index i v vec = M.op (Op.ArchOp (ASLOp.SetIndex i)) vec (freeze v)
```

```asl
func main() => integer
begin
    var a: array[[2]] of integer;
    var i: integer = 2;
    return a[[i]];
end;
```

#### Analysis

**The specification and native ASLRef give the more useful outcome.** Once the index and array length are concrete, ASL determines both that the access fails and which error it raises. A symbolic backend may defer the check until it knows the index, but resolving it should still produce the ASL dynamic error. Reporting an illegal backend operation obscures the distinction between an invalid ASL access and an unsupported backend operation.

### Out-of-range bitvector write

A four-bit word has positions 0 through 3. The example attempts to write a single bit at position 4. The specification requires the interpreter to check the largest destination position against the word’s length before constructing the updated value. Native ASLRef reports the specified dynamic error, `DE_BI`. Herd constructs a symbolic bitvector update, and full herd7 processing later reports `Illegal operation SliceSet[4] on '0000' and '1' (User error)`.

[asllib/doc/asl.spec, lines 7103–7107](../../asllib/doc/asl.spec#L7103)

```
    positions != empty_list;
    max_of_slices := list_map(s, slices, max_pos_of_slice(s));
    max_pos := list_max(max_of_slices);
    de_check(max_pos < list_len(dst_bits), DE_BI) -> True;
    pos_map := bindings_to_map(list_combine(positions, src_bits));
```

[herd/ASLSem.ml, lines 537–539](../../herd/ASLSem.ml#L537)

```
    let write_to_bitvector positions w v =
      let positions = Asllib.ASTUtils.slices_to_positions v_as_int positions in
      M.op (Op.ArchOp (ASLOp.BVSliceSet positions)) v w
```

```asl
func main() => integer
begin
    var word = '0000';
    var i: integer = 4;
    word[i] = '1';
    return 0;
end;
```

#### Analysis

**The specification and native ASLRef make more sense.** The destination width and selected position already determine that the update is invalid. Checking that condition at the ASL boundary gives the specified error and avoids constructing a write value for an operation that cannot complete. A backend that defers the check should preserve the same error classification.

### Zero-width bitvector read at the upper boundary

Reading zero bits from a four-bit word raises a boundary question: may the slice start at position 4, just past the last bit, when it selects no positions? Native ASLRef checks the start position and reports `DE_BI`. Herd returns an empty bitvector and completes. Starting at position 2 lets native ASLRef complete as well. The written rule distinguishes an empty list of slices from a list that selects at least one position. This example supplies one slice that selects zero positions, so neither case applies. The helper that computes a maximum position defines an answer for zero width, but the read rule cannot reach that helper for this input. The specification needs a case for a nonempty slice list with no selected positions before it can settle which behavior is intended.

[asllib/doc/asl.spec, lines 7048–7063](../../asllib/doc/asl.spec#L7048)

```
  case bitvector_empty {
    v =: nvbitvector(_);
    slices = empty_list;
    --
    nvbitvector(empty_list);
  }

  case bitvector_non_empty {
    v =: nvbitvector(bv);
    slices_to_positions(slices) -> positions;
    positions != empty_list;
    max_of_slices := list_map(s, slices, max_pos_of_slice(s));
    max_pos := list_max(max_of_slices);
    n := list_len(bv) - one;
    de_check(max_pos <= n, DE_BI) -> True;
    new_bits := list_map(j, positions, bv[n_to_n_pos(j)]);
```

[asllib/native.ml, lines 200–204](../../asllib/native.ml#L200)

```
      let start = as_int start and len = as_int len in
      if len == 0 then start else start + len - 1
    in
    List.fold_left (fun acc slice -> int_max acc (max_pos slice)) 0 slices

```

[asllib/native.ml, lines 214–218](../../asllib/native.ml#L214)

```
      match v with
      | NV_Literal (L_BitVector bv) ->
          if max_pos < Bitvector.length bv then bv
          else bad_index max_pos (Bitvector.length bv)
      | NV_Literal (L_Int i) -> Bitvector.of_z (max_pos + 1) i
```

[herd/ASLSem.ml, lines 532–535](../../herd/ASLSem.ml#L532)

```
    let read_from_bitvector ~loc:_ positions bvs =
      let positions = Asllib.ASTUtils.slices_to_positions v_as_int positions in
      let arch_op1 = ASLOp.BVSlice positions in
      M.op1 (Op.ArchOp1 arch_op1) bvs
```

```asl
func main() => integer
begin
    let word = '1101';
    let start = 4;
    let empty = word[start+:0];
    return 0;
end;
```

#### Analysis

**I favor Herd’s empty result at the one-past-end boundary, but the specification needs a new case.** A zero-width slice starting at the word’s width selects no bit outside the word. Allowing it also lets an expression for the remaining suffix work when the suffix length reaches zero. Native ASLRef’s stricter convention is defensible if every slice must start at an addressable bit. An explicit rule should distinguish a start exactly at the width from one beyond it, so the empty result does not accidentally license arbitrary start positions.

## Questionable dependencies prescribed by the specification

### A pattern subject supplies data to the computation of its bounds

The program compares `x` with a bound chosen by `p`. Reading `p` and then `lo` computes the bound independently of the value of `x`. Yet the specification data-orders the subject graph before the whole matcher. ASLRef similarly places the matcher inside a data bind. Herd therefore draws a data edge from the read of `x` to the read of `p`. The further direct edge to `lo` required by ordered composition is absent in Herd for the separate reason discussed under [ordered data composition](#ordered-data-composition-targets-the-inputs-of-the-right-graph).

[asllib/doc/asl.spec, lines 2832–2838](../../asllib/doc/asl.spec#L2832)

```
  case EPattern {
    e =: E_Pattern(e1, matcher);
    eval_expr(env, e1) -> ResultExpr((v1, g1), new_env);
    eval_pattern_matcher(env, v1, matcher) -> ResultPattern(v, g2);
    g := ordered_data(g1, g2);
    --
    ResultExpr((v, g), new_env);
```

[asllib/Interpreter.ml, lines 724–727](../../asllib/Interpreter.ml#L724)

```
    | E_Pattern (e, matcher) ->
        let** v1, new_env = eval_expr env e in
        let* v = eval_pattern_matcher env v1 matcher in
        return_normal (v, new_env) |: SemanticsRule.EPattern
```

```asl
func main() => integer
begin
    let x = 4;
    let p = TRUE;
    let lo = 4;
    let alt = 7;
    let matched = x IN {(if p then lo else alt)};
    return if matched then 1 else 0;
end;
```

#### Analysis

**The specification overstates the dependency.** The comparison consumes the subject and the computed bound. Changing the subject cannot affect which bound is read. Parallel composition would let both computations supply the Boolean result directly. It would also preserve the subject as a source when a literal pattern produces no events.

### A shared tuple read creates a program-order cycle

In `(a, b) = (x, 5)` the right-hand side reads `x` once. Herd orders that read before the write to `a` and also orders the write back before the very same read in raw program order. The specification gives each projection the same graph `g`. Writing the first variable makes its write the output of the first assignment. Sequencing that assignment before every node of the second therefore orders the first write before the shared read. The forward dependency in the formal graph is a data edge, so the formal cycle uses two labels.

[asllib/doc/asl.spec, lines 3436–3442](../../asllib/doc/asl.spec#L3436)

```
  case LEDestructuring {
    le =: LE_Destructuring(le_list);
    m =: (v, g);
    INDEX(i, le_list: get_index(i, v) -> r_vals[i]);
    vmlist := list_map(r_val, r_vals, (r_val, g));
    multi_assign(env, le_list, vmlist) -> ResultLexpr(new_g, new_env);
    --
```

[asllib/doc/asl.spec, lines 3430–3433](../../asllib/doc/asl.spec#L3430)

```
    write_identifier(name, v) -> g1;
    new_g := ordered_data(g, g1);
    --
    ResultLexpr(new_g, new_env);
```

[asllib/doc/asl.spec, lines 3540–3545](../../asllib/doc/asl.spec#L3540)

```
    lelist =: match_cons(le, lelist1);
    vmlist =: match_cons(vm, vmlist1);
    eval_lexpr(env, le, vm) -> ResultLexpr(g1, env1);
    multi_assign(env1, lelist1, vmlist1) -> ResultLexpr(g2, new_env);
    new_g := ordered_po(g1, g2);
    --
```

[asllib/doc/Semantics.tex, lines 272–275](../../asllib/doc/Semantics.tex#L272)

```
the ordered composition $\ordered{S_1}{l}{S_2}$ is defined as follows:
\[
  \ordered{S_1}{l}{S_2} \triangleq (N_1 \cup N_2,\ E_1 \cup E_2 \cup (O_1 \cartimes \{l\} \cartimes N_2),\ O_2) \enspace.
\]
```

ASLRef projects each component from the same computation `m` and sequences the assignments with a left fold.

[asllib/Interpreter.ml, lines 962–968](../../asllib/Interpreter.ml#L962)

```
    | LE_Destructuring le_list ->
        (* The index-out-of-bound on the vector are done either in typing,
           either in [B.get_index]. *)
        let n = List.length le_list in
        let nmonads = List.init n (fun i -> m >>= B.get_index i) in
        multi_assign_prepared ver env le_list nmonads
        |: SemanticsRule.LEDestructuring
```

[asllib/Interpreter.ml, lines 1725–1731](../../asllib/Interpreter.ml#L1725)

```
  and multi_assign_prepared ver env les monads : env maybe_exception m =
    let folder envm le vm =
      let**| env = envm in
      eval_prepared_lexpr ver le env vm
    in
    List.fold_left2 folder (return_normal env) les monads
    |: SemanticsRule.LEMultiAssign
```

```asl
func main() => integer
begin
    let x = 4;
    var a, b: integer;
    (a, b) = (x, 5);
    return a + b;
end;
```

#### Analysis

**Both constructions need to account for sharing.** Evaluate the right-hand side once, then order only the target updates. The separate loss of component precision follows directly from pairing every projected value with `g`. Even the write of the constant 5 depends on the read of `x`. Preserving component graphs would require a stronger representation than the single graph produced by the ordinary tuple rule.

[asllib/doc/asl.spec, lines 2791–2797](../../asllib/doc/asl.spec#L2791)

```
  case ETuple {
    e =: E_Tuple(es);
    eval_expr_list(env, es) -> ResultExprList((vs, g), new_env);
    v := NV_Vector(vs);
    --
    ResultExpr((v, g), new_env);
  }
```

### Arbitrary choices hide reads of their bounds

The allowable results of `choose` below come from two parameters. Changing their values can change the set of possible results. The specification computes a dynamic domain but explicitly returns an empty graph for a successful choice. Herd likewise records neither parameter read and hence neither data edge into the return write. Its symbolic backend creates a fresh variable without consulting the domain.

[asllib/doc/asl.spec, lines 2817–2824](../../asllib/doc/asl.spec#L2817)

```
  case EArbitrary {
    e =: E_Arbitrary(ty);
    dynamic_domain(env, ty) -> d;
    case okay {
      d =: disjoint_union(match_set(v),  d');
      --
      ResultExpr((v, empty_graph), env);
    }
```

[herd/ASLSem.ml, lines 211–212](../../herd/ASLSem.ml#L211)

```
    let v_unknown_of_type ~eval_expr_sef:(_: Asllib.AST.expr -> V.v M.t) _t =
      return (V.fresh_var ())
```

```asl
func choose(first: integer{0..7}, second: integer{0..7}) => integer
begin
    return ARBITRARY: integer{first, second};
end;

func main() => integer
begin
    return choose(3, 5);
end;
```

#### Analysis

**The empty graph is questionable for runtime bounds.** A graph of the dependencies of the choice can record both bounds as independent inputs. Their contribution is to the domain, so neither bound needs to supply data to the other. A semantics treating the choice as an external input can instead justify the empty graph, but still needs to ensure that the value is admissible. The quoted backend alone supplies no such constraint.
