open Printf

module AST = Asllib.AST

type graph_mode = Raw | Projected

type args = {
  mutable input : string option;
  mutable output : string option;
  mutable version : [ `ASLv0 | `ASLv1 ];
  mutable mode : graph_mode;
}

let default_args () =
  { input = None; output = None; version = `ASLv1; mode = Raw }

let parse_args () =
  let args = default_args () in
  let set_input file =
    match args.input with
    | None -> args.input <- Some file
    | Some _ ->
        raise
          (Arg.Bad
             "Only one input file is supported. Concatenate or patch files \
              before invoking aslgraph7.")
  in
  let speclist =
    Arg.align
      [
        ("-0", Arg.Unit (fun () -> args.version <- `ASLv0), " Parse input as ASLv0.");
        ("-1", Arg.Unit (fun () -> args.version <- `ASLv1), " Parse input as ASLv1 (default).");
        ("-o", Arg.String (fun s -> args.output <- Some s), "FILE Write dot output to FILE.");
        ( "--mode",
          Arg.Symbol
            ( [ "raw"; "projected" ],
              function
              | "raw" -> args.mode <- Raw
              | "projected" -> args.mode <- Projected
              | _ -> assert false ),
          "MODE Output mode: raw (default) or projected." );
      ]
  in
  let prog =
    if Array.length Sys.argv > 0 then Filename.basename Sys.argv.(0)
    else "aslgraph7"
  in
  let usage =
    sprintf
      "Generate a herd-style concurrency graph for an ASL program.\n\nUSAGE:\n  \
       %s [OPTIONS] FILE\n"
      prog
  in
  Arg.parse speclist set_input usage;
  match args.input with
  | Some input ->
      if Sys.file_exists input then args
      else raise (Arg.Bad (sprintf "Input file %S does not exist." input))
  | None -> raise (Arg.Bad "No input file supplied.")

let parser_config = Asllib.Builder.{ v0_use_split_chunks = true }

let parse_ast (version : Asllib.Builder.version_selector) file =
  match
    Asllib.Builder.from_file_multi_version ~parser_config version file
  with
  | Ok ast -> ast
  | Error err -> raise (Misc.Fatal (Asllib.Error.error_to_string err))

let enabled_variant = function Variant.ASL | Variant.Deps -> true | _ -> false

module TypeCheck = Asllib.Typing.Annotate (struct
  let check = Asllib.Typing.TypeCheckNoWarn
  let output_format = Asllib.Error.HumanReadable
  let print_typed = false
  let use_field_getter_extension = false
  let fine_grained_side_effects = false
  let use_conflicting_side_effects_extension = false
  let override_mode = Asllib.Typing.Permissive
end)

module Config = struct
  let verbose = 0
  let optace = OptAce.False
  let debug = Debug_herd.none
  let fault_handling = Fault.Handling.default
  let mte_precision = Precision.default
  let mte_store_only = false
  let variant = enabled_variant
  let endian = None
  let unroll = None
  let speedcheck = Speed.False
  let observed_finals_only = true
  let check_filter = true
  let maxphantom = None

  module PC = struct
    let debug = false
    let verbose = 0
    let dotcom = None
    let view = None
    let dotmode = PrettyConf.Plain
    let showevents = PrettyConf.AllEvents
    let texmacros = false
    let tikz = false
    let hexa = false
    let mono = false
    let fontname = None
    let fontsize = None
    let edgedelta = 5
    let penwidth = None
    let arrowsize = None
    let splines = None
    let overlap = None
    let sep = None
    let pad = None
    let margin = None
    let scale = 1.0
    let xscale = 1.0
    let yscale = 1.0
    let dsiy = 0.3
    let siwidth = 0.75
    let boxscale = 1.0
    let squished = false
    let graph = Graph.Cluster
    let showpo = true
    let relabel = false
    let withbox = false
    let labelbox = false
    let showthread = true
    let showlegend = true
    let showfinalrf = false
    let showinitrf = false
    let finaldotpos = (0.4, -0.3333)
    let initdotpos = (-0.4, 0.3333)
    let oneinit = true
    let initpos = None
    let threadposy = 0.6
    let showinitwrites = true
    let dotheader = None
    let brackets = true
    let showobserved = false
    let movelabel = false
    let fixedsize = false
    let edgeattrs = DotEdgeAttr.empty
    let doshow = StringSet.empty
    let unshow = StringSet.empty
    let noid = StringSet.empty
    let symetric = StringSet.empty
    let classes = None
    let showraw = StringSet.empty
    let extrachars = 0.0
    let shift = [||]
    let ptscale = 3.0
    let edgemerge = false
    let labelinit = true
    let variant = enabled_variant
  end
end

module GraphSem = ASLSem.Make (struct
  module C = Config
  let dirty = None
  let libfind _ = assert false
end)

module GraphInterpreterConfig = struct
  let unroll = match Config.unroll with None -> 4 | Some u -> u
  let recursive_unroll _ = Some 4
  let error_handling_time = Asllib.Error.Dynamic
  let empty_branching_effects_optimization = false
  let log_nondet_choice = false
  let display_call_stack_on_error = false
  let track_symbolic_path = true
  let bit_clear_optimisation = true
  module Instr = Asllib.Instrumentation.SemanticsNoInstr
end

module GraphBackend = struct
  module A = GraphSem.A
  module E = GraphSem.E
  module M = GraphSem.M
  module Act = GraphSem.Act
  module V = GraphSem.V
  module Scope = ASLBase.Scope

  type value = V.v
  type value_range = value * value
  type 'a m = 'a M.t
  type primitive = value m list -> value m list -> value m list m

  let ( let* ) = M.asl_data
  let ( and* ) = M.( >>| )
  let ( >>= ) = M.asl_data
  let return = M.unitT

  let aneutral = AArch64Annot.N
  let aexp = AArch64Explicit.Exp
  let areg_std = (aneutral, aexp, Access.REG)

  let debug_value = V.pp_v
  let is_undetermined = function V.Var _ -> true | V.Val _ -> false
  let v_of_int = V.intToV

  let as_constant = function
    | V.Val c -> c
    | V.Var id -> Constant.Frozen id

  let freeze_constant = function
    | V.Val c -> c
    | V.Var id -> Constant.Frozen id

  let v_unknown_of_type ~eval_expr_sef:(_ : AST.expr -> value m) _t =
    return (V.fresh_var ())

  let v_of_literal =
    let open AST in
    let open ASLScalar in
    let concrete v = Constant.Concrete v in
    let tr = function
      | L_Int i -> S_Int i |> concrete
      | L_Bool b -> S_Bool b |> concrete
      | L_BitVector bv -> S_BitVector bv |> concrete
      | L_Real f ->
          eprintf "real: %s\n%!" (Q.to_string f);
          Warn.fatal "Cannot use reals yet."
      | L_String s -> S_String s |> concrete
      | L_Label s -> S_Label s |> concrete
    in
    fun v -> V.Val (tr v)

  let v_to_z = function
    | V.Val (Constant.Concrete (ASLScalar.S_Int i)) -> Some i
    | _ -> None

  let v_to_label = function
    | V.Val (Constant.Concrete (ASLScalar.S_Label l)) -> l
    | v -> Warn.fatal "Cannot make a label out of value %s" (V.pp_v v)

  let v_as_int = function
    | V.Val (Constant.Concrete i) -> V.Cst.Scalar.to_int i
    | v -> Warn.fatal "Cannot concretise symbolic value %s as an int" (V.pp_v v)

  let logor v1 v2 =
    match (v1, v2) with
    | V.Val (Constant.Concrete (ASLScalar.S_BitVector bv)), v
      when Asllib.Bitvector.is_zeros bv ->
        return v
    | v, V.Val (Constant.Concrete (ASLScalar.S_BitVector bv))
      when Asllib.Bitvector.is_zeros bv ->
        return v
    | _ -> M.op Op.Or v1 v2

  let boolop herdop shortcut v1 v2 =
    match (v1, v2) with
    | V.Val (Constant.Concrete (ASLScalar.S_Bool b)), v
    | v, V.Val (Constant.Concrete (ASLScalar.S_Bool b)) ->
        return (shortcut b v)
    | _ -> M.op herdop v1 v2

  let concat v1 v2 =
    match (v1, v2) with
    | V.Val (Constant.Concrete (ASLScalar.S_BitVector bv)), v
      when Asllib.Bitvector.length bv = 0 ->
        return v
    | v, V.Val (Constant.Concrete (ASLScalar.S_BitVector bv))
      when Asllib.Bitvector.length bv = 0 ->
        return v
    | _ -> M.op (Op.ArchOp ASLOp.Concat) v1 v2

  let is_valid_trailing_bits z =
    let open Z in
    fits_int z && match to_int z with 1 | 2 | 4 | 8 -> true | _ -> false

  let binop_mod v1 v2 =
    match (v1, v2) with
    | ( (V.Val Constant.(Symbolic _) | V.Var _),
        V.Val (Constant.Concrete (ASLScalar.S_Int z)) )
      when is_valid_trailing_bits z ->
        return V.zero
    | _ -> M.op Op.Rem v1 v2

  let binop =
    let open AST in
    let v_true = V.Val (Constant.Concrete (ASLScalar.S_Bool true))
    and v_false = V.Val (Constant.Concrete (ASLScalar.S_Bool false)) in
    function
    | `AND -> M.op Op.And
    | `BAND -> boolop Op.And (fun b v -> if b then v else v_false)
    | `BEQ -> M.op Op.Eq
    | `BOR -> boolop Op.Or (fun b v -> if b then v_true else v)
    | `DIV -> M.op Op.Div
    | `MOD -> binop_mod
    | `DIVRM -> M.op (Op.ArchOp ASLOp.Divrm)
    | `XOR -> M.op Op.Xor
    | `EQ -> M.op Op.Eq
    | `GT -> M.op Op.Gt
    | `GE -> M.op Op.Ge
    | `LT -> M.op Op.Lt
    | `LE -> M.op Op.Le
    | `SUB -> M.op Op.Sub
    | `MUL -> M.op Op.Mul
    | `NE -> M.op Op.Ne
    | `OR -> logor
    | `ADD -> M.op Op.Add
    | `SHL -> M.op Op.ShiftLeft
    | `SHR -> M.op Op.ShiftRight
    | `BV_CONCAT -> concat
    | `BIC -> M.op Op.AndNot2
    | `STR_CONCAT -> M.op (Op.ArchOp ASLOp.StringConcat)
    | `POW -> M.op (Op.ArchOp ASLOp.Pow)
    | (`IMPL | `RDIV) as op ->
        Warn.fatal "ASL operation %s not yet implemented in aslgraph7."
          (Asllib.PP.binop_to_string op)

  let unop op =
    let open AST in
    match op with
    | BNOT -> M.op1 (Op.ArchOp1 ASLOp.BoolNot)
    | NEG -> M.op Op.Sub V.zero
    | NOT -> M.op1 Op.Inv

  let ternary = function
    | V.Val (Constant.Concrete (ASLScalar.S_Bool true)) -> fun m1 _ -> m1 ()
    | V.Val (Constant.Concrete (ASLScalar.S_Bool false)) -> fun _ m2 -> m2 ()
    | V.Val (Constant.Concrete _) as v ->
        Warn.fatal "ASL type error: got %s for a ternary." (V.pp_v v)
    | v ->
        fun m1 m2 ->
          let* v1 = m1 () and* v2 = m2 () in
          M.op3 Op.If v v1 v2

  let reg_of_scope_id x scope =
    match (x, scope) with
    | "RESADDR", Scope.Global false -> ASLBase.ArchReg AArch64Base.ResAddr
    | "_SP_EL0", Scope.Global false -> ASLBase.ArchReg AArch64Base.SP
    | "PSTATE.N", Scope.Global false ->
        ASLBase.ArchReg AArch64Base.(PState PSTATE.N)
    | "PSTATE.Z", Scope.Global false ->
        ASLBase.ArchReg AArch64Base.(PState PSTATE.Z)
    | "PSTATE.C", Scope.Global false ->
        ASLBase.ArchReg AArch64Base.(PState PSTATE.C)
    | "PSTATE.V", Scope.Global false ->
        ASLBase.ArchReg AArch64Base.(PState PSTATE.V)
    | "_PC", Scope.Global false -> ASLBase.ArchReg AArch64Base.PC
    | _ -> ASLBase.ASLLocalId (scope, x)

  let loc_of_scoped_id ii x scope =
    A.Location_reg (ii.A.proc, reg_of_scope_id x scope)

  let is_aarch64_reg = function
    | A.Location_reg (_, ASLBase.ArchReg _) -> true
    | _ -> false

  let tr_regval = M.op1 (Op.ArchOp1 ASLOp.ToIntU)

  let current_ii : A.inst_instance_id ref =
    ref
      {
        A.program_order_index = 0;
        proc = 0;
        fetch_proc = 0;
        inst = [];
        labels = Label.Set.empty;
        lbl2addr = Label.Map.empty;
        addr = 0;
        addr2v = V.nameToV;
        env = { A.regs = A.reg_state_empty; lx_sz = None; fh_code = None };
        in_handler = false;
      }

  let mk_std_access iiid dir loc v =
    let action = Act.Access (dir, loc, v, MachSize.Quad, areg_std) in
    M.mk_singleton_es action iiid

  let on_access_identifier dir x scope v =
    let iiid = !current_ii in
    let loc = loc_of_scoped_id iiid x scope in
    let m = mk_std_access iiid dir loc in
    if is_aarch64_reg loc then tr_regval v >>= m else m v

  let on_write_identifier = on_access_identifier Dir.W
  let on_read_identifier = on_access_identifier Dir.R

  let create_vector li =
    let li = List.map freeze_constant li in
    return (V.Val (Constant.ConcreteVector li))

  let create_record li =
    let record =
      List.to_seq li
      |> Seq.map (fun (x, v) -> (x, as_constant v))
      |> StringMap.of_seq
    in
    return (V.Val (Constant.ConcreteRecord record))

  let create_exception = create_record

  let freeze = function V.Val c -> V.Val c | V.Var i -> V.Val (V.freeze i)

  let unfreeze = function
    | V.Val (Constant.Frozen i) -> return (V.Var i)
    | v -> return v

  let get_index i v = M.op1 (Op.ArchOp1 (ASLOp.GetIndex i)) v >>= unfreeze
  let set_index i v vec = M.op (Op.ArchOp (ASLOp.SetIndex i)) vec (freeze v)

  let get_field name v =
    M.op1 (Op.ArchOp1 (ASLOp.GetField name)) v >>= unfreeze

  let set_field name v record =
    M.op (Op.ArchOp (ASLOp.SetField name)) record (freeze v)

  let read_from_bitvector ~loc:_ positions bvs =
    let positions = Asllib.ASTUtils.slices_to_positions v_as_int positions in
    M.op1 (Op.ArchOp1 (ASLOp.BVSlice positions)) bvs

  let write_to_bitvector positions w v =
    let positions = Asllib.ASTUtils.slices_to_positions v_as_int positions in
    M.op (Op.ArchOp (ASLOp.BVSliceSet positions)) v w

  let concat_bitvectors bvs =
    let bvs =
      List.filter
        (function
          | V.Val (Constant.Concrete (ASLScalar.S_BitVector bv)) ->
              Asllib.Bitvector.length bv > 0
          | _ -> true)
        bvs
    in
    match bvs with
    | [] -> return (V.Val (Constant.Concrete ASLScalar.empty))
    | [ x ] -> return x
    | h :: t ->
        List.fold_left
          (fun acc v ->
            let* acc = acc in
            M.op (Op.ArchOp ASLOp.Concat) acc v)
          (return h) t

  let bitvector_length v = M.op1 (Op.ArchOp1 ASLOp.BVLength) v

  let bind_data = M.asl_data
  let bind_seq = M.asl_seq
  let bind_ctrl = M.asl_ctrl
  let prod_par = M.( >>| )
  let appl_data m f = m >>= fun v -> return (f v)
  let debugT = M.debugT
  let choice = function
    | m1 ->
        fun m2 m3 ->
          M.asl_data m1 @@ function
          | V.Val (Constant.Concrete (ASLScalar.S_Bool b)) ->
              if b then m2 else m3
          | b -> M.choiceT b m2 m3
  let delay m k = M.delay_kont "ASL" m k
  let cutoffT msg v = M.cutoffT msg !current_ii v
  let commit msg = M.mk_singleton_es (Act.Branching msg) !current_ii
  let fail = M.failT
  let primitives = []
end

module GraphInterpreter =
  Asllib.Interpreter.Make (GraphBackend) (GraphInterpreterConfig)

module PrettyPrinter = Pretty.Make (GraphSem)
module TH = Test_herd.Make (GraphSem.A)

type graph_output = {
  constraints : string;
  es : GraphSem.event_structure;
  rfm : GraphSem.rfmap option;
}

let split_extension path =
  let ext = Filename.extension path in
  if ext = "" then (path, "")
  else
    let stem_len = String.length path - String.length ext in
    (String.sub path 0 stem_len, ext)

let indexed_path path idx =
  let stem, ext = split_extension path in
  let ext = if ext = "" then ".dot" else ext in
  sprintf "%s.%d%s" stem idx ext

let rec find_ancestor_with start relative =
  let candidate = Filename.concat start relative in
  if Sys.file_exists candidate then Some candidate
  else
    let parent = Filename.dirname start in
    if String.equal parent start then None
    else find_ancestor_with parent relative

let make_libfind () =
  let includes =
    let from_env =
      match Sys.getenv_opt "HERDLIB" with
      | Some path when Sys.file_exists path -> [ path ]
      | _ -> []
    in
    match find_ancestor_with (Sys.getcwd ()) "herd/libdir" with
    | Some path -> path :: from_env
    | None -> from_env
  in
  Opts.libfind includes false

let parse_model fname =
  let libfind = make_libfind () in
  let module P = ParseModel.Make (struct
    include LexUtils.Default
    let libfind = libfind
  end) in
  let fname, model = P.find_parse fname in
  Model.Generic (fname, model)

let normalize_event_structure es =
  if not (List.is_empty es.GraphSem.E.procs) then es
  else
    let procs =
      GraphSem.E.EventSet.fold
        (fun event acc ->
          match GraphSem.E.proc_of event with
          | None -> acc
          | Some proc ->
              if List.mem proc acc then acc else proc :: acc)
        es.GraphSem.E.events []
      |> List.sort Proc.compare
    in
    { es with GraphSem.E.procs }

let write_graph ~multi ~index ~path_opt ~test (graph : graph_output) =
  let es = normalize_event_structure graph.es in
  let needs_close, chan =
    match path_opt with
    | None -> (false, stdout)
    | Some path -> (true, open_out path)
  in
  Fun.protect
    (fun () ->
      if multi then fprintf chan "/* execution %d */\n" index;
      if graph.constraints <> "" then
        fprintf chan "/* constraints:\n%s\n*/\n" (String.trim graph.constraints);
      if GraphSem.E.EventSet.is_empty es.GraphSem.E.events then
        fprintf chan "digraph G {\n}\n"
      else
        match graph.rfm with
        | None -> PrettyPrinter.dump_es chan test es
        | Some rfm -> PrettyPrinter.dump_es_rfm chan test es rfm)
    ~finally:(fun () -> if needs_close then close_out chan)

module GraphMemConfig = struct
  include Config
  let byte = MachSize.Byte
  let dirty = None
  let initwrites = false
end

module GraphMem = Mem.Make (GraphMemConfig) (GraphSem)

let filter_event_map keep m =
  GraphSem.E.EventMap.fold
    (fun event value acc ->
      if keep event then GraphSem.E.EventMap.add event value acc else acc)
    m GraphSem.E.EventMap.empty

let filter_event_structure keep es =
  let filter_set = GraphSem.E.EventSet.filter keep
  and filter_rel = GraphSem.E.EventRel.restrict_domains keep keep in
  let filter_set_opt = Option.map filter_set in
  let filter_aligned =
    List.filter_map (fun (event, events) ->
      if keep event then Some (event, filter_set events) else None)
  in
  {
    GraphSem.E.procs =
      List.filter
        (fun proc ->
          GraphSem.E.EventSet.exists
            (fun event ->
              match GraphSem.E.proc_of event with
              | Some event_proc -> Proc.equal proc event_proc
              | None -> false)
            es.GraphSem.E.events)
        es.GraphSem.E.procs;
    events = filter_set es.GraphSem.E.events;
    speculated = filter_set es.GraphSem.E.speculated;
    po =
      (let roots, rel = es.GraphSem.E.po in
       (filter_set roots, filter_rel rel));
    partial_po = GraphSem.E.EventTransRel.empty;
    intra_causality_data = filter_rel es.GraphSem.E.intra_causality_data;
    intra_causality_control = filter_rel es.GraphSem.E.intra_causality_control;
    intra_causality_order = filter_rel es.GraphSem.E.intra_causality_order;
    control = filter_rel es.GraphSem.E.control;
    ports = filter_event_map keep es.GraphSem.E.ports;
    success_ports = filter_set es.GraphSem.E.success_ports;
    input = filter_set_opt es.GraphSem.E.input;
    data_input = filter_set_opt es.GraphSem.E.data_input;
    output = filter_set_opt es.GraphSem.E.output;
    ctrl_output = filter_set_opt es.GraphSem.E.ctrl_output;
    sca =
      GraphSem.E.EventSetSet.filter
        (fun events -> not (GraphSem.E.EventSet.is_empty (filter_set events)))
        es.GraphSem.E.sca;
    mem_accesses = filter_set es.GraphSem.E.mem_accesses;
    aligned = filter_aligned es.GraphSem.E.aligned;
  }

let assoc_rel name rels =
  match List.assoc_opt name rels with
  | Some rel -> rel
  | None -> GraphSem.E.EventRel.empty

let filter_rfm keep (rfm : GraphSem.rfmap) =
  GraphSem.RFMap.fold
    (fun wt rf acc ->
      let keep_wt =
        match wt with
        | GraphSem.Load event -> keep event
        | GraphSem.Final _ -> true
      and keep_rf =
        match rf with
        | GraphSem.Store event -> keep event
        | GraphSem.Init -> true
      in
      if keep_wt && keep_rf then GraphSem.RFMap.add wt rf acc else acc)
    rfm GraphSem.RFMap.empty

let project_output test (cs, es) =
  match GraphMem.solve_regs test es cs with
  | None -> None
  | Some (es, rfm, cs) ->
      let model = parse_model "asl.cat" in
      let module MemConfig = struct
        include Config
        let model = model
        let bell_model_info = None
        let debug = Config.debug.Debug_herd.barrier
        let debug_files = Config.debug.Debug_herd.files
        let profile = Config.debug.Debug_herd.profile_cat
        let showsome = true
        let skipchecks = StringSet.empty
        let strictskip = true
        let through = Model.ThroughAll
        let cycles = StringSet.empty
        let dirty = None
        let libfind = make_libfind ()
      end in
      let module GraphCat = MemCat.Make (MemConfig) (GraphSem) in
      let partial_po =
        GraphSem.E.EventTransRel.to_implicitely_transitive_rel
          es.GraphSem.E.partial_po
      in
      let conc = GraphSem.{ conc_zero with str = es; rfmap = rfm; partial_po } in
      let kfail _ = None
      and ksuccess conc _fs (out_sets, out_show) _flags _acc =
        let out_sets = Lazy.force out_sets
        and out_show = Lazy.force out_show in
        let shown =
          match StringMap.find_opt "AArch64" out_sets with
          | Some events -> events
          | None -> GraphSem.E.EventSet.empty
        in
        let keep event = GraphSem.E.EventSet.mem event shown in
        let projected_es =
          filter_event_structure keep conc.GraphSem.str
        in
        let projected_es =
          {
            projected_es with
            GraphSem.E.intra_causality_data =
              assoc_rel "aarch64_iico_data" out_show;
            intra_causality_control = assoc_rel "aarch64_iico_ctrl" out_show;
            intra_causality_order = assoc_rel "aarch64_iico_order" out_show;
          }
        in
        Some
          {
            constraints = GraphSem.M.VC.pp_cnstrnts cs;
            es = projected_es;
            rfm = Some (filter_rfm keep conc.GraphSem.rfmap);
          }
      in
      GraphCat.check_event_structure test conc kfail ksuccess None

let raw_output (cs, es) =
  {
    constraints = GraphSem.M.VC.pp_cnstrnts cs;
    es;
    rfm = None;
  }

let main () =
  let args = parse_args () in
  let input = Option.get args.input in
  let version : Asllib.Builder.version_selector =
    match args.version with `ASLv0 -> `ASLv0 | `ASLv1 -> `ASLv1
  in
  let ast = parse_ast version input |> Asllib.Builder.with_stdlib in
  let ast, static_env = TypeCheck.type_check_ast ast in
  let main_name = TypeCheck.find_main static_env in
  let basename = Misc.filebase (Filename.basename input) in
  let test =
    {
      TH.empty_test with
      Test_herd.name =
        { Name.name = basename; file = input; texname = basename; doc = input };
    }
  in
  let ii : GraphSem.A.inst_instance_id =
    {
      GraphSem.A.program_order_index = 0;
      proc = 0;
      fetch_proc = 0;
      inst = [];
      labels = Label.Set.empty;
      lbl2addr = Label.Map.empty;
      addr = 0;
      addr2v = GraphBackend.V.nameToV;
      env =
        {
          GraphSem.A.regs = GraphSem.A.reg_state_empty;
          lx_sz = None;
          fh_code = None;
        };
      in_handler = false;
    }
  in
  GraphBackend.current_ii := ii;
  let outputs =
    GraphSem.M.get_output_t (GraphInterpreter.run_typed static_env main_name ast) []
    |> List.rev
  in
  let outputs =
    match args.mode with
    | Raw -> List.map raw_output outputs
    | Projected -> List.filter_map (project_output test) outputs
  in
  match outputs with
  | [] -> raise (Misc.Fatal "No event structure was produced.")
  | [ output ] ->
      write_graph ~multi:false ~index:0 ~path_opt:args.output ~test output
  | outputs ->
      let paths =
        match args.output with
        | Some output -> List.mapi (fun i _ -> indexed_path output i) outputs
        | None ->
            List.mapi (fun i _ -> sprintf "%s.%d.dot" basename i) outputs
      in
      List.iteri
        (fun index (output, path) ->
          write_graph ~multi:true ~index ~path_opt:(Some path) ~test output;
          eprintf "wrote %s\n%!" path)
        (List.combine outputs paths)

let () =
  try main ()
  with
  | Arg.Bad msg ->
      eprintf "aslgraph7: %s\n%!" msg;
      exit 2
  | Arg.Help msg ->
      printf "%s%!" msg;
      exit 0
  | Misc.UserError msg | Misc.Fatal msg ->
      eprintf "%s\n%!" msg;
      exit 1
