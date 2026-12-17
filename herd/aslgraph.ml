open Printf
open Herd_core
open Base

module AST = Asllib.AST

type graph_mode = Raw | Projected

(* Each stream is in dynamic execution order. Take values inside monadic
   continuations so constructing an untaken branch consumes nothing. *)
let concrete = ref false
let acl2_oracle = ref false
let oracle_words = Queue.create ()
let memory_reads = Queue.create ()
let arbitrary_values = Queue.create ()

let take_value option values =
  if Queue.is_empty values then raise (Arg.Bad ("Missing " ^ option ^ " value."));
  Queue.take values

let integer_value s =
  try Z.of_string s with Invalid_argument _ ->
    raise (Arg.Bad (sprintf "Expected an integer, got %S." s))

(* Mode 3 orac-st-read maps an out-of-range word to zero. *)
let bounded_word limit n =
  if Z.sign n >= 0 && Z.lt n limit then n else Z.zero

let oracle_bits width n = bounded_word (Z.shift_left Z.one width) n

let check_width width n =
  if width < 0 || Z.sign n < 0 || Z.numbits n > width then
    raise (Arg.Bad (sprintf "%s does not fit in %d bits." (Z.to_string n) width))

let check_consumed () =
  List.iter (fun (opt, q) ->
    if not (Queue.is_empty q) then
      raise (Arg.Bad (sprintf "%d unused %s values." (Queue.length q) opt)))
    ["--read", memory_reads; "--arbitrary", arbitrary_values; "--oracle-word", oracle_words]

type args = {
  mutable inputs : string list;
  mutable output : string option;
  mutable stdout : bool;
  mutable raw_records : bool;
  mutable version : [ `ASLv0 | `ASLv1 ];
  mutable mode : graph_mode;
}

let default_args () =
  { inputs = []; output = None; stdout = false; raw_records = false; version = `ASLv1; mode = Raw }

let parse_args () =
  let args = default_args () in
  let set_input file =
    args.inputs <- file :: args.inputs
  in
  let speclist =
    Arg.align
      [
        ("--acl2-oracle", Arg.Unit (fun () -> acl2_oracle := true; concrete := true),
         " Replay memory and ARBITRARY from one ACL2 list-mode integer stream.");
        ("--oracle-word", Arg.String (fun s -> ignore (integer_value s); Queue.add s oracle_words),
         "N Append one integer to the --acl2-oracle stream.");
        ("--concrete", Arg.Set concrete, " Use supplied values for memory reads and ARBITRARY.");
        ("--read", Arg.String (fun s -> Queue.add s memory_reads),
         "N Supply the next unsigned memory read value (repeatable, requires --concrete).");
        ("--arbitrary", Arg.String (fun s -> Queue.add s arbitrary_values),
         "VALUE Supply the next scalar ARBITRARY value (repeatable, requires --concrete).");
        ("-0", Arg.Unit (fun () -> args.version <- `ASLv0), " Parse input as ASLv0.");
        ("-1", Arg.Unit (fun () -> args.version <- `ASLv1), " Parse input as ASLv1 (default).");
        ("-o", Arg.String (fun s -> args.output <- Some s), "FILE Write dot output to FILE.");
        ("--stdout", Arg.Unit (fun () -> args.stdout <- true), " Write dot output to stdout.");
        ("--raw-records", Arg.Unit (fun () -> args.raw_records <- true),
         " Print raw events and relations as tab-separated records on stdout.");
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
  let inputs = List.rev args.inputs in
  if not !acl2_oracle && not (Queue.is_empty oracle_words) then
    raise (Arg.Bad "--oracle-word requires --acl2-oracle.");
  if !acl2_oracle && not (Queue.is_empty memory_reads && Queue.is_empty arbitrary_values) then
    raise (Arg.Bad "--acl2-oracle is incompatible with --read and --arbitrary.");
  if not !concrete && not (Queue.is_empty memory_reads && Queue.is_empty arbitrary_values) then
    raise (Arg.Bad "Replay values require --concrete.");
  if List.is_empty inputs then raise (Arg.Bad "No input file supplied.")
  else if args.raw_records && (args.mode <> Raw || Option.is_some args.output) then
    raise (Arg.Bad "--raw-records requires raw mode and writes to stdout.")
  else if args.stdout && Option.is_some args.output then
    raise (Arg.Bad "Options --stdout and -o cannot be used together.")
  else
    let () =
      List.iter
        (fun input ->
          if not (Sys.file_exists input) then
            raise (Arg.Bad (sprintf "Input file %S does not exist." input)))
        inputs
    in
    { args with inputs }

let parser_config =
  Asllib.Builder.{ default_parser_config with v0_use_split_chunks = true }

let parse_ast (version : Asllib.Builder.version_selector) file =
  match
    Asllib.Builder.from_file_multi_version ~parser_config version file
  with
  | Ok ast -> ast
  | Error err -> raise (Misc.Fatal (Asllib.Error.error_to_string err))

let parse_asts version files =
  List.fold_right
    (fun file ast -> List.rev_append (parse_ast version file) ast)
    files []

let primitive_support_asl =
  {|
type MBMaintenanceScope of enumeration {
  MBMaintenanceScope_Nonshareable,
  MBMaintenanceScope_InnerShareable,
  MBMaintenanceScope_OuterShareable,
  MBMaintenanceScope_None
};

type MBReqTypes of enumeration {
  MBReqTypes_Reads,
  MBReqTypes_Writes,
  MBReqTypes_All
};

type EventAccess of enumeration {
  REG,
  VIR,
  PHY,
  PTE,
  TLB,
  TAG,
  PHY_PTE
};

type Fault of enumeration {
  Fault_None,
  Fault_AccessFlag,
  Fault_Translation,
  Fault_Permission,
  Fault_Exclusive
};

type MemAtomicOp of enumeration {
  MemAtomicOp_ADD,
  MemAtomicOp_BIC,
  MemAtomicOp_EOR,
  MemAtomicOp_ORR,
  MemAtomicOp_SMAX,
  MemAtomicOp_SMIN,
  MemAtomicOp_UMAX,
  MemAtomicOp_UMIN,
  MemAtomicOp_SWP,
  MemAtomicOp_CAS
};

type AccessDescriptor of record {
  read: boolean,
  relsc: boolean,
  acqsc: boolean,
  acqpc: boolean,
  atomicop: boolean,
  exclusive: boolean,
  Rs: integer,
  Rt: integer,
  Rs2: integer,
  Rt2: integer,
  modop: MemAtomicOp
};
|}

let primitive_support_ast = function
  | `ASLv0 ->
      Asllib.Builder.from_string `ASLv0 ~filename:"aslgraph-primitives.asl"
        ~ast_string:primitive_support_asl
  | `ASLv1 | `Any ->
      Asllib.Builder.from_string `ASLv1 ~filename:"aslgraph-primitives.asl"
        ~ast_string:primitive_support_asl

let enabled_variant = function Variant.ASL | Variant.Deps -> true | _ -> false

module TypeCheck = Asllib.Typing.Annotate (struct
  let check = Asllib.Typing.TypeCheckNoWarn
  let output_format = Asllib.Error.HumanReadable
  let print_typed = false
  let err_buffer = None
  let asl1_revision = Asllib.AST.DEV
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
    let showkind = false
    let shortlegend = false
    let showfinalstate = false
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
  let out_buffer = None
  let version_eac2_or_before = false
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
  let aatomic = AArch64Annot.X
  let aexp = AArch64Explicit.Exp
  let areg = Access.REG
  let avir = Access.VIR
  let apte = Access.PTE DISide.Data
  let areg_std = (aneutral, aexp, areg)

  let debug_value = V.pp_v
  let is_undetermined = function V.Var _ -> true | V.Val _ -> false
  let v_of_int = V.intToV

  let as_constant = function
    | V.Val c -> c
    | V.Var id -> Constant.Frozen id

  let freeze_constant = function
    | V.Val c -> c
    | V.Var id -> Constant.Frozen id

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

  let v_unknown_of_type ~eval_expr_sef (t : AST.ty) =
    (* Bounds contribute independently to the choice. Evaluate the entire
       domain even when the first constraint accepts the replayed value. *)
    let open AST in
    let rec bounds = function
      | [] -> return []
      | c :: rest ->
          let* range = (match c with
            | Constraint_Exact e ->
                let* x = eval_expr_sef e in return (x, x)
            | Constraint_Range (l, h) ->
                let* lo = eval_expr_sef l and* hi = eval_expr_sef h in
                return (lo, hi))
          and* tail = bounds rest in
          return (range :: tail)
    in
    if not !concrete then
      let* _ = (match t.desc with
        | T_Int (WellConstrained (cs, _)) -> bounds cs
        | _ -> return []) in
      return (V.fresh_var ())
    else
      let eval_integer expr =
        let* v = eval_expr_sef expr in
        match v_to_z v with
        | Some n -> return n
        | None -> raise (Arg.Bad "Expected a concrete integer type bound.")
      in
      let* () = return () in
      let s = if !acl2_oracle then take_value "--oracle-word" oracle_words
              else take_value "--arbitrary" arbitrary_values in
      let bad () = raise (Arg.Bad (sprintf "Invalid ARBITRARY value %S for %s."
        s (Asllib.PP.ty_to_string t))) in
      let open AST in
      match t.desc with
      | T_Int (WellConstrained (cs, _)) ->
          let* pairs = bounds cs in
          let range (l, h) =
            match v_to_z l, v_to_z h with
            | Some lo, Some hi -> lo, Z.max Z.zero (Z.succ (Z.sub hi lo))
            | _ -> bad ()
          in
          let ranges = List.map range pairs in
          let n = integer_value s in
          let result =
            if !acl2_oracle then begin
              let total = List.fold_left (fun acc (_, w) -> Z.add acc w) Z.zero ranges in
              if Z.equal total Z.zero then bad ();
              let rec select index = function
                | [] -> bad ()
                | (lo, width) :: rest ->
                    if Z.lt index width then Z.add lo index
                    else select (Z.sub index width) rest
              in
              select (bounded_word total n) ranges
            end else if List.exists (fun (lo, width) ->
                Z.leq lo n && Z.lt n (Z.add lo width)) ranges then n
            else bad ()
          in
          return (v_of_literal (L_Int result))
      | T_Int UnConstrained -> return (v_of_literal (L_Int (integer_value s)))
      | T_Int _ -> bad ()
      | T_Bool when !acl2_oracle -> return (v_of_literal (L_Bool (Z.equal (integer_value s) Z.one)))
      | T_Bool ->
          (match String.lowercase_ascii s with
           | "true" -> return (v_of_literal (L_Bool true))
           | "false" -> return (v_of_literal (L_Bool false))
           | _ -> bad ())
      | T_Bits (width, _) ->
          let* w = eval_integer width in
          if Z.sign w < 0 || not (Z.fits_int w) then bad ();
          let width = Z.to_int w and n = integer_value s in
          let n = if !acl2_oracle then oracle_bits width n else n in
          check_width width n;
          return (v_of_literal (L_BitVector (Asllib.Bitvector.of_z width n)))
      | T_String -> return (v_of_literal (L_String (if !acl2_oracle then "" else s)))
      | T_Enum labels when !acl2_oracle && labels <> [] ->
          let i = bounded_word (Z.of_int (List.length labels)) (integer_value s) in
          return (v_of_literal (L_Label (List.nth labels (Z.to_int i))))
      | T_Enum labels when List.mem s labels -> return (v_of_literal (L_Label s))
      | _ -> bad ()

  let v_to_label = function
    | V.Val (Constant.Concrete (ASLScalar.S_Label l)) -> l
    | v -> Warn.fatal "Cannot make a label out of value %s" (V.pp_v v)

  let v_as_int = function
    | V.Val (Constant.Concrete i) -> V.Cst.Scalar.to_int i
    | v -> Warn.fatal "Cannot concretise symbolic value %s as an int" (V.pp_v v)

  let cst_as_int cst = v_as_int (V.Val cst)
  let cst_as_label cst = v_to_label (V.Val cst)

  let v_as_record = function
    | V.Val (Constant.ConcreteRecord map) -> map
    | v ->
        Warn.fatal "Cannot concretise symbolic value %s as a record"
          (V.pp_v v)

  let cst_as_bool = function
    | Constant.Concrete (ASLScalar.S_Bool b) -> b
    | c ->
        Warn.fatal "Cannot concretise symbolic value %s as a boolean"
          (V.pp_v (V.Val c))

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
  let to_bv sz = M.op1 (Op.ArchOp1 (ASLOp.ToBV (MachSize.nbits sz)))
  let to_int_unsigned = M.op1 (Op.ArchOp1 ASLOp.ToIntU)
  let to_int_signed = M.op1 (Op.ArchOp1 ASLOp.ToIntS)
  let to_aarch64_val = M.op1 (Op.ArchOp1 ASLOp.ToAArch64)
  let from_aarch64_val = M.op1 (Op.ArchOp1 ASLOp.FromAArch64)

  let current_ii : A.inst_instance_id ref =
    ref
      {
        A.program_order_index = 0;
        static_poi = 0;
        proc = 0;
        fetch_proc = 0;
        inst = [];
        labels = Label.Set.empty;
        lbl2addr = Label.Map.empty;
        addr = 0;
        rel_addr = None;
        addr2v = (fun _ -> V.nameToV);
        env = { A.regs = A.reg_state_empty; lx_sz = None; fh_code = None };
        in_handler = false;
      }

  let current_poi : A.program_order_index ref = ref 0

  let use_current_ii () =
    let ii = !current_ii in
    let program_order_index = !current_poi in
    let () = current_poi := A.next_po_index program_order_index in
    { ii with A.program_order_index }

  let mk_std_access iiid dir loc v =
    let action = Act.Access (dir, loc, v, MachSize.Quad, areg_std) in
    M.mk_singleton_es action iiid

  let on_access_identifier dir x scope v =
    let iiid = use_current_ii () in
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
  let vbool b = V.Val (Constant.Concrete (ASLScalar.S_Bool b))
  let choice = function
    | m1 ->
        fun m2 m3 ->
          M.asl_data m1 @@ function
          | V.Val (Constant.Concrete (ASLScalar.S_Bool b)) ->
              if b then m2 else m3
          | b -> M.choiceT b m2 m3
  let delay m k = M.delay_kont "ASL" m k
  let cutoffT msg v = M.cutoffT msg (use_current_ii ()) v
  let commit msg = M.mk_singleton_es (Act.Branching msg) (use_current_ii ())
  let fail = M.failT

  let datasize_to_machsize v =
    match v_as_int v with
    | 8 -> MachSize.Byte
    | 16 -> MachSize.Short
    | 32 -> MachSize.Word
    | 64 -> MachSize.Quad
    | 128 -> MachSize.S128
    | _ ->
        Warn.fatal "Cannot access a register or memory with size %s" (V.pp_v v)

  let access_field v f map =
    try StringMap.find f map
    with Not_found -> Warn.fatal "Record %s has no %s field" (V.pp_v v) f

  let access_bool_field v f map = access_field v f map |> cst_as_bool
  let access_integer_field v f map = access_field v f map |> cst_as_int

  type caller = Write | Read | Fault

  let accdesc_to_annot caller accdesc =
    let open AArch64Annot in
    let map = v_as_record accdesc in
    let is_release = access_bool_field accdesc "relsc" map
    and is_acquiresc = access_bool_field accdesc "acqsc" map
    and is_acquirepc = access_bool_field accdesc "acqpc" map
    and is_atomic = access_bool_field accdesc "atomicop" map
    and is_exclusive = access_bool_field accdesc "exclusive" map in
    let is_read =
      match caller with
      | Write -> false
      | Read -> true
      | Fault -> access_bool_field accdesc "read" map
    in
    let is_ax x n = if is_atomic || is_exclusive then x else n in
    let is_noret =
      if not is_atomic then false
      else
        let rs = access_integer_field accdesc "Rs" map
        and rt = access_integer_field accdesc "Rt" map
        and rs2 = access_integer_field accdesc "Rs2" map
        and rt2 = access_integer_field accdesc "Rt2" map
        and modop = access_field accdesc "modop" map |> cst_as_label in
        let destreg, destreg2 =
          match modop with
          | "MemAtomicOp_ADD" | "MemAtomicOp_BIC" | "MemAtomicOp_EOR"
          | "MemAtomicOp_ORR" | "MemAtomicOp_SMAX" | "MemAtomicOp_SMIN"
          | "MemAtomicOp_UMAX" | "MemAtomicOp_UMIN" | "MemAtomicOp_SWP" ->
              (rt, rt2)
          | "MemAtomicOp_CAS" -> (rs, rs2)
          | _ -> assert false
        in
        match (destreg, destreg2) with
        | 31, 31 | 31, -1 | -1, 31 -> true
        | _ -> false
    in
    if (not is_read) && is_release then is_ax XL L
    else if is_noret then NoRet
    else if is_read && is_acquiresc then is_ax XA A
    else if is_read && is_acquirepc then is_ax XQ Q
    else is_ax X N

  let access_to_access acc =
    let open Access in
    match v_to_label acc with
    | "REG" -> REG
    | "VIR" -> VIR
    | "PHY" -> PHY
    | "PTE" -> PTE DISide.Data
    | "TLB" -> TLB
    | "TAG" -> TAG
    | "PHY_PTE" -> PHY_PTE
    | s -> Warn.fatal "Bad access code from ASL: %s" s

  let create_barrier b ii = M.mk_singleton_es (Act.Barrier b) ii

  let write_loc sz loc v a e acc ii =
    let mk_action loc' = Act.Access (Dir.W, loc', v, sz, (a, e, acc)) in
    M.write_loc mk_action loc ii

  let read_loc sz loc a e acc ii =
    let mk_action loc' v' = Act.Access (Dir.R, loc', v', sz, (a, e, acc)) in
    M.read_loc Port.No mk_action loc ii >>= to_bv sz

  let check_prop ~prop = prop >>= M.assign (vbool true)

  let check_eq ~n:_ ~d1 ~d2 =
    let* d1 = d1 and* d2 = d2 in
    M.assign d1 d2

  let virtual_to_loc_reg =
    let tgprs = Array.of_list AArch64Base.gprs in
    fun rv ii ->
      let i = v_as_int rv in
      if i >= Array.length tgprs || i < 0 then
        Warn.fatal "Invalid register number: %d" i
      else
        let arch_reg = AArch64Base.Ireg tgprs.(i) in
        A.Location_reg (ii.A.proc, ASLBase.ArchReg arch_reg)

  let primitive_isb () = create_barrier AArch64Base.ISB (use_current_ii ())

  let dom_of_label =
    let open AArch64Base in
    function
    | "MBMaintenanceScope_Nonshareable" -> NSH
    | "MBMaintenanceScope_InnerShareable" -> ISH
    | "MBMaintenanceScope_OuterShareable" -> OSH
    | "MBMaintenanceScope_None" -> SY
    | _ -> assert false

  let btyp_of_label =
    let open AArch64Base in
    function
    | "MBReqTypes_Reads" -> LD
    | "MBReqTypes_Writes" -> ST
    | "MBReqTypes_All" -> FULL
    | _ -> assert false

  let primitive_dmb ~t:btyp_m =
    let* btyp_v = btyp_m in
    let t = btyp_v |> v_to_label |> btyp_of_label in
    create_barrier AArch64Base.(DMB (SY, t)) (use_current_ii ())

  and primitive_dsb ~d:dom_m ~t:btyp_m =
    let* dom_v = dom_m and* btyp_v = btyp_m in
    let dom = dom_v |> v_to_label |> dom_of_label
    and btyp = btyp_v |> v_to_label |> btyp_of_label in
    create_barrier (AArch64Base.DSB (dom, btyp)) (use_current_ii ())

  let do_read_memory ii addr_m datasize_m an aexp acc =
    let* addr = M.as_addr_port addr_m and* datasize = datasize_m in
    let sz = datasize_to_machsize datasize in
    let loc = A.Location_global addr in
    if not !concrete then read_loc sz loc an aexp acc ii
    else
      let n = if !acl2_oracle then
          oracle_bits (MachSize.nbits sz) (integer_value (take_value "--oracle-word" oracle_words))
        else integer_value (take_value "--read" memory_reads) in
      check_width (MachSize.nbits sz) n;
      let v = v_of_literal (AST.L_Int n) in
      (* Consider exposing read_loc_with_value in the events monad so this
         path and read_loc share read-event construction, while read_loc
         still allocates a fresh variable at each complete monad call. *)
      let action = Act.Access (Dir.R, loc, v, sz, (an, aexp, acc)) in
      let* () = M.mk_singleton_es action ii in
      to_bv sz v

  let do_write_memory ii addr_m datasize_m value_m an aexp acc =
    let* addr = M.as_addr_port addr_m
    and* datasize = datasize_m
    and* value = value_m >>= to_aarch64_val in
    let sz = datasize_to_machsize datasize in
    write_loc sz (A.Location_global addr) value an aexp acc ii

  let read_register ~reg:r_m =
    let* rval = r_m in
    let ii = use_current_ii () in
    if !concrete then raise (Arg.Bad "Concrete replay does not support architectural register reads.");
    let loc = virtual_to_loc_reg rval ii in
    read_loc MachSize.Quad loc aneutral aexp areg ii >>= from_aarch64_val

  let write_register ~reg:r_m ~data:v_m =
    let* v = v_m >>= to_aarch64_val and* r = r_m in
    let ii = use_current_ii () in
    let loc = virtual_to_loc_reg r ii in
    write_loc MachSize.Quad loc v aneutral aexp areg ii

  let read_memory ~n ~addr =
    let ii = use_current_ii () in
    do_read_memory ii addr n aneutral aexp avir

  let read_pte ~n ~addr =
    let ii = use_current_ii () in
    let* _ = n in
    do_read_memory ii addr (M.unitT (V.intToV 64))
      aneutral (AArch64Explicit.NExp AArch64Explicit.Other) apte

  let read_memory_gen ~n ~addr ~accdesc ~access =
    let ii = use_current_ii () in
    let* accdesc = accdesc and* access = access in
    do_read_memory ii addr n (accdesc_to_annot Read accdesc)
      aexp (access_to_access access)

  let pte_nexp_nat proc is_write =
    let open DirtyBit in
    let open AArch64Explicit in
    let d = soft in
    NExp
      (if is_write then
         if d.hd proc then AFDB
         else if d.ha proc then AF
         else Other
       else if d.ha proc then AF
       else Other)

  let size_m_64 = M.unitT (V.intToV 64)

  let write_pte ~n:_ ~addr ~data =
    let ii = use_current_ii () in
    let nexp_nat = pte_nexp_nat ii.A.proc true in
    do_write_memory ii addr size_m_64 data aatomic nexp_nat apte

  let write_memory ~n ~addr ~data =
    let ii = use_current_ii () in
    do_write_memory ii addr n data aneutral aexp avir

  let write_memory_gen ~n ~addr ~data ~accdesc ~access =
    let ii = use_current_ii () in
    let* accdesc = accdesc and* access = access in
    do_write_memory ii addr n data (accdesc_to_annot Write accdesc)
      aexp (access_to_access access)

  let data_abort_fault ~addr ~write ~statuscode ~accdesc =
    let* loc = addr
    and* write = write
    and* statuscode = statuscode
    and* accessdesc = accdesc in
    let d =
      match Option.bind (V.as_scalar write) ASLScalar.as_bool with
      | Some true -> Dir.W
      | Some false -> Dir.R
      | None ->
          Warn.fatal "data_abort boolean expected, found %s" (V.pp true write)
    and ft =
      let open FaultType.AArch64 in
      match Option.bind (V.as_scalar statuscode) ASLScalar.as_label with
      | Some "Fault_AccessFlag" -> MMU (DISide.Data, AccessFlag)
      | Some "Fault_Translation" -> MMU (DISide.Data, Translation)
      | Some "Fault_Permission" -> MMU (DISide.Data, Permission)
      | Some "Fault_Exclusive" -> MMU (DISide.Data, Exclusive)
      | _ ->
          Warn.warn_always
            "data_abort, fault expected, found %s\n"
            (V.pp_v statuscode);
          assert false
    and loc = A.Location_global loc in
    let ii = use_current_ii () in
    let a = accdesc_to_annot Fault accessdesc in
    M.mk_singleton_es (Act.Fault (ii, loc, d, a, ft)) ii

  let get_ha_or_hd get () =
    let dirty = DirtyBit.soft in
    let h = get dirty (!current_ii).A.proc in
    V.Val (Constant.Concrete (ASLScalar.bv_of_bool h)) |> M.unitT

  let get_ha = get_ha_or_hd (fun d p -> d.DirtyBit.ha p || d.DirtyBit.hd p)
  let get_hd = get_ha_or_hd (fun d -> d.DirtyBit.hd)

  module RawPrimitives = struct
    type v = V.v
    type 'a m = 'a M.t
    type ii = unit

    let return = return
    let bind = ( >>= )

    let arity_error s ~expected ~actual =
      Warn.fatal "Arity error for function %s: expected %d and received %d."
        s expected actual

    let u_int _ ~n:_ ~x = x >>= to_int_unsigned
    let s_int _ ~n:_ ~x = x >>= to_int_signed
    let is_virtual _ ~addr = addr >>= M.op1 Op.IsVirtual
    let compute_pte_primitive _ ~addr = addr >>= M.op1 Op.PTELoc
    let get_oa_primitive _ ~n:_ ~addr = addr >>= M.op1 (Op.ArchOp1 ASLOp.OA)
    let offset_primitive _ ~addr = addr >>= M.op1 Op.Offset

    let primitive_isb _ = primitive_isb
    let primitive_dmb _ = primitive_dmb
    let primitive_dsb _ = primitive_dsb
    let read_register _ = read_register
    let write_register _ = write_register
    let read_memory _ = read_memory
    let read_memory_gen _ = read_memory_gen
    let write_memory _ = write_memory
    let write_memory_gen _ = write_memory_gen
    let read_pte_primitive _ = read_pte
    let data_abort_primitive _ = data_abort_fault
    let get_ha_primitive _ = get_ha
    let get_hd_primitive _ = get_hd
    let write_pte_primitive _ = write_pte
    let check_prop _ = check_prop
    let check_eq _ = check_eq
  end

  module PrimitiveImpl = ASLSemPrimitives.Make (RawPrimitives)

  let primitive_specs =
    let signatures =
      Asllib.Builder.from_string `ASLv1 ~filename:"primitives.asl"
        ~ast_string:ASLSemPrimitivesSig.primitives_signatures
    in
    Asllib.ASTUtils.plug_primitives signatures PrimitiveImpl.primitives

  let primitives =
    List.map
      (fun (func, f) ->
        (func, fun params args -> f () params args))
      primitive_specs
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

let default_output_path basename =
  sprintf "%s.dot" basename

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

let materialize_po es =
  let po =
    GraphSem.E.EventRel.of_pred es.GraphSem.E.events es.GraphSem.E.events
      GraphSem.E.po_strict
  in
  let roots =
    GraphSem.E.EventSet.filter
      (fun event ->
        GraphSem.E.EventSet.is_empty (GraphSem.E.EventRel.preds po event))
      es.GraphSem.E.events
  in
  { es with GraphSem.E.po = (roots, po) }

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
  let hexa = false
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

let rf_reg_rel (rfm : GraphSem.rfmap) =
  GraphSem.RFMap.fold
    (fun wt rf acc ->
      match (wt, rf) with
      | GraphSem.Load er, GraphSem.Store ew
        when GraphSem.E.is_reg_any er ->
          GraphSem.E.EventRel.add (ew, er) acc
      | _ -> acc)
    rfm GraphSem.E.EventRel.empty

let projected_data_fallback keep es rfm =
  let keep_src event =
    keep event
    && not
         (GraphSem.E.is_bcc event || GraphSem.E.is_pred event
         || GraphSem.E.is_commit event)
  in
  let rf_reg = rf_reg_rel rfm in
  let data =
    GraphSem.E.EventRel.union es.GraphSem.E.intra_causality_data rf_reg
    |> GraphSem.E.EventRel.transitive_closure
  in
  GraphSem.E.EventRel.restrict_domains keep_src keep data

let project_output test (cs, es) =
  let es = materialize_po es in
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
      let _, po = es.GraphSem.E.po in
      let conc = GraphSem.{ conc_zero with str = es; rfmap = rfm; po; partial_po } in
      let kfail _ = None
      and ksuccess conc _fs (out_sets, out_show) _flags ~check_result:_ _acc =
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
              GraphSem.E.EventRel.union
                (assoc_rel "aarch64_iico_data" out_show)
                (projected_data_fallback keep conc.GraphSem.str
                   conc.GraphSem.rfmap);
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
    es = materialize_po es;
    rfm = None;
  }

(* The ordinary entry point raises on an uncaught throw. Keep the outcome
   in this candidate until its constraints and events have been extracted. *)
let run_raw_entry static_env main_name ast =
  let open GraphInterpreter in
  let ( let* ) = GraphBackend.bind_seq in
  let pos = Asllib.ASTUtils.dummy_annotated in
  let* env = build_genv [] eval_expr static_env ast in
  let env = IEnv.incr_pending_calls ~pos main_name env in
  let* result = eval_subprogram env main_name pos ~params:[] ~args:[] in
  match result with
  | Normal ([v], _) -> GraphBackend.appl_data (read_value_from v) Result.ok
  | Normal (vs, _) ->
      let open Asllib.Error in
      fatal_unknown_pos (BadArity (Dynamic, main_name, 1, List.length vs))
  | Throwing ((v, _, _), ty, _) -> GraphBackend.return (Error (ty, v))
  | Cutoff -> GraphBackend.return (Ok (GraphBackend.v_of_int 0))

(* Read the semantic relations directly. DOT materializes a display order
   from instruction indices and can elide edges during rendering. *)
let write_raw_records index (outcome, cs, es) =
  let module E = GraphSem.E in
  printf "candidate\t%d\n" index;
  (match outcome with
   | Ok _ -> ()
   | Error (ty, value) ->
       printf "outcome\tthrow\t%s %s\n" ty (GraphBackend.debug_value value));
  let constraints = String.trim (GraphSem.M.VC.pp_cnstrnts cs) in
  if constraints <> "" then printf "constraints\t%S\n" constraints;
  E.EventSet.iter
    (fun event ->
      let action = event.E.action in
      if GraphSem.Act.is_mem action then begin
        (match action with
         | GraphSem.Act.Access (_, _, _, _, (AArch64Annot.N, AArch64Explicit.Exp, Access.VIR)) -> ()
         | _ -> printf "unsupported-memory-attributes\t%d\n" event.E.eiid);
        printf "memory\t%d\t%d\t%s\n" event.E.eiid
          (MachSize.nbits (GraphSem.Act.get_mem_size action)) (E.pp_action event)
      end else printf "node\t%d\t%s\n" event.E.eiid (E.pp_action event))
    es.E.events;
  let edges label relation =
    E.EventRel.iter
      (fun (src, dst) -> printf "edge\t%d\t%s\t%d\n" src.E.eiid label dst.E.eiid)
      relation
  in
  edges "po" (E.EventTransRel.to_implicitely_transitive_rel es.E.partial_po);
  E.EventMap.iter (fun e port -> if port = Port.Addr then
    printf "addr-port\t%d\n" e.E.eiid) es.E.ports;
  edges "data" es.E.intra_causality_data;
  edges "ctrl" es.E.intra_causality_control;
  edges "order" es.E.intra_causality_order;
  printf "end\n"

let main () =
  let args = parse_args () in
  let input = List.hd args.inputs in
  let version : Asllib.Builder.version_selector =
    match args.version with `ASLv0 -> `ASLv0 | `ASLv1 -> `ASLv1
  in
  let ast =
    parse_asts version args.inputs
    |> fun ast -> primitive_support_ast version @ ast
    |> Asllib.Builder.with_stdlib
    |> Asllib.Builder.with_primitives GraphBackend.primitive_specs
  in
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
      static_poi = 0;
      proc = 0;
      fetch_proc = 0;
      inst = [];
      labels = Label.Set.empty;
      lbl2addr = Label.Map.empty;
      addr = 0;
      rel_addr = None;
      addr2v = (fun _ -> GraphBackend.V.nameToV);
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
  GraphBackend.current_poi := ii.GraphSem.A.program_order_index;
  if args.raw_records then begin
    match GraphSem.M.get_outputs_with_values
            (run_raw_entry static_env main_name ast) with
    | executions -> check_consumed (); List.iteri write_raw_records executions
    | exception Asllib.Error.ASLException error ->
        let open Asllib.Error in
        (match ErrorCode.of_error error with
         | Some (ErrorCode.Dynamic _ as code) ->
             check_consumed ();
             printf "outcome\terror\t%s\n" (ErrorCode.to_string code)
         | _ -> raise (ASLException error))
  end else
  let outputs =
    GraphSem.M.get_output_t (GraphInterpreter.run_typed static_env main_name ast) []
    |> List.rev
  in
  check_consumed ();
  let outputs =
    match args.mode with
    | Raw -> List.map raw_output outputs
    | Projected -> List.filter_map (project_output test) outputs
  in
  match outputs with
  | [] -> raise (Misc.Fatal "No event structure was produced.")
  | [ output ] ->
      let path_opt =
        if args.stdout then None
        else
          match args.output with
          | Some output -> Some output
          | None -> Some (default_output_path basename)
      in
      write_graph ~multi:false ~index:0 ~path_opt ~test output;
      begin
        match path_opt with
        | Some path -> eprintf "wrote %s\n%!" path
        | None -> ()
      end
  | outputs ->
      if args.stdout then
        List.iteri
          (fun index output ->
            write_graph ~multi:true ~index ~path_opt:None ~test output)
          outputs
      else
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
