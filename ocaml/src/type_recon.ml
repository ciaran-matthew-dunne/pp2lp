(* See type_recon.mli for the contract.  Standard Hindley–Milner-style
   unification over a tiny lattice of Set codes: each free/bound variable
   starts as a fresh unification variable, uses impose equality constraints,
   and at the end every variable resolves to a ground [code] (an unconstrained
   one defaults to a fresh per-goal [Given]).  A clash, a cycle, or a deferred
   construct aborts with [Untypeable reason] → the whole goal is [Unsupported].
   No [ι], no fallback domain. *)

open Syntax_pp

type code =
  | Int
  | Bool
  | Given of int
  | Prod of code * code
  | Pow of code

type result =
  | Typed of (string * code) list
  | Unsupported of string

(* --- inference codes: [code] plus mutable unification variables ------------ *)

type tvar = { id : int; mutable link : ic option }
and ic =
  | IInt
  | IBool
  | IProd of ic * ic
  | IPow of ic
  | IVar of tvar

exception Untypeable of string

let counter = ref 0
let fresh () = incr counter; IVar { id = !counter; link = None }

(* follow links to the current shallow representative *)
let rec norm = function
  | IVar { link = Some c; _ } -> norm c
  | c -> c

let rec occurs id = function
  | IVar v -> v.id = id || (match v.link with Some c -> occurs id c | None -> false)
  | IProd (a, b) -> occurs id a || occurs id b
  | IPow a -> occurs id a
  | IInt | IBool -> false

let rec unify a b =
  let a = norm a and b = norm b in
  match a, b with
  | IVar v, IVar w when v.id = w.id -> ()
  | IVar v, c | c, IVar v ->
    if occurs v.id c then raise (Untypeable "cyclic type")
    else v.link <- Some c
  | IInt, IInt | IBool, IBool -> ()
  | IProd (a1, a2), IProd (b1, b2) -> unify a1 b1; unify a2 b2
  | IPow a1, IPow b1 -> unify a1 b1
  | _ -> raise (Untypeable "type clash")

(* --- environment: bound vars (scoped) shadow free vars (per-goal table) ---- *)

let globals : (string, ic) Hashtbl.t = Hashtbl.create 16

(* Bound-variable codes recorded as binders are entered, for the typed emitter's
   HT telescopes (reconstruct_full).  Keyed by name — PP binder names are unique
   in practice; a later same-named binder overwrites (Hashtbl.replace). *)
let bound_codes : (string, ic) Hashtbl.t = Hashtbl.create 16

let lookup bound name =
  match List.assoc_opt name bound with
  | Some c -> c
  | None ->
    match Hashtbl.find_opt globals name with
    | Some c -> c
    | None -> let c = fresh () in Hashtbl.add globals name c; c

(* --- constraint generation ------------------------------------------------- *)

let rec gen_exp bound e : ic =
  match e with
  | Var ("TRUE" | "FALSE" | "VRAI" | "FAUX") -> IBool   (* boolean literals *)
  | Var s -> lookup bound s
  | Nat _ | BigNat _ -> IInt
  | AOp (_, a, b) -> unify (gen_exp bound a) IInt; unify (gen_exp bound b) IInt; IInt
  | Neg a -> unify (gen_exp bound a) IInt; IInt
  | Maplet (a, b) -> IProd (gen_exp bound a, gen_exp bound b)
  | BoolOf p -> gen_prd bound p; IBool
  | SetLit es ->                       (* {e₁,…}: all members share a code α *)
    let a = fresh () in
    List.iter (fun e -> unify (gen_exp bound e) a) es;
    IPow a
  | Range (a, b) ->                    (* a..b: an interval of integers *)
    unify (gen_exp bound a) IInt; unify (gen_exp bound b) IInt; IPow IInt
  | Union (a, b) | Inter (a, b) ->     (* both operands and result are ℙ(α) *)
    let r = gen_exp bound a in
    unify r (gen_exp bound b);
    unify r (IPow (fresh ()));
    r
  (* deferred: relational-with-direction, application, uninterpreted ops,
     comprehensions — the Phase 4.C crux.  Each names itself for the 0.3 histogram. *)
  | App _ -> raise (Untypeable "function application (App)")
  | EApp _ -> raise (Untypeable "operator application (EApp)")
  | SetOp (name, _) -> raise (Untypeable ("set operator: " ^ name))
  | SetImage _ -> raise (Untypeable "relational image (SetImage)")
  | Inverse _ -> raise (Untypeable "relational inverse (Inverse)")
  | DomRestrict _ -> raise (Untypeable "domain restriction (DomRestrict)")
  | RanRestrict _ -> raise (Untypeable "range restriction (RanRestrict)")
  | Compr (name, _, _, _) -> raise (Untypeable ("comprehension: " ^ name))

(* element code of a membership tuple (x,y,z) — left-nested, mirroring the
   left-associative maplet x↦y↦z. *)
and gen_mem_elem bound = function
  | [] -> raise (Untypeable "empty membership tuple")
  | e :: es ->
    List.fold_left (fun acc e -> IProd (acc, gen_exp bound e)) (gen_exp bound e) es

and gen_prd bound = function
  | Lift (Var _) -> ()                 (* propositional atom: carries no Set code *)
  | Lift e -> ignore (gen_exp bound e)
  | Unary (_, p) -> gen_prd bound p
  | Binary (_, p, q) -> gen_prd bound p; gen_prd bound q
  | Bind (_, xs, body) ->
    let bs = List.map (fun x -> (x, fresh ())) xs in
    List.iter (fun (x, c) -> Hashtbl.replace bound_codes x c) bs;
    gen_prd (bs @ bound) body
  | Eq (a, b) -> unify (gen_exp bound a) (gen_exp bound b)
  | Leq (a, b) -> unify (gen_exp bound a) IInt; unify (gen_exp bound b) IInt
  | Mem (es, e) ->
    let elem = gen_mem_elem bound es in
    unify (gen_exp bound e) (IPow elem)
  | Rel ("lt", [a; b]) ->              (* strict < : an integer comparison *)
    unify (gen_exp bound a) IInt; unify (gen_exp bound b) IInt
  | Rel ("subset", [a; b]) ->          (* S ⊆ T : both ℙ(α) *)
    let elem = fresh () in
    unify (gen_exp bound a) (IPow elem);
    unify (gen_exp bound b) (IPow elem)
  | Rel (name, _) -> raise (Untypeable ("predicate operator: " ^ name))

(* --- grounding: resolve every code; unconstrained vars become fresh givens - *)

let given_seq = ref 0
let given_of : (int, int) Hashtbl.t = Hashtbl.create 16  (* tvar id → given # *)

let rec ground ic =
  match norm ic with
  | IInt -> Int
  | IBool -> Bool
  | IProd (a, b) -> Prod (ground a, ground b)
  | IPow a -> Pow (ground a)
  | IVar v ->
    match Hashtbl.find_opt given_of v.id with
    | Some n -> Given n
    | None -> let n = !given_seq in incr given_seq; Hashtbl.add given_of v.id n; Given n

(* --- entry points ---------------------------------------------------------- *)

let resolve_tbl tbl =
  let binding name ic acc = (name, ground ic) :: acc in
  List.sort (fun (a, _) (b, _) -> compare a b) (Hashtbl.fold binding tbl [])

(* Reconstruct both the free-variable result AND the bound-variable codes (the
   latter for the typed emitter's HT binder telescopes).  Free and bound are
   resolved with the same [given_of], so a tvar shared between a binder and a
   free var grounds to the same [Given]. *)
let reconstruct_full p : result * (string * code) list =
  counter := 0;
  given_seq := 0;
  Hashtbl.clear globals;
  Hashtbl.clear given_of;
  Hashtbl.clear bound_codes;
  try
    gen_prd [] p;
    (Typed (resolve_tbl globals), resolve_tbl bound_codes)
  with Untypeable reason -> (Unsupported reason, [])

let reconstruct p = fst (reconstruct_full p)

let rec string_of_code = function
  | Int -> "int"
  | Bool -> "bool"
  | Given n -> "G" ^ string_of_int n
  | Prod (a, b) -> "(prod " ^ string_of_code a ^ " " ^ string_of_code b ^ ")"
  | Pow a -> "(pow " ^ string_of_code a ^ ")"

let string_of_result = function
  | Unsupported reason -> "Unsupported: " ^ reason
  | Typed env ->
    let one (name, code) = name ^ ":" ^ string_of_code code in
    "Typed " ^ String.concat ", " (List.map one env)

let rec givens_of_code acc = function
  | Int | Bool -> acc
  | Given n -> n :: acc
  | Prod (a, b) -> givens_of_code (givens_of_code acc a) b
  | Pow a -> givens_of_code acc a

let givens = function
  | Unsupported _ -> []
  | Typed env ->
    List.sort_uniq compare
      (List.fold_left (fun acc (_, c) -> givens_of_code acc c) [] env)
