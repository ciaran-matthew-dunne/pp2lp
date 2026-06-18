(* Unit tests for Type_recon (MIGRATION.md 0.2): Set-code reconstruction over
   the PP AST.  Exercises the typeable fragment (arith / bool / membership /
   maplet / subset / strict-<), variable scoping, unification of inferred
   givens, clash detection, and the deferred-construct Unsupported reasons. *)

open Pp2lp
open Syntax_pp
module T = Type_recon

let failures = ref 0
let check name cond =
  if cond then Printf.printf "  ok    %s\n" name
  else (incr failures; Printf.printf "  FAIL  %s\n" name)

let lookup env name = List.assoc_opt name env

let typed_env label p =
  match T.reconstruct p with
  | T.Typed env -> env
  | T.Unsupported r ->
    incr failures; Printf.printf "  FAIL  %s (got Unsupported: %s)\n" label r; []

let () =
  (* 1. arithmetic forces ℤ: 1 ≤ x ∧ x ≤ 1 ⇒ x = 1 *)
  let p = Binary (Imp,
            Binary (And, Leq (Nat 1, Var "x"), Leq (Var "x", Nat 1)),
            Eq (Var "x", Nat 1)) in
  let env = typed_env "arith" p in
  check "arith: x : int" (lookup env "x" = Some T.Int);

  (* 2. bool(_) forces 𝔹; a propositional atom carries no Set code *)
  let env = typed_env "bool" (Eq (Var "b", BoolOf (Lift (Var "p")))) in
  check "bool: b : bool" (lookup env "b" = Some T.Bool);
  check "bool: prop atom p has no code" (lookup env "p" = None);

  (* 2b. a boolean literal forces 𝔹 and is not itself a free variable *)
  let env = typed_env "bool-lit" (Eq (Var "b", Var "TRUE")) in
  check "bool-lit: b : bool" (lookup env "b" = Some T.Bool);
  check "bool-lit: TRUE has no code" (lookup env "TRUE" = None);

  (* 3. membership x : S forces S = ℙ(typeof x), both abstract givens *)
  let env = typed_env "mem" (Mem ([Var "x"], Var "S")) in
  (match lookup env "x", lookup env "S" with
   | Some (T.Given n), Some (T.Pow (T.Given m)) ->
     check "mem: S = pow (typeof x)" (n = m)
   | _ -> check "mem: S = pow (typeof x)" false);

  (* 4. tuple membership (x,y) : R forces R = ℙ(typeof x × typeof y) *)
  let env = typed_env "maplet-mem" (Mem ([Var "x"; Var "y"], Var "R")) in
  (match lookup env "x", lookup env "y", lookup env "R" with
   | Some cx, Some cy, Some (T.Pow (T.Prod (a, b))) ->
     check "maplet-mem: R = pow (prod x y)" (cx = a && cy = b)
   | _ -> check "maplet-mem: R = pow (prod x y)" false);

  (* 5. mixing 𝔹 and ℤ on one var clashes → whole goal Unsupported *)
  let p = Binary (And, Eq (Var "x", BoolOf (Lift (Var "p"))), Leq (Var "x", Nat 0)) in
  check "clash → Unsupported" (T.reconstruct p = T.Unsupported "type clash");

  (* 6. function application is the deferred crux *)
  let p = Eq (App ("f", [Var "x"]), Nat 0) in
  check "App → Unsupported"
    (T.reconstruct p = T.Unsupported "function application (App)");

  (* 6b. an uninterpreted set operator names itself in the reason *)
  let p = Mem ([Var "x"], SetOp ("prod", [Var "a"; Var "b"])) in
  check "SetOp → Unsupported names op"
    (T.reconstruct p = T.Unsupported "set operator: prod");

  (* 7. ⊆ types both sides as ℙ of the same element code *)
  let env = typed_env "subset" (Rel ("subset", [Var "S"; Var "T"])) in
  (match lookup env "S", lookup env "T" with
   | Some (T.Pow a), Some (T.Pow b) -> check "subset: S,T : pow α (same)" (a = b)
   | _ -> check "subset: S,T : pow α (same)" false);

  (* 8. a bound variable is not a free variable of the goal *)
  let env = typed_env "binder" (Bind (Bang, ["x"], Leq (Var "x", Var "x"))) in
  check "binder: bound x not free" (env = []);

  (* 8b. reconstruct_full exposes the bound variable's inferred code *)
  let (res, bound) = T.reconstruct_full (Bind (Bang, ["x"], Leq (Var "x", Var "x"))) in
  check "reconstruct_full: free env empty" (res = T.Typed []);
  check "reconstruct_full: bound x : int" (List.assoc_opt "x" bound = Some T.Int);

  (* 9. strict < types its operands as integers *)
  let env = typed_env "lt" (Rel ("lt", [Var "x"; Var "y"])) in
  check "lt: x,y : int"
    (lookup env "x" = Some T.Int && lookup env "y" = Some T.Int);

  (* 10. givens: the per-goal abstract given-set declarations a typed goal needs *)
  check "givens: x:S has one given"
    (List.length (T.givens (T.reconstruct (Mem ([Var "x"], Var "S")))) = 1);
  check "givens: (x,y):R has two givens"
    (List.length (T.givens (T.reconstruct (Mem ([Var "x"; Var "y"], Var "R")))) = 2);
  check "givens: pure arith has none"
    (T.givens (T.reconstruct (Leq (Nat 1, Var "x"))) = []);
  check "givens: Unsupported has none"
    (T.givens (T.reconstruct (Eq (App ("f", [Var "x"]), Nat 0))) = []);

  if !failures = 0 then print_string "ALL PASS\n"
  else (Printf.printf "%d FAILURE(S)\n" !failures; exit 1)
