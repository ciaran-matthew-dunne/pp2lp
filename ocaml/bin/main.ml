(* pp2lp CLI: read one .replay file and emit Lambdapi source to stdout.
   No filesystem orchestration. *)

let die fmt =
  Printf.ksprintf (fun s -> prerr_string s; prerr_newline (); exit 1) fmt

let with_replay_open fp f =
  try f fp with
  | Pp2lp.Parse_replay.Bad_replay m -> die "parse error in %s: %s" fp m
  | Pp2lp.Proof_tree.Bad_replay m  -> die "tree-build error in %s: %s" fp m
  | Failure m -> die "%s: %s" fp m
  | exn -> die "%s: %s" fp (Printexc.to_string exn)

(* Side-channel provenance map: one TSV line per emitted primary tactic,
   `lp_line \t rule \t replay_line \t goal`.  Keeps the generated .lp clean —
   no comments — while the CLI can still map an error line back to its rule. *)
let write_map path prov =
  let oc = open_out path in
  Fun.protect ~finally:(fun () -> close_out oc) (fun () ->
    List.iter (fun (line, (p : Pp2lp.Lp_tree.prov)) ->
      let g = String.map (fun c -> if c = '\t' || c = '\n' then ' ' else c) p.goal in
      Printf.fprintf oc "%d\t%s\t%d\t%s\n" line p.rule p.replay_line g) prov)

let emit_replay ?map_file fp =
  with_replay_open fp (fun fp ->
    let text, prov = Pp2lp.Reconstruct.reconstruct_symbol fp in
    print_string text;
    Option.iter (fun path -> write_map path prov) map_file)

(* Type-reconstruction coverage probe (MIGRATION.md 0.3): print the inferred
   Set codes for the replay's goal, or `Unsupported: <reason>`.  One line, so a
   harness can tally reasons across a suite. *)
let recon_replay fp =
  with_replay_open fp (fun fp ->
    let goal = Pp2lp.Reconstruct.goal_of_replay fp in
    print_endline (Pp2lp.Type_recon.string_of_result (Pp2lp.Type_recon.reconstruct goal)))

(* Forked typed-emit path (MIGRATION.md Phase 3): render the goal in the typed
   Set-coded encoding (a declaration, goal-side walking skeleton) for checking
   against pp2lp.typed.Prelude.  The old `emit` path is untouched. *)
let typed_emit_replay fp =
  with_replay_open fp (fun fp ->
    let goal = Pp2lp.Reconstruct.goal_of_replay fp in
    match Pp2lp.Emit_typed.emit_goal_decl "goal" goal with
    | Some s -> print_string s
    | None -> die "%s: typed emit dropped the goal (Unsupported)" fp)

(* Full typed proof (MIGRATION.md 3.5): typed goal + the reused proof term
   rendered typed, against pp2lp.typed.Rules. *)
let typed_proof_replay fp =
  with_replay_open fp (fun fp ->
    let goal, tree = Pp2lp.Reconstruct.goal_and_tree_of_replay fp in
    match Pp2lp.Emit_typed.emit_symbol "goal" goal tree with
    | Some s -> print_string s
    | None -> die "%s: typed proof emit dropped the goal" fp)

let usage () =
  prerr_endline "Usage:";
  prerr_endline "  pp2lp emit [--map F] REPLAY  clean Lambdapi to stdout (+ provenance TSV to F)";
  prerr_endline "  pp2lp recon REPLAY    type-reconstruction result for the goal (0.3 probe)";
  prerr_endline "  pp2lp typed-emit REPLAY  typed goal declaration to stdout (Phase 3 skeleton)";
  prerr_endline "  pp2lp typed-proof REPLAY  full typed proof to stdout (Phase 3.5)";
  prerr_endline "  pp2lp REPLAY          alias for: pp2lp emit REPLAY";
  prerr_endline "  pp2lp -h | --help     this help"

let () =
  match Array.to_list Sys.argv with
  | [_; ("--help" | "-help" | "-h")]      -> usage ()
  | [_; "emit"; "--map"; path; fp]        -> emit_replay ~map_file:path fp
  | [_; "emit"; fp]                       -> emit_replay fp
  | [_; "recon"; fp]                      -> recon_replay fp
  | [_; "typed-emit"; fp]                 -> typed_emit_replay fp
  | [_; "typed-proof"; fp]                -> typed_proof_replay fp
  | [_; fp] when fp <> "" && fp.[0] <> '-' -> emit_replay fp
  | _ -> usage (); exit 1
