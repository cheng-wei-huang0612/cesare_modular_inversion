(* Full memory-to-memory refinement and AAPCS64 corollaries. *)
needs "/work/proof/sign.ml";;
needs "/work/proof/composition.ml";;

let TF_FROM_TAIL_N = prove
 (`!pc n q. n < 2 EXP 256 /\ tf_resident n 23 q ==>
    ensures_n arm (tf_tail_state pc q)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4604) /\
          bignum_of_wordlist [read X8 s;read X3 s;read X12 s;read X5 s] =
            tf_last q)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 77)`,
  REWRITE_TAC[FORALL_PAIR_THM;tf_resident] THEN
  MAP_EVERY X_GEN_TAC [`pc:num`;`n:num`;`fl:int list`;`gl:int list`;
    `vl:int list`;`sl:int list`;`u:int`;`r:int`;`v:int`;`ss:int`;`d:int`] THEN
  STRIP_TAC THEN
  let bd = ASSUME `x24_regular_boundary n 23 fl gl vl sl u r v ss d` in
  STRIP_ASSUME_TAC (MATCH_MP TF_BOUNDARY_FACTS bd) THEN
  REWRITE_TAC[ensures_n;tf_tail_state;tf_last_rows;LET_DEF;LET_END_DEF] THEN
  X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN
  let dot = SPECL [`pc:num`;`k:int`;`--x24_radix30 fl`;`--x24_radix30 gl`;
      `vl:int list`;`sl:int list`;`read X9 s`;`read X13 s`;`--u:int`;`--v:int`]
    TF_DOT_EXIT_N in
  let sign = MATCH_MP TF_SIGN_RESULT (CONJ (ASSUME `n < 2 EXP 256`) (CONJ bd
    (CONJ (ASSUME `tf_project48 fl (read X9 s)`)
          (ASSUME `tf_project48 gl (read X13 s)`)))) in
  MP_TAC dot THEN ANTS_TAC THENL
   [REWRITE_TAC[INT_ABS_NEG] THEN REPEAT CONJ_TAC THEN
    (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE ASM_REWRITE_TAC[]);
    DISCH_THEN(fun th -> MATCH_MP_TAC (SPEC `s:armstate`
      (REWRITE_RULE[ensures_n;sign] th))) THEN ASM_REWRITE_TAC[]]);;

let TF_FINAL_N = prove
 (`!pc n. n < 2 EXP 256 ==>
    ensures_n arm (tf_loop_at pc n 22)
     (\s. bignum_of_wordlist [read X8 s;read X3 s;read X12 s;read X5 s] =
            tf_last (tf_at n 23))
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 338)`,
  REPEAT STRIP_TAC THEN
  let inv i = REWRITE_RULE[ARITH] (SPECL [`n:num`;i] TF_AT_INVARIANT) in
  let tail = MATCH_MP (SPECL [`pc:num`;`n:num`;`tf_at n 22`] TF_TAIL_N) (inv `22`)
  and finish = MATCH_MP (SPECL [`pc:num`;`n:num`;`tf_at n 23`] TF_FROM_TAIL_N)
    (CONJ (ASSUME `n < 2 EXP 256`) (inv `23`)) in
  TF_CUT_TAC 261 77 (tf_pre finish) THENL
   [ONCE_REWRITE_TAC[REWRITE_RULE[ARITH] (SPECL [`n:num`;`22`] TF_AT_SUC)]
    THEN TF_FROM_TAC tail [tf_loop_at;ARITH];
    MATCH_MP_TAC ENSURES_N_POSTCONDITION_THM THEN EXISTS_TAC (tf_post finish) THEN
    CONJ_TAC THENL [SIMP_TAC[];MATCH_ACCEPT_TAC finish]]);;

let TURN_FOLD_REGISTERS = prove
 (tf_register_goal,
  REPEAT STRIP_TAC THEN TF_CUT_TAC 7638 338 `tf_loop_at pc n 22` THENL
   [MATCH_MP_TAC TF_TO_FINAL_N; MATCH_MP_TAC TF_FINAL_N] THEN ASM_REWRITE_TAC[]);;

let TURN_FOLD_N_CORRECT = MATCH_MP TF_CORE_IF_REGISTERS TURN_FOLD_REGISTERS;;
let TURN_FOLD_SUBROUTINE_N_CORRECT = MATCH_MP TF_ABI_N_IF_REGISTERS TURN_FOLD_REGISTERS;;
let TURN_FOLD_SUBROUTINE_CORRECT = MATCH_MP TF_ABI_IF_REGISTERS TURN_FOLD_REGISTERS;;
