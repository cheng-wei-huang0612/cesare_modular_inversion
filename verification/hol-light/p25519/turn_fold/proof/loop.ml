needs "/work/model/layout.ml";;
(* 22 counter-controlled passes through the single CBNZ. *)
needs "/work/proof/resident.ml";;

let TF_COUNTER_N = prove
 (`!pc j. j < 22 ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 1952) /\ read X3 s = word(22 - j))
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 3248) /\ read X3 s = word(22 - SUC j))
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 324)`,
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s488" THEN
  ARM_QUICKSTEPS_TAC TURN_FOLD_EXEC [`read X3 s = k`;`(j:num) < m`] (489--812) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `22 - SUC j = (22 - j) - 1`] THEN
    ASM_SIMP_TAC[WORD_SUB;ARITH_RULE `j < 22 ==> 1 <= 22 - j`];
    MONOTONE_MAYCHANGE_TAC]);;

let TF_BRANCH_N = prove
 (`!pc j q. j <= 22 ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 3248) /\ read X3 s = word(22 - j) /\
          tf_active q s)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + (if j < 22 then 1952 else 3252)) /\
          read X3 s = word(22 - j) /\ tf_active q s)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 1)`,
  REWRITE_TAC[FORALL_PAIR_THM;tf_active;tf_delayed_matrix;x24_register_layout;
              tf_constants;tf_lane;tf_vec1;tf_encoded;ARITH] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s812" THEN
  ARM_STEPS_TAC TURN_FOLD_EXEC [813] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `22 - j < 2 EXP 64` ASSUME_TAC THENL
   [ARITH_TAC; ASM_SIMP_TAC[MOD_LT;ARITH_RULE `22 - j = 0 <=> ~(j < 22)`]] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MONOTONE_MAYCHANGE_TAC);;

let tf_loop_at = new_definition
 `tf_loop_at pc n j (s:armstate) <=>
     aligned_bytes_loaded s (word pc) turn_fold_mc /\
     read PC s = word(pc + (if j < 22 then 1952 else 3252)) /\
     read X3 s = word(22 - j) /\ tf_active (tf_at n j) s`;;

let TF_LOOP_AT_FUN = prove
 (`!pc n j. tf_loop_at pc n j =
    (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
     read PC s = word(pc + (if j < 22 then 1952 else 3252)) /\
     read X3 s = word(22 - j) /\ tf_active (tf_at n j) s)`,
  REWRITE_TAC[FUN_EQ_THM;tf_loop_at]);;

let TF_AT_SUC = prove
 (`!n j. tf_at n (SUC j) = tf_round(tf_at n j)`,
  REWRITE_TAC[tf_at;ITER]);;

let TF_ITERATION_N = prove
 (`!pc n j. j < 22 ==>
    ensures_n arm (tf_loop_at pc n j) (tf_loop_at pc n (SUC j))
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 325)`,
  REPEAT STRIP_TAC THEN
  let lt = ASSUME `j < 22` in
  let counter = MATCH_MP (SPECL [`pc:num`;`j:num`] TF_COUNTER_N) lt in
  let round = MATCH_MP (SPECL [`pc:num`;`n:num`;`j:num`;`tf_at n j`] TF_ROUND_N)
    (CONJ (MATCH_MP (ARITH_RULE `j < 22 ==> j < 23`) lt)
          (MATCH_MP (SPECL [`n:num`;`j:num`] TF_AT_INVARIANT)
           (MATCH_MP (ARITH_RULE `j < 22 ==> j <= 23`) lt))) in
  let branch = MATCH_MP (SPECL [`pc:num`;`SUC j`;`tf_at n (SUC j)`] TF_BRANCH_N)
    (MATCH_MP (ARITH_RULE `j < 22 ==> SUC j <= 22`) lt) in
  TF_CUT_TAC 324 1 (tf_pre branch) THENL
   [TF_MERGE_TAC counter round [tf_loop_at;lt]
     (STRIP_TAC THEN ASM_REWRITE_TAC[TF_AT_SUC]);
    REWRITE_TAC[TF_LOOP_AT_FUN] THEN MATCH_ACCEPT_TAC branch]);;

let TF_LOOP_CHAIN_N = prove
 (`!pc n j. j <= 22 ==>
    ensures_n arm (tf_loop_at pc n 0) (tf_loop_at pc n j)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 325 * j)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    MATCH_MP_TAC ENSURES_N_ALREADY THEN CONJ_TAC THENL
     [SIMP_TAC[]; REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                  GSYM SEQ_ASSOC] THEN SUBSUMED_ID_MAYCHANGE_TAC];
    DISCH_TAC THEN
    SUBGOAL_THEN `325 * SUC j = 325 * j + 325` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[CONJ_ASSOC] ENSURES_N_TRANS_SIMPLE) THEN
    EXISTS_TAC `tf_loop_at pc n j` THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        MAYCHANGE_IDEMPOT_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      MATCH_MP_TAC TF_ITERATION_N THEN ASM_ARITH_TAC]]);;

let TF_LOOP_N = prove
 (`!pc n. ensures_n arm (tf_loop_at pc n 0) (tf_loop_at pc n 22)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 7150)`,
  REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC
   (REWRITE_RULE[ARITH] (SPECL [`pc:num`;`n:num`;`22`] TF_LOOP_CHAIN_N)));;
