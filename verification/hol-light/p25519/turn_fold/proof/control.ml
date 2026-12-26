(* The prologue includes the alignment NOP. X3 counts 22 more updates. *)
needs "/work/model/machine_code.ml";;

let TF_KEEP_CONTROL =
 [`read X0 s = z`; `read X3 s = k`; `(a:num) < b`];;

let tf_x0_counter_at = new_definition
 `tf_x0_counter_at pc off z k (st:armstate) <=>
    aligned_bytes_loaded st (word pc) turn_fold_mc /\
    read PC st = word(pc + off) /\
    read X0 st = z /\
    read X3 st = word k`;;

let TF_INITIALIZATION_X0_N_CORRECT = prove
 (`!pc z.
      ensures_n arm
       (\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
             read PC st = word pc /\
             read X0 st = z)
       (\st. tf_x0_counter_at pc 1952 z 22 st)
       (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
       (\st. 488)`,
  REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0x0" THEN
  ARM_QUICKSTEPS_TAC TURN_FOLD_EXEC TF_KEEP_CONTROL (1--488) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[tf_x0_counter_at] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MONOTONE_MAYCHANGE_TAC);;

let TF_X0_CONTINUE_ITERATION_N_CORRECT = prove
 (`!pc z k.
      1 < k /\ k < 2 EXP 64
      ==> ensures_n arm
           (\st. tf_x0_counter_at pc 1952 z k st)
           (\st. tf_x0_counter_at pc 1952 z (k - 1) st)
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
           (\st. 325)`,
  REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s488x0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tf_x0_counter_at]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  ARM_QUICKSTEPS_TAC TURN_FOLD_EXEC TF_KEEP_CONTROL (489--813) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[tf_x0_counter_at] THEN
  SUBGOAL_THEN
   `word_sub (word k) (word 1):int64 = word(k - 1)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:num`; `1:num`]
      (INST_TYPE [`:64`,`:N`] WORD_SUB)) THEN
    ASM_SIMP_TAC[ARITH_RULE `1 < k ==> 1 <= k`] THEN MESON_TAC[];
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `k - 1 < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;
      MP_TAC(SPECL [`k - 1`; `2 EXP 64`] MOD_LT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `~(k - 1 = 0)` ASSUME_TAC THENL
       [ASM_ARITH_TAC;
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        MONOTONE_MAYCHANGE_TAC]]]);;

let TF_X0_EXIT_ITERATION_N_CORRECT = prove
 (`!pc z.
      ensures_n arm
       (\st. tf_x0_counter_at pc 1952 z 1 st)
       (\st. tf_x0_counter_at pc 3252 z 0 st)
       (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
       (\st. 325)`,
  REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s488exitx0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tf_x0_counter_at]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  ARM_QUICKSTEPS_TAC TURN_FOLD_EXEC TF_KEEP_CONTROL (489--813) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[tf_x0_counter_at] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MONOTONE_MAYCHANGE_TAC);;

let TF_X0_CONTINUE_CHAIN_N_CORRECT = prove
 (`!pc z j.
      j <= 21
      ==> ensures_n arm
           (\st. tf_x0_counter_at pc 1952 z 22 st)
           (\st. tf_x0_counter_at pc 1952 z (22 - j) st)
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
           (\st. 325 * j)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    MATCH_MP_TAC ENSURES_N_ALREADY THEN CONJ_TAC THENL
     [SIMP_TAC[];
      REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                  GSYM SEQ_ASSOC] THEN
      SUBSUMED_ID_MAYCHANGE_TAC];
    DISCH_TAC THEN
    SUBGOAL_THEN `j <= 21` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `j < 21` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `325 * SUC j = 325 * j + 325` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_N_POSTCONDITION_THM THEN
    EXISTS_TAC
     `\st. tf_x0_counter_at pc 1952 z ((22 - j) - 1) st` THEN
    CONJ_TAC THENL
     [BETA_TAC THEN GEN_TAC THEN
      SUBGOAL_THEN `22 - j - 1 = 22 - SUC j` SUBST1_TAC THENL
       [ASM_ARITH_TAC; SIMP_TAC[]];
      MATCH_MP_TAC(REWRITE_RULE[CONJ_ASSOC] ENSURES_N_TRANS_SIMPLE) THEN
      EXISTS_TAC `\st. tf_x0_counter_at pc 1952 z (22 - j) st` THEN
      CONJ_TAC THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
          MAYCHANGE_IDEMPOT_TAC;
          MATCH_ACCEPT_TAC
           (MATCH_MP
            (ASSUME
             `j <= 21
              ==> ensures_n arm
                   (\st. tf_x0_counter_at pc 1952 z 22 st)
                   (\st. tf_x0_counter_at pc 1952 z (22 - j) st)
                   (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                    MAYCHANGE [events])
                   (\st. 325 * j)`)
            (ASSUME `j <= 21`))];
        MP_TAC(SPECL [`pc:num`; `z:int64`; `22 - j`]
         TF_X0_CONTINUE_ITERATION_N_CORRECT) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL
           [ASM_ARITH_TAC;
            CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC];
          REWRITE_TAC[ETA_AX]]]]]);;

let TF_X0_LOOP_PHASE_N_CORRECT =
  let raw = prove
   (`!pc z.
      ensures_n arm
       (\st. tf_x0_counter_at pc 1952 z 22 st)
       (\st. tf_x0_counter_at pc 3252 z 0 st)
       (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
       (\st. 325 * 21 + 325)`,
    REPEAT GEN_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[CONJ_ASSOC] ENSURES_N_TRANS_SIMPLE) THEN
    EXISTS_TAC `\st. tf_x0_counter_at pc 1952 z 1 st` THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        MAYCHANGE_IDEMPOT_TAC;
        MP_TAC(SPECL [`pc:num`; `z:int64`; `21`]
         TF_X0_CONTINUE_CHAIN_N_CORRECT) THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ETA_AX]];
      MATCH_ACCEPT_TAC
       (SPECL [`pc:num`; `z:int64`] TF_X0_EXIT_ITERATION_N_CORRECT)]) in
  REWRITE_RULE[ARITH] raw;;

let TF_ENTRY_TO_FINAL_X0_N_CORRECT =
  let raw = prove
   (`!pc z.
      ensures_n arm
       (\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
             read PC st = word pc /\
             read X0 st = z)
       (\st. tf_x0_counter_at pc 3252 z 0 st)
       (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
       (\st. 488 + 7150)`,
    REPEAT GEN_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[CONJ_ASSOC] ENSURES_N_TRANS_SIMPLE) THEN
    EXISTS_TAC `\st. tf_x0_counter_at pc 1952 z 22 st` THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        MAYCHANGE_IDEMPOT_TAC;
        MATCH_ACCEPT_TAC
         (SPECL [`pc:num`; `z:int64`] TF_INITIALIZATION_X0_N_CORRECT)];
      MATCH_ACCEPT_TAC
       (SPECL [`pc:num`; `z:int64`] TF_X0_LOOP_PHASE_N_CORRECT)]) in
  REWRITE_RULE[ARITH] raw;;
