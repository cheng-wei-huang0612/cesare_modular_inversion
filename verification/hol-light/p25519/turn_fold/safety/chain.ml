(* Trace refinement is independent of the arithmetic values and their ranges. *)
needs "/work/safety/init.ml";;
needs "/work/safety/iteration.ml";;
needs "/work/safety/tail.ml";;

let TF_TRACE_TRANS_TAC m n pred =
  let sum = SYM(NUM_REDUCE_CONV
    (subst [mk_small_numeral m,`m:num`;mk_small_numeral n,`n:num`] `m+n:num`)) in
  GEN_REWRITE_TAC (RAND_CONV o ABS_CONV) [sum] THEN
  MATCH_MP_TAC(REWRITE_RULE[CONJ_ASSOC] ENSURES_N_TRANS_SIMPLE) THEN
  EXISTS_TAC pred THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
      MAYCHANGE_IDEMPOT_TAC; ALL_TAC]; ALL_TAC];;

let TF_TRACE_CHAIN_N = prove
 (`!pc z e j. j <= 22 ==>
    ensures_n arm (tf_traced pc z e 0) (tf_traced pc z e j)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 325 * j)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    MATCH_MP_TAC ENSURES_N_ALREADY THEN CONJ_TAC THENL
     [SIMP_TAC[]; REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                  GSYM SEQ_ASSOC] THEN SUBSUMED_ID_MAYCHANGE_TAC];
    DISCH_TAC THEN
    SUBGOAL_THEN `325 * SUC j = 325 * j + 325` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[CONJ_ASSOC] ENSURES_N_TRANS_SIMPLE) THEN
    EXISTS_TAC `tf_traced pc z e j` THEN CONJ_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        MAYCHANGE_IDEMPOT_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      MATCH_MP_TAC TF_TRACE_ITER_N THEN ASM_ARITH_TAC]]);;

let TF_TRACE_BEFORE_N = prove
 (`!pc x z e. ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word pc /\ read X0 s = z /\ read X1 s = x /\ read events s = e)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4604) /\ read X0 s = z /\
          read events s = APPEND (tf_jumps pc 22) (APPEND (tf_loads x) e))
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 7976)`,
  REPEAT GEN_TAC THEN
  TF_TRACE_TRANS_TAC 488 7488 `tf_traced pc z (APPEND (tf_loads x) e) 0` THENL
   [MATCH_ACCEPT_TAC TF_TRACE_INIT_N; ALL_TAC] THEN
  TF_TRACE_TRANS_TAC 7150 338 `tf_traced pc z (APPEND (tf_loads x) e) 22` THENL
   [MATCH_ACCEPT_TAC (REWRITE_RULE[ARITH] (SPECL
     [`pc:num`;`z:int64`;`APPEND (tf_loads x) (e:uarch_event list)`;`22`] TF_TRACE_CHAIN_N));
    MATCH_MP_TAC ENSURES_N_PRECONDITION_THM THEN
    EXISTS_TAC `\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
                    read PC s = word(pc + 3252) /\ read X0 s = z /\
                    read events s = APPEND (tf_jumps pc 22) (APPEND (tf_loads x) e)` THEN
    CONJ_TAC THENL [SIMP_TAC[tf_traced;ARITH]; MATCH_ACCEPT_TAC TF_TRACE_TAIL_N]]);;

let TURN_FOLD_TRACE_N = prove
 (`!pc x z e. nonoverlapping (word pc,4616) (z,32) ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word pc /\ read X0 s = z /\ read X1 s = x /\ read events s = e)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4612) /\ read events s = APPEND (tf_body_trace pc x z) e)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(z,32)])
     (\s. 7978)`,
  REPEAT STRIP_TAC THEN
  TF_TRACE_TRANS_TAC 7976 2
   `\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
        read PC s = word(pc + 4604) /\ read X0 s = z /\
        read events s = APPEND (tf_jumps pc 22) (APPEND (tf_loads x) e)` THENL
   [MATCH_MP_TAC ENSURES_N_FRAME_SUBSUMED THEN
    EXISTS_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events]` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN SUBSUMED_MAYCHANGE_TAC;
      MATCH_ACCEPT_TAC TF_TRACE_BEFORE_N];
    REWRITE_TAC[tf_body_trace;GSYM APPEND_ASSOC] THEN
    MATCH_MP_TAC TF_TRACE_STORE_N THEN ASM_REWRITE_TAC[]]);;
