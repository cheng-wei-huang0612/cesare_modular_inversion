needs "/work/safety/events.ml";;

let TF_TRACE_INIT_N = prove
 (`!pc x z e. ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word pc /\ read X0 s = z /\ read X1 s = x /\ read events s = e)
     (tf_traced pc z (APPEND (tf_loads x) e) 0)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 488)`,
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ARM_QUICKSTEPS_TAC TURN_FOLD_EXEC TF_KEEP_TRACE (1--488) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[tf_traced;tf_jumps;tf_loads;APPEND;ARITH] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MONOTONE_MAYCHANGE_TAC);;
