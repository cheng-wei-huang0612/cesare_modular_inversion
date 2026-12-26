needs "/work/safety/events.ml";;

let TF_TRACE_TAIL_N = prove
 (`!pc z e. ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 3252) /\ read X0 s = z /\ read events s = e)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4604) /\ read X0 s = z /\ read events s = e)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 338)`,
  REPEAT GEN_TAC THEN
  ARM_QUICKSIM_TAC TURN_FOLD_EXEC [`read events s = e`;`read X0 s = z`] (814--1151) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MONOTONE_MAYCHANGE_TAC);;

let TF_TRACE_STORE_N = prove
 (`!pc z e. nonoverlapping (word pc,4616) (z,32) ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4604) /\ read X0 s = z /\ read events s = e)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4612) /\ read events s = APPEND (tf_stores z) e)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(z,32)])
     (\s. 2)`,
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s1151" THEN
  ARM_STEPS_TAC TURN_FOLD_EXEC [1152;1153] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[tf_stores;APPEND;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MONOTONE_MAYCHANGE_TAC);;

let TF_TRACE_RET_N = prove
 (`!pc z e ra.
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4612) /\ read events s = e /\ read X30 s = ra)
     (\s. read PC s = ra /\ read events s = CONS (EventJump (word(pc + 4612),ra)) e)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(z,32)])
     (\s. 1)`,
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s1153" THEN
  ARM_STEPS_TAC TURN_FOLD_EXEC [1154] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MONOTONE_MAYCHANGE_TAC);;
