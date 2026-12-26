needs "/work/safety/chain.ml";;

let TF_TRACE_LR_N = prove
 (`!pc x z e ra. nonoverlapping (word pc,4616) (z,32) ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word pc /\ read X0 s = z /\ read X1 s = x /\
          read events s = e /\ read X30 s = ra)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4612) /\ read events s = APPEND (tf_body_trace pc x z) e /\
          read X30 s = ra)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(z,32)])
     (\s. 7978)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ::
              !simulation_precanon_thms) THEN
  ENSURES_FORGET_COMPONENTS_TAC [`X30`] THEN
  MATCH_ACCEPT_TAC(REWRITE_RULE(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ::
                  !simulation_precanon_thms)
    (MATCH_MP (SPECL [`pc:num`;`x:int64`;`z:int64`;`e:uarch_event list`] TURN_FOLD_TRACE_N)
      (ASSUME `nonoverlapping (word pc:int64,4616) (z:int64,32)`))));;

let TURN_FOLD_SUBROUTINE_TRACE_N = prove
 (`!pc x z e ra. nonoverlapping (word pc,4616) (z,32) ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word pc /\ read X0 s = z /\ read X1 s = x /\
          read events s = e /\ read X30 s = ra)
     (\s. read PC s = ra /\ read events s = APPEND (tf_trace pc x z ra) e)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(z,32)])
     (\s. 7979)`,
  REPEAT STRIP_TAC THEN
  TF_TRACE_TRANS_TAC 7978 1
    `\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
         read PC s = word(pc + 4612) /\ read events s = APPEND (tf_body_trace pc x z) e /\
         read X30 s = ra` THENL
   [MATCH_MP_TAC TF_TRACE_LR_N THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[tf_trace;APPEND] THEN MATCH_ACCEPT_TAC TF_TRACE_RET_N]);;
