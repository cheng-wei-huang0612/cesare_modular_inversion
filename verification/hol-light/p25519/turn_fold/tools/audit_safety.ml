needs "/work/tools/audit.ml";;
needs "/work/safety/independent.ml";;
tf_closed "TF_TRACE_ITER_N" TF_TRACE_ITER_N;;
tf_closed "TF_INBOUNDS" TF_INBOUNDS;;
tf_contract "TF_TRACE_LENGTH" TF_TRACE_LENGTH
 `!pc x z ra. LENGTH(tf_trace pc x z ra) = 27`;;
tf_closed "TURN_FOLD_TRACE_N" TURN_FOLD_TRACE_N;;
tf_contract "TURN_FOLD_SUBROUTINE_TRACE_N" TURN_FOLD_SUBROUTINE_TRACE_N
 `!pc x z e ra. nonoverlapping (word pc,4616) (z,32) ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word pc /\ read X0 s = z /\ read X1 s = x /\
          read events s = e /\ read X30 s = ra)
     (\s. read PC s = ra /\ read events s = APPEND (tf_trace pc x z ra) e)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(z,32)])
     (\s. 7979)`;;
tf_contract "TURN_FOLD_SAFE" TURN_FOLD_SAFE tf_safe_goal;;
tf_contract "TURN_FOLD_SUBROUTINE_SAFE" TURN_FOLD_SUBROUTINE_SAFE tf_subroutine_safe_goal;;
tf_contract "TURN_FOLD_TRACE_INDEPENDENT" TURN_FOLD_TRACE_INDEPENDENT tf_independent_goal;;
