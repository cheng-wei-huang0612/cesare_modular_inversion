needs "/work/tools/audit.ml";;
tf_contract "TURN_FOLD_SUBROUTINE_STEPS" TURN_FOLD_SUBROUTINE_STEPS
 `!pc z ra. nonoverlapping (word pc,4616) (z,32) ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word pc /\ read X0 s = z /\ read X30 s = ra)
     (\s. read PC s = ra)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(z,32)])
     (\s. 7979)`;;
tf_closed "TF_FINAL_STORES_VALUE_N_CORRECT" TF_FINAL_STORES_VALUE_N_CORRECT;;
tf_closed "TF_RET_N_CORRECT" TF_RET_N_CORRECT;;
