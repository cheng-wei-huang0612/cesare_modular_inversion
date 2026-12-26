needs "/work/proof/loop.ml";;
needs "/work/tools/audit.ml";;
tf_closed "TF_OPENING_CHAIN_N" TF_OPENING_CHAIN_N;;
tf_closed "TF_BODY_CHAIN_N" TF_BODY_CHAIN_N;;
tf_closed "TF_EMITTED_LANE" TF_EMITTED_LANE;;
tf_closed "TF_ROUND_N" TF_ROUND_N;;
tf_closed "TF_ITERATION_N" TF_ITERATION_N;;
tf_contract "TF_LOOP_N" TF_LOOP_N
 `!pc n. ensures_n arm (tf_loop_at pc n 0) (tf_loop_at pc n 22)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 7150)`;;
needs "/work/proof/opening.ml";;
tf_closed "TF_RADIX_N" TF_RADIX_N;;
tf_closed "TF_SEED_TAIL_N" TF_SEED_TAIL_N;;
tf_closed "TF_ENTRY_N" TF_ENTRY_N;;
tf_closed "TF_OPENING_UPDATE_N" TF_OPENING_UPDATE_N;;
tf_closed "TF_INITIAL_N" TF_INITIAL_N;;
tf_contract "TF_TO_FINAL_N" TF_TO_FINAL_N
 `!x n pc. n < 2 EXP 256 ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word pc /\ read X1 s = x /\ bignum_from_memory (x,4) s = n)
     (tf_loop_at pc n 22)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 7638)`;;
