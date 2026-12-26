needs "/work/tools/audit.ml";;
needs "/work/proof/join.ml";;
tf_closed "TF_FIRST_PAIR_N" TF_FIRST_PAIR_N;;
tf_closed "TF_TWELVE_STEPS1" TF_TWELVE_STEPS1;;
tf_closed "TF_TWELVE_STEPS2" TF_TWELVE_STEPS2;;
tf_contract "TF_SCALAR_OPENING_N" TF_SCALAR_OPENING_N
 `!pc d f g. tf_delta_range d ==>
    ensures_n arm
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + 760) /\ tf_lane 0 (tf_vec1 0 (d,f,g)) s)
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + 1828) /\ tf_lane 4 (tf_vec2 12 (d,f,g)) s)
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
      (\s. 267)`;;
tf_contract "TF_SCALAR_BODY_N" TF_SCALAR_BODY_N
 `!pc d f g. tf_delta_range d ==>
    ensures_n arm
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + 1964) /\ tf_lane 0 (tf_vec1 0 (d,f,g)) s)
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + 3128) /\ tf_lane 4 (tf_vec2 12 (d,f,g)) s)
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
      (\s. 291)`;;
tf_contract "TF_SCALAR_CLOSING_N" TF_SCALAR_CLOSING_N
 `!pc d f g. tf_delta_range d ==>
    ensures_n arm
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + 3260) /\ tf_lane 0 (tf_vec1 0 (d,f,g)) s)
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + 4296) /\ tf_lane 5 (tf_vec2 12 (d,f,g)) s)
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
      (\s. 259)`;;
needs "/work/proof/seed_join.ml";;
tf_closed "TF12_TWELVE_STEPS" TF12_TWELVE_STEPS;;
tf_closed "TF_SEED_SCALAR_N" TF_SEED_SCALAR_N;;
