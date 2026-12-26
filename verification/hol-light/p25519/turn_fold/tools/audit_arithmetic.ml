needs "/work/arithmetic/termination.ml";;
needs "/work/tools/audit.ml";;
tf_contract "prime" PRIME_P25519 `prime p_25519`;;
tf_contract "termination" X24_DIVSTEPS_588_END
 `!n. n < 2 EXP 256
       ==> divstep_g 588 (&1,&p_25519,&(n MOD p_25519)) = &0 /\
           abs(divstep_f 588 (&1,&p_25519,&(n MOD p_25519))) =
           gcd(&p_25519,&(n MOD p_25519))`;;
tf_closed "TF12_PACKED_WORDS" TF12_PACKED_WORDS;;
tf_closed "TF_PAIRED_DELTA" TF_PAIRED_DELTA;;
tf_closed "FF_LOOKAHEAD_WORDS_TO_PENDING_ROWS" FF_LOOKAHEAD_WORDS_TO_PENDING_ROWS;;
tf_closed "X24_FF_REGULAR_BOUNDARY_NEGATIVE_STEP" X24_FF_REGULAR_BOUNDARY_NEGATIVE_STEP;;
tf_closed "TF_ROW_LOW" TF_ROW_LOW;;
tf_closed "TF_ROW_BOUND" TF_ROW_BOUND;;

tf_contract "TF_PIPELINE_INVERSE" TF_PIPELINE_INVERSE
 `!n. n < 2 EXP 256
       ==> tf_last (tf_at n 23) =
           if p_25519 divides n then 0 else inverse_mod p_25519 n`;;
tf_closed "TF_FOLDED_COLUMNS" TF_FOLDED_COLUMNS;;
tf_closed "TF_CARRY60" TF_CARRY60;;
tf_closed "TF_PREFIX_LOOKAHEAD" TF_PREFIX_LOOKAHEAD;;
needs "/work/arithmetic/columns.ml";;
tf_closed "TF_COLUMNS" TF_COLUMNS;;
