needs "/work/arithmetic/last.ml";;
needs "/work/arithmetic/termination.ml";;

let TF_PIPELINE_INVERSE = prove
 (`!n. n < 2 EXP 256
       ==> tf_last (tf_at n 23) =
           if p_25519 divides n then 0 else inverse_mod p_25519 n`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TF_LAST_IF_UNIT THEN
  CONJ_TAC THENL
   [SIMP_TAC[TF_AT_INVARIANT; ARITH];
    DISCH_TAC THEN MATCH_MP_TAC X24_FINAL_F_NONZERO_CASES THEN
    ASM_REWRITE_TAC[]]);;
