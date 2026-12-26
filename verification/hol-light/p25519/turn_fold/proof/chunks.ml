(* The repeated inverse of 19 is truncated by SBFX at bit 24. *)
needs "/work/proof/dot.ml";;
needs "/work/arithmetic/closing.ml";;

let TF_LOW_INVERSE = prove
 (`!a x:int.
   (word_subword (word_add (word_mul (iword a) (word 30340039828032027))
       (iword x):int64) (0,24):int64) =
   word_subword (iword(a * &7064091 + x):int64) (0,24)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_IWORD;GSYM IWORD_INT_MUL;GSYM IWORD_INT_ADD] THEN
  SIMP_TAC[WORD_SUBWORD_IWORD; DIMINDEX_64;ARITH_RULE `0 + 24 <= 64`;
    INT_POW;INT_DIV_1] THEN
  AP_TERM_TAC THEN REWRITE_TAC[INT_REM_EQ;int_congruent] THEN
  EXISTS_TAC `&1808407296 * a:int` THEN CONV_TAC INT_RING);;

let TF_HIGH_JOIN = prove
 (`!x y:int64. word_or (word_and x (word 32767)) (word_shl y 15) =
    word_add (word_and x (word 32767)) (word_shl y 15)`,
  BITBLAST_TAC);;

let TF_CHUNKS_N = prove
 (`!pc a b c d e f g h i neg.
     abs a < &2 pow 54 /\ abs c < &2 pow 54 /\ abs e < &2 pow 54 /\
     abs g < &2 pow 54 /\ abs i <= &2 pow 55 ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4432) /\
          tf_dots a b c d e f g h i neg s)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4528) /\
          read X16 s = iword(tf_negate neg (tf_chunk (tf_a0 a i) b c)) /\
          read X11 s = iword(tf_negate neg (tf_chunk c d e)) /\
          read X12 s = iword(tf_negate neg (tf_chunk e f g)) /\
          read X14 s = iword(tf_negate neg (tf_chunk g h (tf_i8 a i))) /\
          read X10 s = iword(tf_negate neg (tf_i8 a i div &2 pow 24)) /\
          read X15 s = word 18446744073709551597)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 24)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tf_dots] THEN
  ENSURES_INIT_TAC "s1108" THEN ARM_VSTEPS_TAC TURN_FOLD_EXEC (1109--1132) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONJ_TAC THENL [ALL_TAC; MONOTONE_MAYCHANGE_TAC] THEN
  SUBGOAL_THEN `word_ishr (iword i:int64) 15 = iword (i div &2 pow 15)` ASSUME_TAC THENL
   [MATCH_MP_TAC X24_WORD_ISHR_IWORD_64 THEN
    UNDISCH_TAC `abs(i:int) <= &2 pow 55` THEN INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IWORD_INT_SUB;IWORD_INT_MUL;IWORD_IVAL] THEN
  ASM_REWRITE_TAC[TF_LOW_INVERSE;TF_HIGH_JOIN;X24_WORD_19_IWORD;
    GSYM IWORD_INT_MUL;GSYM IWORD_INT_ADD;GSYM IWORD_INT_SUB;
    TF_CENTER_WORD;WORD_SHL_IWORD;
    REWRITE_RULE[ARITH] (SPEC `15` (GEN `k:num` (SPEC_ALL X24_WORD_AND_IWORD_MASK)));
    REWRITE_RULE[ARITH] (SPEC `24` (GEN `k:num` (SPEC_ALL X24_WORD_AND_IWORD_MASK)))] THEN
  REWRITE_TAC[INT_RING `x * &19:int = &19 * x`;GSYM tf_a0;GSYM tf_i8] THEN
  MP_TAC(SPECL [`a:int`;`i:int`] TF_A0_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun x -> ASSUME_TAC(MATCH_MP
    (SPEC x (INT_ARITH `!x:int. abs x < &2 pow 54 ==> abs x < &2 pow 56`))
    (ASSUME(subst[x,`y:int`] `abs(y:int) < &2 pow 54`)))) [`c:int`;`e:int`;`g:int`] THEN
  ASM_SIMP_TAC[TF_ASR24; WORD_SUBWORD_IWORD; DIMINDEX_64;ARITH_RULE `0 + 24 <= 64`;
    INT_POW;INT_DIV_1;WORD_SHL_IWORD;GSYM IWORD_INT_ADD;
    X24_WORD_ISHR_IWORD_64;INT_ARITH `abs(x:int) < &2 pow 40 ==> abs x < &2 pow 56`] THEN
  ASM_CASES_TAC `neg:bool` THEN ASM_REWRITE_TAC[tf_negate;tf_chunk;GSYM IWORD_INT_NEG] THEN
  REPEAT CONJ_TAC THEN AP_TERM_TAC THEN CONV_TAC INT_RING);;
