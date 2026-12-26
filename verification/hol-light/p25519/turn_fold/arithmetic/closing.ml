(* Signed extraction, shifted cancellation and carry bounds at the exit. *)
needs "/work/arithmetic/columns.ml";;

let TF_CENTER_WORD = prove
 (`!x:int. word_sxfrom 23 (word_subword (iword x:int64) (0,24)) =
           (iword (tf_center x):int64)`,
  GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM IWORD_IVAL] THEN AP_TERM_TAC THEN
  SIMP_TAC[IVAL_WORD_SXFROM_UNIQUE;WORD_SUBWORD_IWORD;DIMINDEX_64;
           ARITH_RULE `23 + 1 = 24`;ARITH_RULE `23 < 64`;
           ARITH_RULE `0 + 24 <= 64`;INT_POW;INT_DIV_1;TF_CENTER_BOUND] THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN
  SIMP_TAC[INT_REM_IVAL_IWORD;DIMINDEX_64;ARITH_RULE `24 <= 64`;INT_REM_REM] THEN
  REWRITE_TAC[tf_center;INT_REM_EQ;INT_REM_DIV] THEN CONV_TAC INTEGER_RULE);;

let tf_a0 = new_definition
 `tf_a0 (a:int) i = (a + &19 * (i div &2 pow 15)) -
      &19 * tf_center (a * &7064091 + i div &2 pow 15)`;;

let tf_i8 = new_definition
 `tf_i8 (a:int) i = i rem &2 pow 15 +
      &2 pow 15 * tf_center (a * &7064091 + i div &2 pow 15)`;;

let TF_A0_BOUNDS = prove
 (`!a i:int. abs a < &2 pow 54 /\ abs i <= &2 pow 55 ==>
    abs(tf_a0 a i) < &2 pow 56 /\ abs(tf_i8 a i) < &2 pow 40 /\
    abs(tf_i8 a i div &2 pow 24) < &2 pow 62`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tf_a0;tf_i8] THEN
  MP_TAC(SPEC `a * &7064091 + i div (&2:int) pow 15` TF_CENTER_BOUND) THEN
  MP_TAC(SPECL [`i:int`;`(&2:int) pow 15`] INT_DIVISION) THEN
  MP_TAC(SPECL [`i rem &2 pow 15 +
      &2 pow 15 * tf_center (a * &7064091 + i div &2 pow 15)`;
        `(&2:int) pow 24`] INT_DIVISION) THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let TF_ASR24 = prove
 (`!x:int. abs x < &2 pow 56 ==>
     word_ishr (iword x:int64) 24 = iword(x div &2 pow 24)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X24_WORD_ISHR_IWORD_64 THEN ASM_INT_ARITH_TAC);;

let tf_negate = new_definition
 `tf_negate flag (x:int) = if flag then --x else x`;;

let TF_NEGATED_RADIX = prove
 (`!flag a b c d e.
    tf_radix60 (tf_negate flag a) (tf_negate flag b) (tf_negate flag c)
               (tf_negate flag d) (tf_negate flag e) =
    tf_negate flag (tf_radix60 a b c d e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tf_radix60;tf_negate] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING);;
