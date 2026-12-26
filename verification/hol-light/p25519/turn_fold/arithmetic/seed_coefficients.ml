(* The low field ends at bit 36, the two coefficients begin at 37 and 50.
   The one-sided bound -4096 < m <= 4096 fixes both signed endpoints. *)
needs "/work/arithmetic/prefix.ml";;

let TF12_LOW_EXTRACT = prove
 (`!l m h:int. --(&2 pow 12) < m /\ m <= &2 pow 12 /\
      &0 <= l /\ l < &2 pow 37 ==>
    word_ishr (word_shl (iword(l - &2 pow 37*m - &2 pow 50*h):int64) 14) 51 =
     iword(--m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_SHL_IWORD; INT_ARITH
   `&2 pow 14 * (l - &2 pow 37 * m - &2 pow 50 * h):int =
    &2 pow 64 * --h + (&2 pow 51 * --m + &2 pow 14 * l)`] THEN
  ONCE_REWRITE_TAC[GSYM IWORD_REM_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; INT_REM_MUL_ADD] THEN
  REWRITE_TAC[GSYM DIMINDEX_64; IWORD_REM_SIZE] THEN
  MATCH_MP_TAC X12_ISHR51_BASE THEN ASM_INT_ARITH_TAC);;

let TF12_HIGH_EXTRACT = prove
 (`!l m h:int. --(&2 pow 12) < m /\ m <= &2 pow 12 /\
      --(&2 pow 12) < h /\ h <= &2 pow 12 /\
      &0 <= l /\ l < &2 pow 37 ==>
    (ival(iword(l - &2 pow 37*m - &2 pow 50*h):int64) + &2 pow 49)
    div &2 pow 50 = --h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ival(iword(l - &2 pow 37*m - &2 pow 50*h):int64) =
                    l - &2 pow 37*m - &2 pow 50*h` SUBST1_TAC THENL
   [MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64;ARITH] THEN
    ASM_INT_ARITH_TAC;
    MATCH_MP_TAC INT_DIV_UNIQ THEN
    EXISTS_TAC `(l:int) - &2 pow 37*m + &2 pow 49` THEN
    REWRITE_TAC[INT_ABS_POW;INT_ABS_NUM] THEN ASM_INT_ARITH_TAC]);;

let TF12_LOHI = prove
 (`!d f g. let t = (d,f rem &2 pow 36,g rem &2 pow 36) in
    let m = divstep_mat 12 t in
    word_ishr (word_shl (tf12_fword d f g) 14) 51 = iword(--(m$1$1)) /\
    word_ishr (word_shl (tf12_gword d f g) 14) 51 = iword(--(m$2$1)) /\
    (ival(tf12_fword d f g) + &2 pow 49) div &2 pow 50 = --(m$1$2) /\
    (ival(tf12_gword d f g) + &2 pow 49) div &2 pow 50 = --(m$2$2)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`d:int`;`f:int`;`g:int`] TF12_UNPACK_BOUNDS) THEN
  REWRITE_TAC[TF12_PACKED_WORDS;LET_DEF;LET_END_DEF;
              REWRITE_RULE[LET_DEF;LET_END_DEF] TF12_PACKED_WORDS] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[TF12_LOW_EXTRACT;TF12_HIGH_EXTRACT]);;
