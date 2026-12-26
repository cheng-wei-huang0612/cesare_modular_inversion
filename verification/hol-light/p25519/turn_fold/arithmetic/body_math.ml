(* Word truncation, signed radix limbs, and the next pending FF row. *)
needs "/work/arithmetic/body_lookahead.ml";;
needs "/work/arithmetic/pipeline.ml";;

let FF_BFI_PAIR_LOW48_WORD = prove
 (`!a b:int64.
    word_and
      (word_insert
        (word_join (word_subword b (0,32):int32)
                   (word_subword a (0,32):int32):int64)
        (30,30)
        (word_ushr
          (word_join (word_subword b (0,32):int32)
                     (word_subword a (0,32):int32):int64) 32))
      (word (2 EXP 48 - 1)) =
    word_and
      (word_add (word_and a (word (2 EXP 30 - 1))) (word_shl b 30))
      (word (2 EXP 48 - 1))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `word_add (word_and a (word (2 EXP 30 - 1))) (word_shl b 30):int64 =
    word_or (word_and a (word (2 EXP 30 - 1))) (word_shl b 30)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC WORD_ADD_OR THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN BITBLAST_TAC;
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN BITBLAST_TAC]);;

let FF_BFI_PAIR_LOW48_INTEGER = prove
 (`!a b:int.
    word_and
      (word_insert (word_join (iword b:int32) (iword a:int32):int64)
        (30,30)
        (word_ushr (word_join (iword b:int32) (iword a:int32):int64) 32))
      (word (2 EXP 48 - 1)) =
    word_and (iword(a rem &2 pow 30 + &2 pow 30 * b):int64)
      (word (2 EXP 48 - 1))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM X24_SUBWORD_IWORD_64_32; FF_BFI_PAIR_LOW48_WORD] THEN
  SIMP_TAC[X24_WORD_AND_IWORD_MASK; ARITH; WORD_SHL_IWORD;
           GSYM IWORD_INT_ADD; INT_MUL_SYM] THEN
  REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 48 - 1`)] THEN
  SIMP_TAC[X24_WORD_AND_IWORD_MASK; ARITH]);;
let FF_MASK48_IVAL_CONGRUENCE = prove
 (`!w:int64. !z:int.
    word_and w (word (2 EXP 48 - 1)) =
    word_and (iword z:int64) (word (2 EXP 48 - 1))
    ==> (ival w == z) (mod (&2 pow 48))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `ival:int64->int`) THEN
  REWRITE_TAC[GSYM WORD_OF_BITS_MASK] THEN
  SIMP_TAC[IVAL_WORD_AND_MASK; INT_REM_IVAL_IWORD; DIMINDEX_64; ARITH;
           INT_REM_EQ]);;

let FF_BFI_PAIR_CONGRUENCE = prove
 (`!a b:int.
    &0 <= a /\ a < &2 pow 30
    ==> (ival(word_insert
          (word_join (iword b:int32) (iword a:int32):int64) (30,30)
          (word_ushr (word_join (iword b:int32) (iword a:int32):int64) 32):int64)
         == a + &2 pow 30*b) (mod (&2 pow 48))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FF_MASK48_IVAL_CONGRUENCE THEN
  REWRITE_TAC[FF_BFI_PAIR_LOW48_INTEGER] THEN
  SUBGOAL_THEN `a rem &2 pow 30 = a` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[INT_REM_EQ_SELF; INT_ABS_POW; INT_ABS_NUM];
    REFL_TAC]);;

let FF_RADIX30_LOW48_PAIR = prove
 (`!l:int list.
    LENGTH l = 9
    ==> (x24_radix30 l == EL 0 l + &2 pow 30 * EL 1 l)
        (mod (&2 pow 48))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP
    (fst(EQ_IMP_RULE(ISPEC `l:int list` X24_LENGTH_9)))
    (ASSUME `LENGTH (l:int list) = 9`)) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[x24_radix30] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[int_congruent; int_divides] THEN
  EXISTS_TAC `&2 pow 12 * (EL 2 l + &2 pow 30 * (EL 3 l + &2 pow 30 *
      (EL 4 l + &2 pow 30 * (EL 5 l + &2 pow 30 *
      (EL 6 l + &2 pow 30 * (EL 7 l + &2 pow 30 * EL 8 l)))))):int` THEN
  CONV_TAC INT_RING);;
let FF_BFI_RADIX30_CONGRUENCE = prove
 (`!l:int list.
    LENGTH l = 9 /\ &0 <= EL 0 l /\ EL 0 l < &2 pow 30
    ==> (ival(ff_bfi30 (word_join (iword(EL 1 l):int32)
                                 (iword(EL 0 l):int32):int64))
         == x24_radix30 l) (mod (&2 pow 48))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `EL 0 l + &2 pow 30 * EL 1 l:int` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ff_bfi30] THEN MATCH_MP_TAC FF_BFI_PAIR_CONGRUENCE THEN
    ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[INT_CONG_SYM] THEN MATCH_MP_TAC FF_RADIX30_LOW48_PAIR THEN
    ASM_REWRITE_TAC[]]);;

let FF_LAYOUT_LOW48_CONGRUENCE = prove
 (`!fl gl vl sl st.
    x24_register_layout fl gl vl sl st /\
    &0 <= EL 0 fl /\ EL 0 fl < &2 pow 30 /\
    &0 <= EL 0 gl /\ EL 0 gl < &2 pow 30
    ==> (ival(ff_bfi30 (word_subword (read Q0 st) (0,64)))
           == x24_radix30 fl) (mod (&2 pow 48)) /\
        (ival(ff_bfi30 (word_subword (read Q0 st) (64,64)))
           == x24_radix30 gl) (mod (&2 pow 48))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x24_register_layout] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[x24_pack4] THEN
  CONV_TAC(DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  CONJ_TAC THEN MATCH_MP_TAC FF_BFI_RADIX30_CONGRUENCE THEN
  ASM_REWRITE_TAC[]);;

let FF_NEGATIVE_LOOKAHEAD_CAPTURE = prove
 (`!a b (fx:int64) (gx:int64) f g z.
     (ival fx == f) (mod (&2 pow 48)) /\
     (ival gx == g) (mod (&2 pow 48)) /\
     a*f + b*g = &2 pow 24*z
     ==> word_subword
          (word_add (word_mul (iword(--a)) fx)
                    (word_mul (iword(--b)) gx):int64) (24,24) =
         (iword((--z) rem &2 pow 24):int64)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`;`b:int`;`ival(fx:int64)`;`ival(gx:int64)`;
                `f:int`;`g:int`;`z:int`] X24_FF_NEGATIVE_LOOKAHEAD_WORD) THEN
  ASM_REWRITE_TAC[IWORD_IVAL]);;

let FF_LOOKAHEAD_WORDS_TO_PENDING_ROWS = prove
 (`!d fl gl vl sl st.
    x24_register_layout fl gl vl sl st /\
    &0 <= EL 0 fl /\ EL 0 fl < &2 pow 30 /\
    &0 <= EL 0 gl /\ EL 0 gl < &2 pow 30 /\
    x24_radix30 fl rem &2 = &1 /\
    ff_body_lookahead_words d (--x24_radix30 fl) (--x24_radix30 gl) st
    ==> let M = x24_mat2 12 (d,--x24_radix30 fl,--x24_radix30 gl) in
        read X4 st = ff_pack_f
          (--x24_radix30(x24_row_output (M$1$1) (M$1$2) (&0) fl gl)) /\
        read X5 st = ff_pack_g
          (--x24_radix30(x24_row_output (M$2$1) (M$2$2) (&0) fl gl))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`fl:int list`;`gl:int list`;`vl:int list`;`sl:int list`;`st:armstate`]
    FF_LAYOUT_LOW48_CONGRUENCE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:int`;`fl:int list`;`gl:int list`]
    X24_FF_NEGATIVE_MATRIX_EXACT_ROWS) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[x24_register_layout];
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC] THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  UNDISCH_TAC `ff_body_lookahead_words d (--x24_radix30 fl) (--x24_radix30 gl) st` THEN
  REWRITE_TAC[ff_body_lookahead_words] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[X24_FF_PACK_F_REM;X24_FF_PACK_G_REM] THEN
  CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC FF_NEGATIVE_LOOKAHEAD_CAPTURE THEN
  MAP_EVERY EXISTS_TAC [`x24_radix30 fl`;`x24_radix30 gl`] THEN
  ASM_REWRITE_TAC[]);;
