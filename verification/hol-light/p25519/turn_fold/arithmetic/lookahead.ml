(* Fast-forward residues and word-level lookahead.  This file is independent
   of an ELF object and of the ARM operational semantics. *)

needs "Library/integer.ml";;
needs "Library/words.ml";;

let ff_pack_f = new_definition
 `ff_pack_f (f:int):int64 =
    word_or (word_and (iword f) (word (2 EXP 24 - 1)))
            (word 0xffffffe000000000)`;;

let ff_pack_g = new_definition
 `ff_pack_g (g:int):int64 =
    word_or (word_and (iword g) (word (2 EXP 24 - 1)))
            (word 0xc000000000000000)`;;

let X24_FF_LINEAR_LOW48 = prove
 (`!a b f g ffull gfull:int.
      (f == ffull) (mod (&2 pow 48)) /\
      (g == gfull) (mod (&2 pow 48))
      ==> (a*f+b*g == a*ffull+b*gfull) (mod (&2 pow 48))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_CONG_ADD THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_CONG_MUL THEN
  ASM_REWRITE_TAC[INT_CONG_REFL]);;

let X24_FF_DIV24_LOW24 = prove
 (`!x z:int.
      (x == &2 pow 24 * z) (mod (&2 pow 48))
      ==> (x div &2 pow 24) rem &2 pow 24 = z rem &2 pow 24`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC INT_CONG_DIV THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  FIRST_X_ASSUM(MP_TAC o CONV_RULE(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN
  SIMP_TAC[]);;

let X24_FF_LOOKAHEAD_INTEGER = prove
 (`!a b f g ffull gfull z:int.
      (f == ffull) (mod (&2 pow 48)) /\
      (g == gfull) (mod (&2 pow 48)) /\
      a*ffull+b*gfull = &2 pow 24*z
      ==> ((a*f+b*g) div &2 pow 24) rem &2 pow 24 =
          z rem &2 pow 24`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X24_FF_DIV24_LOW24 THEN
  ASM_MESON_TAC[X24_FF_LINEAR_LOW48]);;

let X24_FF_NEGATIVE_LOOKAHEAD_INTEGER = prove
 (`!a b f g ffull gfull z:int.
      (f == ffull) (mod (&2 pow 48)) /\
      (g == gfull) (mod (&2 pow 48)) /\
      a*ffull+b*gfull = &2 pow 24*z
      ==> ((--a*f + --b*g) div &2 pow 24) rem &2 pow 24 =
          (--z) rem &2 pow 24`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X24_FF_LOOKAHEAD_INTEGER THEN
  MAP_EVERY EXISTS_TAC [`ffull:int`; `gfull:int`] THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

(* The source operands may have arbitrary high bits and the products may
   wrap modulo 2^64.  Only the 48-bit congruences are required. *)
let X24_FF_LOOKAHEAD_WORD = prove
 (`!a b f g ffull gfull z:int.
      (f == ffull) (mod (&2 pow 48)) /\
      (g == gfull) (mod (&2 pow 48)) /\
      a*ffull+b*gfull = &2 pow 24*z
      ==> word_subword
           (word_add (word_mul (iword a) (iword f))
                     (word_mul (iword b) (iword g)):int64) (24,24) =
          (iword(z rem &2 pow 24):int64)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM IWORD_INT_MUL; GSYM IWORD_INT_ADD] THEN
  SIMP_TAC[WORD_SUBWORD_IWORD; DIMINDEX_64; ARITH] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC X24_FF_LOOKAHEAD_INTEGER THEN
  MAP_EVERY EXISTS_TAC [`ffull:int`; `gfull:int`] THEN
  ASM_REWRITE_TAC[]);;

let X24_FF_NEGATIVE_LOOKAHEAD_WORD = prove
 (`!a b f g ffull gfull z:int.
      (f == ffull) (mod (&2 pow 48)) /\
      (g == gfull) (mod (&2 pow 48)) /\
      a*ffull+b*gfull = &2 pow 24*z
      ==> word_subword
           (word_add (word_mul (iword(--a)) (iword f))
                     (word_mul (iword(--b)) (iword g)):int64) (24,24) =
          (iword((--z) rem &2 pow 24):int64)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X24_FF_LOOKAHEAD_WORD THEN
  MAP_EVERY EXISTS_TAC [`ffull:int`; `gfull:int`] THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let X24_FF_MASK24_IWORD = prove
 (`!f:int. word_and (iword f:int64) (word (2 EXP 24 - 1)) =
            iword(f rem &2 pow 24)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!w:int64. word_and w (word (2 EXP 24 - 1)) = word_subword w (0,24)`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_AND_MASK_WORD;
                VAL_WORD_SUBWORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1];
    SIMP_TAC[WORD_SUBWORD_IWORD; DIMINDEX_64; ARITH] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
    REWRITE_TAC[INT_DIV_1]]);;

let X24_FF_PACK_F_REM = prove
 (`!f:int. ff_pack_f f =
     word_or (iword(f rem &2 pow 24)) (word 0xffffffe000000000)`,
  REWRITE_TAC[ff_pack_f; X24_FF_MASK24_IWORD]);;

let X24_FF_PACK_G_REM = prove
 (`!g:int. ff_pack_g g =
     word_or (iword(g rem &2 pow 24)) (word 0xc000000000000000)`,
  REWRITE_TAC[ff_pack_g; X24_FF_MASK24_IWORD]);;

let X24_FF_LOW48_BFI = prove
 (`!w:int64.
    word_and (word_insert w (30,30) (word_ushr w 32):int64)
             (word (2 EXP 48 - 1)) =
    word_and
      (word_or (word_and w (word (2 EXP 30 - 1)))
               (word_shl (word_ushr w 32) 30))
      (word (2 EXP 48 - 1))`,
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  CONV_TAC WORD_BLAST);;

let X24_FF_PACK_F_WORD = prove
 (`!w:int64.
    word_or (word_and w (word (2 EXP 24 - 1)))
            (word 0xffffffe000000000) =
    word_sub (word_and w (word (2 EXP 24 - 1))) (word (2 EXP 37))`,
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  CONV_TAC WORD_BLAST);;

let X24_FF_PACK_G_WORD = prove
 (`!w:int64.
    word_or (word_and w (word (2 EXP 24 - 1)))
            (word 0xc000000000000000) =
    word_sub (word_and w (word (2 EXP 24 - 1))) (word (2 EXP 62))`,
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  CONV_TAC WORD_BLAST);;

let X24_FF_PACK_F_INTEGER = prove
 (`!f:int. ff_pack_f f = iword(f rem &2 pow 24 - &2 pow 37)`,
  REWRITE_TAC[ff_pack_f; X24_FF_PACK_F_WORD; X24_FF_MASK24_IWORD;
              WORD_IWORD; GSYM INT_OF_NUM_POW;
              GSYM IWORD_INT_SUB]);;

let X24_FF_PACK_G_INTEGER = prove
 (`!g:int. ff_pack_g g = iword(g rem &2 pow 24 - &2 pow 62)`,
  REWRITE_TAC[ff_pack_g; X24_FF_PACK_G_WORD; X24_FF_MASK24_IWORD;
              WORD_IWORD; GSYM INT_OF_NUM_POW;
              GSYM IWORD_INT_SUB]);;

let X24_FF_PACK_F_BIT23 = prove
 (`!f:int. bit 23 (ff_pack_f f) <=> bit 23 (iword f:int64)`,
  REWRITE_TAC[ff_pack_f] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  CONV_TAC WORD_BLAST);;

let X24_FF_PACK_G_BIT23 = prove
 (`!g:int. bit 23 (ff_pack_g g) <=> bit 23 (iword g:int64)`,
  REWRITE_TAC[ff_pack_g] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  CONV_TAC WORD_BLAST);;

let X24_FF_MASK48_CONGRUENCE = prove
 (`!w:int64. !n.
    word_and w (word (2 EXP 48 - 1)) = word(n MOD 2 EXP 48)
    ==> ((&(val w):int) == &n) (mod (&2 pow 48))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD_AND_MASK_WORD; VAL_WORD; DIMINDEX_64] THEN
  SIMP_TAC[MOD_MOD_EXP_MIN; ARITH_RULE `MIN 48 64 = 48`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_REM;
              GSYM INT_OF_NUM_POW; INT_REM_EQ]);;

let FF_JOIN64_SIGNED_PARTS = prove
 (`!(hi:int32) (lo:int32).
   (word_sxfrom 31 (word_subword (word_join hi lo:int64) (0,32)):int64) =
      word_sx lo /\
   word_ishr (word_join hi lo:int64) 32 = word_sx hi`,
  CONV_TAC WORD_BLAST);;
