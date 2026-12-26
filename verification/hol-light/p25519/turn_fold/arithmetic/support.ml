(* ========================================================================= *)
(* FF support copied from the audited 96416fd2d768 proof.                     *)
(* No old executable, machine theorem, or auxiliary object is loaded.         *)
(* Adapted for the standalone turn_fold verification.                     *)
(* Register-layout definitions describe the shared boundary representation;  *)
(* all FF program-counter and execution facts are proved in FF-specific files. *)
(* ========================================================================= *)

needs "/work/model/base.ml";;
needs "Divstep/idivstep.ml";;

(* Source: x24_invert25519.ml:807-1149; radix_bezout_and_prefix. *)
let p_25519 = new_definition
 `p_25519 =
  57896044618658097711785492504343953926634992332820282019728792003956564819949`;;

let P_25519 = prove
 (`p_25519 = 2 EXP 255 - 19`,
  REWRITE_TAC[p_25519] THEN ARITH_TAC);;

let X24_COPRIME_POW2_P25519 = prove
 (`!k. coprime ((&2:int) pow k,&p_25519)`,
  GEN_TAC THEN
  REWRITE_TAC[INT_COPRIME_LPOW; GSYM num_coprime; COPRIME_2; p_25519] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* Little-endian radix-2^30 interpretation.  The low eight entries used by
   the program are unsigned 30-bit digits; entry eight is signed. *)

let x24_radix30 = new_recursive_definition list_RECURSION
 `x24_radix30 ([]:int list) = &0 /\
  (!h t. x24_radix30 (CONS h t) =
         h + &2 pow 30 * x24_radix30 t)`;;

let x24_radix30_normalized = new_definition
 `x24_radix30_normalized (d:int list) <=>
    LENGTH d = 9 /\
    (!i. i < 8 ==> &0 <= EL i d /\ EL i d < &2 pow 30) /\
    --(&2 pow 31) <= EL 8 d /\ EL 8 d < &2 pow 31`;;

let X24_RADIX30_P25519 = prove
 (`x24_radix30
    [&1073741805; &1073741823; &1073741823; &1073741823;
     &1073741823; &1073741823; &1073741823; &1073741823; &32767] =
   &p_25519`,
  REWRITE_TAC[x24_radix30; p_25519] THEN CONV_TAC INT_REDUCE_CONV);;

let X24_RADIX30_ZERO = prove
 (`x24_radix30 [&0;&0;&0;&0;&0;&0;&0;&0;&0] = &0`,
  REWRITE_TAC[x24_radix30] THEN CONV_TAC INT_REDUCE_CONV);;

let X24_RADIX30_ONE = prove
 (`x24_radix30 [&1;&0;&0;&0;&0;&0;&0;&0;&0] = &1`,
  REWRITE_TAC[x24_radix30] THEN CONV_TAC INT_REDUCE_CONV);;

(* One updater consumes the row-major matrix [u,r,v,s].  F/G division is
   exact.  V/S division is Montgomery division modulo p_25519, so only the
   congruence is exposed here. *)

let x24_update_rel = new_definition
 `x24_update_rel (b:num) (u:int) (r:int) (v:int) (s:int)
                 (f:int) (g:int) (vv:int) (ss:int)
                 (f':int) (g':int) (vv':int) (ss':int) <=>
    (&2 pow b * f' = u * f + v * g) /\
    (&2 pow b * g' = r * f + s * g) /\
    ((&2 pow b * vv' == u * vv + v * ss) (mod &p_25519)) /\
    ((&2 pow b * ss' == r * vv + s * ss) (mod &p_25519))`;;

let x24_bezout = new_definition
 `x24_bezout (n:num) (f:int) (g:int) (vv:int) (ss:int) <=>
    (f == &n * vv) (mod &p_25519) /\
    (g == &n * ss) (mod &p_25519)`;;

let X24_BEZOUT_INITIAL = prove
 (`!n. x24_bezout n (&p_25519) (&(n MOD p_25519)) (&0) (&1)`,
  GEN_TAC THEN
  REWRITE_TAC[x24_bezout; INT_MUL_RZERO; INT_MUL_RID] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[INT_CONG_0_DIVIDES; INT_DIVIDES_REFL];
    REWRITE_TAC[GSYM INT_OF_NUM_REM; INT_CONG_LREM; INT_CONG_REFL]]);;

let X24_UPDATE_PRESERVES_BEZOUT = prove
 (`!n b u r v s f g vv ss f' g' vv' ss'.
      x24_bezout n f g vv ss /\
      x24_update_rel b u r v s f g vv ss f' g' vv' ss'
      ==> x24_bezout n f' g' vv' ss'`,
  REWRITE_TAC[x24_bezout; x24_update_rel] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL
     [`(&2:int) pow b`; `&p_25519:int`; `f':int`; `&n * vv':int`]
     INT_CONG_MUL_LCANCEL);
    MP_TAC(SPECL
     [`(&2:int) pow b`; `&p_25519:int`; `g':int`; `&n * ss':int`]
     INT_CONG_MUL_LCANCEL)] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_ACCEPT_TAC(SPEC `b:num` X24_COPRIME_POW2_P25519);
      MATCH_MP_TAC(INTEGER_RULE
       `((f:int == nn * vv) (mod p) /\
         (g == nn * ss) (mod p) /\
         e * f' = u * f + v * g /\
         (e * vv' == u * vv + v * ss) (mod p))
        ==> (e * f' == e * nn * vv') (mod p)`) THEN
      ASM_REWRITE_TAC[]];
    SIMP_TAC[];
    CONJ_TAC THENL
     [MATCH_ACCEPT_TAC(SPEC `b:num` X24_COPRIME_POW2_P25519);
      MATCH_MP_TAC(INTEGER_RULE
       `((f:int == nn * vv) (mod p) /\
         (g == nn * ss) (mod p) /\
         e * g' = r * f + s * g /\
         (e * ss' == r * vv + s * ss) (mod p))
        ==> (e * g' == e * nn * ss') (mod p)`) THEN
      ASM_REWRITE_TAC[]];
    SIMP_TAC[]]);;

(* Expanded row form of the standard divstep matrix identity. *)

let X24_DIVSTEP_MATRIX_ROWS = prove
 (`!d f g b.
      f rem &2 = &1
      ==> let M = divstep_mat b (d,f,g) in
          M$1$1 * f + M$1$2 * g =
            &2 pow b * divstep_f b (d,f,g) /\
          M$2$1 * f + M$2$2 * g =
            &2 pow b * divstep_g b (d,f,g)`,
  REPEAT STRIP_TAC THEN LET_TAC THEN
  MP_TAC(SPECL [`d:int`; `f:int`; `g:int`; `b:num`] DIVSTEP_MAT) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [CART_EQ] THEN
  SIMP_TAC[DIMINDEX_2; FORALL_2; imat_vmul; VECTOR_2;
           ISUM_2; LAMBDA_BETA; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The scalar 12-divstep prefix used by the fused initialization block.      *)
(*                                                                           *)
(* Besides the low 20 bits of F and G, each 64-bit word carries one row of   *)
(* the divstep matrix.  The powers below are exactly the two packed matrix    *)
(* fields.  They are deliberately kept in the mathematical model rather than *)
(* reverse-engineered from the final machine words.                           *)
(* ------------------------------------------------------------------------- *)

let x12_fpack = define
 `x12_fpack n (d,f,g) =
    divstep_f n (d,f rem &2 pow 20,g rem &2 pow 20) -
    &2 pow (41 - n) *
    (divstep_mat n (d,f rem &2 pow 20,g rem &2 pow 20))$1$1 -
    &2 pow (62 - n) *
    (divstep_mat n (d,f rem &2 pow 20,g rem &2 pow 20))$1$2`;;

let x12_gpack = define
 `x12_gpack n (d,f,g) =
    divstep_g n (d,f rem &2 pow 20,g rem &2 pow 20) -
    &2 pow (41 - n) *
    (divstep_mat n (d,f rem &2 pow 20,g rem &2 pow 20))$2$1 -
    &2 pow (62 - n) *
    (divstep_mat n (d,f rem &2 pow 20,g rem &2 pow 20))$2$2`;;

let x12_dpack = define
 `x12_dpack n (d,f,g) =
    divstep_d n (d,f rem &2 pow 20,g rem &2 pow 20)`;;

let X12_DPACK_BOUND = prove
 (`!n d f g. abs(x12_dpack n (d,f,g)) <= abs(d) + &2 * &n`,
  REPLICATE_TAC 3
   (GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC) THEN
  REWRITE_TAC[x12_dpack] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[DIVSTEP_D; GSYM INT_OF_NUM_SUC] THEN
  ASM_INT_ARITH_TAC);;

let X12_FPACK_PARITY = prove
 (`!n d f g.
        n <= 12
        ==> x12_fpack n (d,f,g) rem &2 =
            divstep_f n (d,f rem &2 pow 20,g rem &2 pow 20) rem &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x12_fpack; INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `n pow 1 divides p /\ n pow 1 divides q
    ==> (x - p * a - q * b:int == x) (mod n)`) THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_ARITH_TAC);;

let X12_GPACK_PARITY = prove
 (`!n d f g.
        n <= 12
        ==> x12_gpack n (d,f,g) rem &2 =
            divstep_g n (d,f rem &2 pow 20,g rem &2 pow 20) rem &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x12_gpack; INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `n pow 1 divides p /\ n pow 1 divides q
    ==> (x - p * a - q * b:int == x) (mod n)`) THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_ARITH_TAC);;

let X12_DPACK = prove
 (`(!d f g. x12_dpack 0 (d,f,g) = d) /\
   (!n t. n <= 12
          ==> x12_dpack (SUC n) t =
              if x12_dpack n t >= &0 /\ x12_gpack n t rem &2 = &1
              then &2 - x12_dpack n t else &2 + x12_dpack n t)`,
  REWRITE_TAC[FORALL_PAIR_THM; x12_dpack; DIVSTEP_D] THEN
  SIMP_TAC[X12_GPACK_PARITY]);;

let X12_FPACK = prove
 (`(!d f g. x12_fpack 0 (d,f,g) = f rem &2 pow 20 - &2 pow 41) /\
   (!n t. n <= 12
          ==> x12_fpack (SUC n) t =
              if x12_dpack n t >= &0 /\ x12_gpack n t rem &2 = &1
              then x12_gpack n t else x12_fpack n t)`,
  REWRITE_TAC[FORALL_PAIR_THM; x12_fpack; DIVSTEP_F; divstep_mat] THEN
  SIMP_TAC[imat_I; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  CONJ_TAC THENL [CONV_TAC INT_ARITH; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `d:int`; `f:int`; `g:int`] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[X12_GPACK_PARITY] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[x12_dpack; x12_gpack] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 12 ==> 41 - n = (41 - SUC n) + 1`] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 12 ==> 62 - n = (62 - SUC n) + 1`] THEN
  REWRITE_TAC[INT_POW_ADD; INT_POW_1; GSYM INT_MUL_ASSOC] THEN
  SIMP_TAC[imat_mul; VECTOR_2; ISUM_2; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  INT_ARITH_TAC);;

let X12_GPACK = prove
 (`(!d f g. x12_gpack 0 (d,f,g) = g rem &2 pow 20 - &2 pow 62) /\
   (!n t. n <= 12
          ==> x12_gpack (SUC n) t =
              if x12_dpack n t >= &0 /\ x12_gpack n t rem &2 = &1
              then (x12_gpack n t - x12_fpack n t) div &2
              else (x12_gpack n t +
                    x12_gpack n t rem &2 * x12_fpack n t) div &2)`,
  REWRITE_TAC[FORALL_PAIR_THM; x12_gpack; DIVSTEP_G; divstep_mat] THEN
  REWRITE_TAC[GSYM x12_gpack] THEN
  SIMP_TAC[imat_I; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  CONJ_TAC THENL [CONV_TAC INT_ARITH; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `d:int`; `f:int`; `g:int`] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[X12_GPACK_PARITY] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[x12_dpack; x12_fpack; x12_gpack] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 12 ==> 41 - n = 1 + (41 - SUC n)`] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 12 ==> 62 - n = 1 + (62 - SUC n)`] THEN
  REWRITE_TAC[INT_POW_ADD; INT_POW_1; GSYM INT_MUL_ASSOC] THEN
  REWRITE_TAC[INT_ARITH
   `(x - &2 * y - &2 * z) - (x' - &2 * y' - &2 * z'):int =
    (x - x') + &2 * ((y' + z') - (y + z))`] THEN
  REWRITE_TAC[INT_ARITH
   `(x - &2 * y - &2 * z) + b * (x' - &2 * y' - &2 * z'):int =
    (x + b * x') + &2 * --(b * (y' + z') + (y + z))`] THEN
  SIMP_TAC[INT_DIV_MUL_ADD; INT_OF_NUM_EQ; ARITH_EQ] THEN
  SIMP_TAC[imat_mul; VECTOR_2; ISUM_2; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  INT_ARITH_TAC);;

let X12_FPACK_BOUNDS,X12_GPACK_BOUNDS = (CONJ_PAIR o prove)
 (`(!n d f g.
        n <= 12
        ==> --(&2 pow 62) <= x12_fpack n (d,f,g) /\
            x12_fpack n (d,f,g) < &2 pow 62) /\
   (!n d f g.
        n <= 12
        ==> --(&2 pow 62) <= x12_gpack n (d,f,g) /\
            x12_gpack n (d,f,g) < &2 pow 62)`,
  REWRITE_TAC[AND_FORALL_THM; TAUT
   `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`] THEN
  REPLICATE_TAC 3
   (GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[X12_FPACK; X12_GPACK; ARITH] THEN
    MP_TAC(SPECL [`f:int`; `(&2:int) pow 20`] INT_DIVISION) THEN
    MP_TAC(SPECL [`g:int`; `(&2:int) pow 20`] INT_DIVISION) THEN
    INT_ARITH_TAC;
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `n <= 12` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[X12_FPACK; X12_GPACK]] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_LE_DIV_EQ; INT_DIV_LT_EQ; INT_ARITH `(&0:int) < &2`] THEN
  DISJ_CASES_THEN SUBST1_TAC
   (SPEC `x12_gpack n (d,f,g)` INT_REM_2_CASES) THEN
  ASM_INT_ARITH_TAC);;

let X12_IVAL_IWORD_DPACK = prove
 (`!n d f g.
        abs(d) < &2 pow 63 - &2 * &n
        ==> ival(iword(x12_dpack n (d,f,g)):int64) =
            x12_dpack n (d,f,g)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] X12_DPACK_BOUND) THEN
  ASM_INT_ARITH_TAC);;

let X12_WORD_ADD2 = prove
 (`(!d:int. word_add (iword d) (word 2):int64 = iword(&2 + d)) /\
   (!d:int. word_add (word_neg(iword d)) (word 2):int64 =
            iword(&2 - d))`,
  CONJ_TAC THEN GEN_TAC THEN
  REWRITE_TAC[WORD_IWORD; GSYM IWORD_INT_NEG; GSYM IWORD_INT_ADD] THEN
  AP_TERM_TAC THEN INT_ARITH_TAC);;

(* A word-level divstep.  The two easy word additions are proved by the
   algebraic IWORD lemmas above; keeping them out of WORD_RULE avoids a very
   large bit-blast in a completely fresh HOL session. *)

let X12_WORD_STEP = prove
 (`!n d f g.
      n <= 11
      ==> word_add
           (if ~(x12_dpack n (d,f,g) >= &0 /\
                 x12_gpack n (d,f,g) rem &2 = &1)
            then iword(x12_dpack n (d,f,g))
            else word_neg(iword(x12_dpack n (d,f,g))))
           (word 2):int64 =
          iword(x12_dpack (SUC n) (d,f,g)) /\
          (if x12_dpack n (d,f,g) >= &0 /\
              x12_gpack n (d,f,g) rem &2 = &1
           then iword(x12_gpack n (d,f,g))
           else iword(x12_fpack n (d,f,g))):int64 =
          iword(x12_fpack (SUC n) (d,f,g)) /\
          (word_ishr
           (word_add (iword(x12_gpack n (d,f,g)))
            (if ~(x12_dpack n (d,f,g) >= &0 /\
                  x12_gpack n (d,f,g) rem &2 = &1)
             then if x12_gpack n (d,f,g) rem &2 = &1
                  then iword(x12_fpack n (d,f,g))
                  else word 0
             else word_neg
                  (if x12_gpack n (d,f,g) rem &2 = &1
                   then iword(x12_fpack n (d,f,g))
                   else word 0))) 1:int64) =
          iword(x12_gpack (SUC n) (d,f,g))`,
  let gproof =
    DISJ_CASES_THEN SUBST1_TAC
     (SPEC `x12_gpack n (d,f,g)` INT_REM_2_CASES) THEN
    CONV_TAC INT_REDUCE_CONV THEN
    ASM_REWRITE_TAC[INT_MUL_LZERO; INT_MUL_LID; INT_ADD_RID] THEN
    REWRITE_TAC[word_ishr] THEN AP_TERM_TAC THEN
    REWRITE_TAC[WORD_ADD_0; INT_POW_1] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[WORD_RULE
     `word_add x (word_neg y) = word_sub x y`] THEN
    REWRITE_TAC[GSYM IWORD_INT_ADD; GSYM IWORD_INT_SUB] THEN
    MATCH_MP_TAC IVAL_IWORD THEN
    REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`] THEN
    MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`]
      X12_FPACK_BOUNDS) THEN
    MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`]
      X12_GPACK_BOUNDS) THEN
    ASM_SIMP_TAC[ARITH_RULE `n <= 11 ==> n <= 12`] THEN
    INT_ARITH_TAC in
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 11 ==> n <= 12`;
               CONJUNCT2 X12_DPACK; CONJUNCT2 X12_FPACK;
               CONJUNCT2 X12_GPACK] THEN
  (COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THENL
   [REWRITE_TAC[X12_WORD_ADD2];
    REWRITE_TAC[X12_WORD_ADD2];
    gproof;
    gproof]);;

(* Source: x24_invert25519.ml:1159-1310; register_layout. *)
let x24_lane32 = new_definition
 `x24_lane32 (q:(armstate,int128)component) i (s:armstate) =
    (word_subword (read q s) (32 * i,32):int32)`;;

let X24_SUBWORD_INSERT_LO32,X24_SUBWORD_INSERT_HI32 = (CONJ_PAIR o prove)
 (`(!q:int128 l:int64.
      (word_subword (word_insert q (0,64) l:int128) (0,32):int32) =
      word_subword l (0,32)) /\
   (!q:int128 l:int64.
      (word_subword (word_insert q (0,64) l:int128) (32,32):int32) =
      word_subword l (32,32))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST);;

let x24_flimbs = new_definition
 `x24_flimbs (s:armstate) =
    [&(val(x24_lane32 Q0 0 s)); &(val(x24_lane32 Q0 1 s));
     &(val(x24_lane32 Q1 0 s)); &(val(x24_lane32 Q1 1 s));
     &(val(x24_lane32 Q2 0 s)); &(val(x24_lane32 Q2 1 s));
     &(val(x24_lane32 Q3 0 s)); &(val(x24_lane32 Q3 1 s));
     ival(x24_lane32 Q4 0 s)]`;;

let x24_glimbs = new_definition
 `x24_glimbs (s:armstate) =
    [&(val(x24_lane32 Q0 2 s)); &(val(x24_lane32 Q0 3 s));
     &(val(x24_lane32 Q1 2 s)); &(val(x24_lane32 Q1 3 s));
     &(val(x24_lane32 Q2 2 s)); &(val(x24_lane32 Q2 3 s));
     &(val(x24_lane32 Q3 2 s)); &(val(x24_lane32 Q3 3 s));
     ival(x24_lane32 Q4 2 s)]`;;

let x24_vlimbs = new_definition
 `x24_vlimbs (s:armstate) =
    [&(val(x24_lane32 Q5 0 s)); &(val(x24_lane32 Q5 1 s));
     &(val(x24_lane32 Q6 0 s)); &(val(x24_lane32 Q6 1 s));
     &(val(x24_lane32 Q7 0 s)); &(val(x24_lane32 Q7 1 s));
     &(val(x24_lane32 Q16 0 s)); &(val(x24_lane32 Q16 1 s));
     ival(x24_lane32 Q17 0 s)]`;;

let x24_slimbs = new_definition
 `x24_slimbs (s:armstate) =
    [&(val(x24_lane32 Q5 2 s)); &(val(x24_lane32 Q5 3 s));
     &(val(x24_lane32 Q6 2 s)); &(val(x24_lane32 Q6 3 s));
     &(val(x24_lane32 Q7 2 s)); &(val(x24_lane32 Q7 3 s));
     &(val(x24_lane32 Q16 2 s)); &(val(x24_lane32 Q16 3 s));
     ival(x24_lane32 Q17 2 s)]`;;

let x24_F = new_definition
 `x24_F (s:armstate) = x24_radix30 (x24_flimbs s)`;;

let x24_G = new_definition
 `x24_G (s:armstate) = x24_radix30 (x24_glimbs s)`;;

let x24_V = new_definition
 `x24_V (s:armstate) = x24_radix30 (x24_vlimbs s)`;;

let x24_S = new_definition
 `x24_S (s:armstate) = x24_radix30 (x24_slimbs s)`;;

let x24_u = new_definition
 `x24_u (s:armstate) = ival(x24_lane32 Q18 0 s)`;;

let x24_r = new_definition
 `x24_r (s:armstate) = ival(x24_lane32 Q18 1 s)`;;

let x24_v = new_definition
 `x24_v (s:armstate) = ival(x24_lane32 Q18 2 s)`;;

let x24_s = new_definition
 `x24_s (s:armstate) = ival(x24_lane32 Q18 3 s)`;;

(* Exact packed-register view.  The low eight radix-2^30 limbs occupy 32-bit
   lanes; the signed top limb is stored sign-extended in a 64-bit lane. *)

let x24_pack4 = new_definition
 `x24_pack4 (a:int) (b:int) (c:int) (d:int) =
    (word_join
      (word_join (iword d:int32) (iword c:int32):int64)
      (word_join (iword b:int32) (iword a:int32):int64):int128)`;;

let x24_packtop = new_definition
 `x24_packtop (a:int) (b:int) =
    (word_join (iword b:int64) (iword a:int64):int128)`;;

let x24_register_layout = new_definition
 `x24_register_layout
    (fl:int list) (gl:int list) (vl:int list) (sl:int list)
    (st:armstate) <=>
    LENGTH fl = 9 /\ LENGTH gl = 9 /\
    LENGTH vl = 9 /\ LENGTH sl = 9 /\
    read Q0 st = x24_pack4 (EL 0 fl) (EL 1 fl) (EL 0 gl) (EL 1 gl) /\
    read Q1 st = x24_pack4 (EL 2 fl) (EL 3 fl) (EL 2 gl) (EL 3 gl) /\
    read Q2 st = x24_pack4 (EL 4 fl) (EL 5 fl) (EL 4 gl) (EL 5 gl) /\
    read Q3 st = x24_pack4 (EL 6 fl) (EL 7 fl) (EL 6 gl) (EL 7 gl) /\
    read Q4 st = x24_packtop (EL 8 fl) (EL 8 gl) /\
    read Q5 st = x24_pack4 (EL 0 vl) (EL 1 vl) (EL 0 sl) (EL 1 sl) /\
    read Q6 st = x24_pack4 (EL 2 vl) (EL 3 vl) (EL 2 sl) (EL 3 sl) /\
    read Q7 st = x24_pack4 (EL 4 vl) (EL 5 vl) (EL 4 sl) (EL 5 sl) /\
    read Q16 st = x24_pack4 (EL 6 vl) (EL 7 vl) (EL 6 sl) (EL 7 sl) /\
    read Q17 st = x24_packtop (EL 8 vl) (EL 8 sl)`;;

let x24_matrix_layout = new_definition
 `x24_matrix_layout (u:int) (r:int) (v:int) (ss:int) (st:armstate) <=>
    read Q18 st = x24_pack4 u r v ss /\
    read Q19 st = x24_pack4 (&64 * u) (&64 * r)
                                (&64 * v) (&64 * ss)`;;

let x24_fgvs_normalized = new_definition
 `x24_fgvs_normalized (s:armstate) <=>
    x24_radix30_normalized (x24_flimbs s) /\
    x24_radix30_normalized (x24_glimbs s) /\
    x24_radix30_normalized (x24_vlimbs s) /\
    x24_radix30_normalized (x24_slimbs s)`;;

let x24_constants = new_definition
 `x24_constants (s:armstate) <=>
    read X7 s = word 16777216 /\
    read Q27 s = word 19807040610119340325750177791 /\
    read Q28 s = word 309484991374600995032006655 /\
    read Q29 s = word 559674949893861557636250497685637659 /\
    read Q30 s = word 664613998047200441398604861529915392 /\
    read Q31 s = word 1505335088121519558877071278099`;;

let X24_FIXED_FVS_LAYOUT = prove
 (`!s (q0:int128) (q1:int128) (q2:int128) (q3:int128).
      read Q0 s =
        word_insert q0 (0,64) (word 4611686015206162413:int64) /\
      read Q1 s =
        word_insert q1 (0,64) (word 4611686015206162431:int64) /\
      read Q2 s =
        word_insert q2 (0,64) (word 4611686015206162431:int64) /\
      read Q3 s =
        word_insert q3 (0,64) (word 4611686015206162431:int64) /\
      read Q4 s = word 32767 /\
      read Q5 s = word (2 EXP 64) /\
      read Q6 s = word 0 /\ read Q7 s = word 0 /\
      read Q16 s = word 0 /\ read Q17 s = word 0
      ==> x24_F s = &p_25519 /\ x24_V s = &0 /\ x24_S s = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC
   [x24_F; x24_V; x24_S; x24_flimbs; x24_vlimbs; x24_slimbs;
    x24_lane32; x24_radix30] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC[X24_SUBWORD_INSERT_LO32; X24_SUBWORD_INSERT_HI32] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC[p_25519] THEN CONV_TAC INT_REDUCE_CONV);;

let x24_state_invariant = new_definition
 `x24_state_invariant n k (s:armstate) <=>
    read X6 s = iword(divstep_d k (&1,&p_25519,&(n MOD p_25519))) /\
    x24_F s = divstep_f k (&1,&p_25519,&(n MOD p_25519)) /\
    x24_G s = divstep_g k (&1,&p_25519,&(n MOD p_25519)) /\
    x24_bezout n (x24_F s) (x24_G s) (x24_V s) (x24_S s) /\
    x24_fgvs_normalized s`;;

(* Source: x24_invert25519.ml:1326-2403; row_arithmetic_and_simd_helpers. *)
let x24_mont_digit = new_definition
 `x24_mont_digit (a:int) (b:int) (l:int list) (r:int list) =
    ((a * EL 0 l + b * EL 0 r) * &7064091 + &2 pow 23)
      rem &2 pow 24 - &2 pow 23`;;

let x24_row_stage = new_definition
 `x24_row_stage (a:int) (b:int) (m:int)
                (l:int list) (r:int list) (c:int) (i:num) =
    c + &64 * a * EL i l + &64 * b * EL i r +
    (if i = 8 then &2 pow 21 * m else &0)`;;

let x24_row_carry = new_recursive_definition num_RECURSION
 `(x24_row_carry (a:int) (b:int) (m:int)
                  (l:int list) (r:int list) 0 =
     (a * EL 0 l + b * EL 0 r - &19 * m) div &2 pow 24) /\
  (x24_row_carry a b m l r (SUC i) =
     x24_row_stage a b m l r (x24_row_carry a b m l r i) (SUC i)
       div &2 pow 30)`;;

let x24_row_digit = new_definition
 `x24_row_digit (a:int) (b:int) (m:int)
                 (l:int list) (r:int list) (i:num) =
    x24_row_stage a b m l r (x24_row_carry a b m l r i) (SUC i)
      rem &2 pow 30`;;

let x24_row_output = new_definition
 `x24_row_output (a:int) (b:int) (m:int)
                  (l:int list) (r:int list) =
    [x24_row_digit a b m l r 0;
     x24_row_digit a b m l r 1;
     x24_row_digit a b m l r 2;
     x24_row_digit a b m l r 3;
     x24_row_digit a b m l r 4;
     x24_row_digit a b m l r 5;
     x24_row_digit a b m l r 6;
     x24_row_digit a b m l r 7;
     x24_row_carry a b m l r 8]`;;

let X24_ROW_OUTPUT_LENGTH = prove
 (`!a b m l r. LENGTH(x24_row_output a b m l r) = 9`,
  REWRITE_TAC[x24_row_output; LENGTH] THEN ARITH_TAC);;

let X24_LENGTH_9 = prove
 (`!l:A list.
      LENGTH l = 9 <=>
      l = [EL 0 l; EL 1 l; EL 2 l; EL 3 l; EL 4 l;
           EL 5 l; EL 6 l; EL 7 l; EL 8 l]`,
  GEN_TAC THEN EQ_TAC THENL
   [CONV_TAC(LAND_CONV(TOP_DEPTH_CONV num_CONV)) THEN
    REWRITE_TAC[LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[CONS_11] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LENGTH] THEN ARITH_TAC]);;

let X24_ROW_DIGIT_BOUNDS = prove
 (`!a b m l r i.
      &0 <= x24_row_digit a b m l r i /\
      x24_row_digit a b m l r i < &2 pow 30`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x24_row_digit] THEN
  MP_TAC(SPECL
   [`x24_row_stage a b m l r (x24_row_carry a b m l r i) (SUC i)`;
    `(&2:int) pow 30`] INT_DIVISION) THEN
  CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[]);;

(* Small word/integer bridges used by the machine-level SIMD proof.  They
   isolate the only places where the implementation relies on signed 32- and
   64-bit ranges. *)

let X24_WORD_SX_IWORD_32 = prove
 (`!x:int.
      --(&2 pow 31) <= x /\ x < &2 pow 31
      ==> (word_sx(iword x:int32):int64) = iword x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_sx] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let X24_WORD_ISHR_IWORD_64 = prove
 (`!x:int n.
      --(&2 pow 63) <= x /\ x < &2 pow 63
      ==> (word_ishr(iword x:int64) n:int64) =
          iword(x div &2 pow n)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM IWORD_IVAL] THEN
  REWRITE_TAC[IVAL_WORD_ISHR] THEN
  IMP_REWRITE_TAC[IVAL_IWORD] THEN REWRITE_TAC[DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let X24_WORD_AND_IWORD_MASK = prove
 (`!x:int k.
      k < 63
      ==> (word_and (iword x:int64) (word(2 EXP k - 1)):int64) =
          iword(x rem &2 pow k)`,
  REPEAT STRIP_TAC THEN
  let kh = ASSUME `k < 63` in
  let klt = MATCH_MP (ARITH_RULE `k < 63 ==> k < 64`) kh in
  let kle = MATCH_MP (ARITH_RULE `k < 63 ==> k <= 64`) kh in
  let maskth = MATCH_MP
    (REWRITE_RULE[DIMINDEX_64]
      (ISPECL [`iword x:int64`; `k:num`] IVAL_WORD_AND_MASK)) klt in
  let remth = MATCH_MP
    (REWRITE_RULE[DIMINDEX_64]
      (INST_TYPE [`:64`,`:N`]
        (ISPECL [`x:int`; `k:num`] INT_REM_IVAL_IWORD))) kle in
  SUBGOAL_THEN `&0 < (&2:int) pow k` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_POW_LT THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&2:int) pow k <= &2 pow 63` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_POW_MONO THEN CONJ_TAC THENL
     [INT_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:int`; `(&2:int) pow k`] INT_DIVISION) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; STRIP_TAC] THEN
  REWRITE_TAC[GSYM IVAL_EQ] THEN
  REWRITE_TAC[GSYM WORD_OF_BITS_MASK; maskth; remth] THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[INT_ABS_REFL] THEN ASM_INT_ARITH_TAC);;

let X24_CENTERED_REM = prove
 (`!x:int.
      (x + &2 pow 23) rem &2 pow 24 - &2 pow 23 =
      (if &2 pow 23 <= x rem &2 pow 24
       then x rem &2 pow 24 - &2 pow 24
       else x rem &2 pow 24)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`x:int`; `(&2:int) pow 24`] INT_DIVISION) THEN
  ANTS_TAC THENL [CONV_TAC INT_REDUCE_CONV; STRIP_TAC] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN
     `(x + &2 pow 23) rem &2 pow 24 =
      x rem &2 pow 24 - &2 pow 23`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INT_REM_UNIQ THEN
      EXISTS_TAC `x div &2 pow 24 + &1` THEN
      REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN
      CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
      INT_ARITH_TAC];
    SUBGOAL_THEN
     `(x + &2 pow 23) rem &2 pow 24 =
      x rem &2 pow 24 + &2 pow 23`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INT_REM_UNIQ THEN
      EXISTS_TAC `x div &2 pow 24` THEN
      REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN
      CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
      INT_ARITH_TAC]]);;

let X24_CENTER_WORD = prove
 (`!w:int32.
      word_sub
       (word_xor (word_and w (word 16777215)) (word 8388608))
       (word 8388608) =
      (if bit 23 w
       then word_sub (word_and w (word 16777215)) (word 16777216)
       else word_and w (word 16777215))`,
  GEN_TAC THEN BITBLAST_TAC);;

let X24_WORD_AND_IWORD_MASK24_32 = prove
 (`!x:int.
      (word_and (iword x:int32) (word 16777215):int32) =
      iword(x rem &2 pow 24)`,
  GEN_TAC THEN
  let maskth =
    CONV_RULE NUM_REDUCE_CONV
     (REWRITE_RULE[WORD_OF_BITS_MASK]
      (MATCH_MP
       (REWRITE_RULE[DIMINDEX_32]
        (ISPECL [`iword x:int32`; `24`] IVAL_WORD_AND_MASK))
       (ARITH_RULE `24 < 32`))) in
  let remth =
    MATCH_MP
     (REWRITE_RULE[DIMINDEX_32]
      (INST_TYPE [`:32`,`:N`]
       (ISPECL [`x:int`; `24`] INT_REM_IVAL_IWORD)))
     (ARITH_RULE `24 <= 32`) in
  MP_TAC(SPECL [`x:int`; `(&2:int) pow 24`] INT_DIVISION) THEN
  ANTS_TAC THENL [CONV_TAC INT_REDUCE_CONV; STRIP_TAC] THEN
  REWRITE_TAC[GSYM IVAL_EQ; maskth; remth] THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let X24_BIT23_MASK24 = prove
 (`!w:int32.
      (bit 23 (word_and w (word 16777215)) <=> bit 23 w)`,
  GEN_TAC THEN BITBLAST_TAC);;

let X24_BIT23_IWORD_24 = prove
 (`!y:int.
      &0 <= y /\ y < &2 pow 24
      ==> (bit 23 (iword y:int32) <=> &2 pow 23 <= y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BIT_VAL_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `&(val(iword y:int32)) = y` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_VAL_IWORD THEN REWRITE_TAC[DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(iword y:int32) < 2 EXP 24` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_POW] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  ASM_SIMP_TAC[MOD_LT] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_REWRITE_TAC[]);;

let X24_SUBWORD_IWORD_64_32 = prove
 (`!x:int.
      (word_subword (iword x:int64) (0,32):int32) = iword x`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS; BIT_WORD_SUBWORD; BIT_IWORD;
              DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
  ASM_CASES_TAC `i < 32` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `i < 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]);;

let X24_BIT23_IWORD_REM24 = prove
 (`!x:int.
      (bit 23 (iword x:int32) <=> &2 pow 23 <= x rem &2 pow 24)`,
  GEN_TAC THEN
  ONCE_REWRITE_TAC[GSYM(SPEC `iword x:int32` X24_BIT23_MASK24)] THEN
  REWRITE_TAC[X24_WORD_AND_IWORD_MASK24_32] THEN
  MATCH_MP_TAC X24_BIT23_IWORD_24 THEN
  MP_TAC(SPECL [`x:int`; `(&2:int) pow 24`] INT_DIVISION) THEN
  ANTS_TAC THENL [CONV_TAC INT_REDUCE_CONV; STRIP_TAC] THEN
  REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN
  CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let X24_MONT_WORD = prove
 (`!t:int.
      word_sub
       (word_xor
        (word_and
         (word_mul
          (word_subword (iword t:int64) (0,32):int32)
          (word 7064091))
         (word 16777215))
        (word 8388608))
       (word 8388608) =
      (iword
       (((t * &7064091 + &2 pow 23) rem &2 pow 24) - &2 pow 23):
       int32)`,
  GEN_TAC THEN REWRITE_TAC[X24_CENTER_WORD] THEN
  REWRITE_TAC[X24_SUBWORD_IWORD_64_32; WORD_IWORD;
              GSYM IWORD_INT_MUL] THEN
  REWRITE_TAC[GSYM WORD_IWORD; X24_WORD_AND_IWORD_MASK24_32] THEN
  REWRITE_TAC[X24_BIT23_IWORD_REM24; WORD_IWORD;
              GSYM IWORD_INT_SUB; X24_CENTERED_REM] THEN
  let th = INT_REDUCE_CONV `(&2:int) pow 24` in REWRITE_TAC[th] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* The bottom Montgomery correction always cancels the low 24 bits. *)

let X24_MONT_DIGIT_CANCELS = prove
 (`!a b l r.
      (a * EL 0 l + b * EL 0 r -
       &19 * x24_mont_digit a b l r) rem &2 pow 24 = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x24_mont_digit] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[INT_REM_EQ_0; INT_REM_DIV; int_divides] THEN
  EXISTS_TAC
   `--(&8:int) * (a * EL 0 l + b * EL 0 r) +
    &19 * (((a * EL 0 l + b * EL 0 r) * &7064091 + &8388608)
           div &16777216)` THEN
  CONV_TAC INTEGER_RULE);;

let X24_ROW_STAGE_DIVISION = prove
 (`!a b m l r i.
      x24_row_stage a b m l r (x24_row_carry a b m l r i) (SUC i) =
      &2 pow 30 * x24_row_carry a b m l r (SUC i) +
      x24_row_digit a b m l r i`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x24_row_carry; x24_row_digit] THEN
  MP_TAC(SPECL
   [`x24_row_stage a b m l r (x24_row_carry a b m l r i) (SUC i)`;
    `(&2:int) pow 30`] INT_DIVISION_SIMP) THEN
  CONV_TAC INTEGER_RULE);;

let X24_ROW_BOTTOM_DIVISION = prove
  (`!a b m l r.
      (a * EL 0 l + b * EL 0 r - &19 * m) rem &2 pow 24 = &0
      ==> a * EL 0 l + b * EL 0 r - &19 * m =
          &2 pow 24 * x24_row_carry a b m l r 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x24_row_carry] THEN
  MP_TAC(ISPECL
   [`a * EL 0 l + b * EL 0 r - &19 * m:int`; `(&2:int) pow 24`]
   INT_DIVISION_SIMP) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE);;

let X24_CARRY_TELESCOPE =
  let premise =
   `c0 + t1:int = B * c1 + d0 /\
    c1 + t2 = B * c2 + d1 /\
    c2 + t3 = B * c3 + d2 /\
    c3 + t4 = B * c4 + d3 /\
    c4 + t5 = B * c5 + d4 /\
    c5 + t6 = B * c6 + d5 /\
    c6 + t7 = B * c7 + d6 /\
    c7 + t8 = B * c8 + d7` in
  let hp = ASSUME premise in
  let h0,p1 = CONJ_PAIR hp in
  let h1,p2 = CONJ_PAIR p1 in
  let h2,p3 = CONJ_PAIR p2 in
  let h3,p4 = CONJ_PAIR p3 in
  let h4,p5 = CONJ_PAIR p4 in
  let h5,p6 = CONJ_PAIR p5 in
  let h6,h7 = CONJ_PAIR p6 in
  let last = GEN_ALL(INT_RING
    `(c:int) + t = B * cp + d ==> d + B * cp = c + t`) in
  let step = GEN_ALL(INT_RING
    `(c:int) + t = B * cp + d /\ x = cp + y
     ==> d + B * x = c + t + B * y`) in
  let e7 = MATCH_MP
    (ISPECL [`d7:int`; `B:int`; `c8:int`; `c7:int`; `t8:int`] last) h7 in
  let e6 = MATCH_MP
    (ISPECL
      [`c7:int`; `d6:int`; `d7 + B * c8:int`; `c6:int`; `t7:int`;
       `B:int`; `t8:int`] step) (CONJ h6 e7) in
  let e5 = MATCH_MP
    (ISPECL
      [`c6:int`; `d5:int`; `d6 + B * (d7 + B * c8):int`;
       `c5:int`; `t6:int`; `B:int`; `t7 + B * t8:int`] step)
    (CONJ h5 e6) in
  let e4 = MATCH_MP
    (ISPECL
      [`c5:int`; `d4:int`; `d5 + B * (d6 + B * (d7 + B * c8)):int`;
       `c4:int`; `t5:int`; `B:int`; `t6 + B * (t7 + B * t8):int`] step)
    (CONJ h4 e5) in
  let e3 = MATCH_MP
    (ISPECL
      [`c4:int`; `d3:int`;
       `d4 + B * (d5 + B * (d6 + B * (d7 + B * c8))):int`;
       `c3:int`; `t4:int`; `B:int`;
       `t5 + B * (t6 + B * (t7 + B * t8)):int`] step)
    (CONJ h3 e4) in
  let e2 = MATCH_MP
    (ISPECL
      [`c3:int`; `d2:int`;
       `d3 + B * (d4 + B * (d5 + B * (d6 + B * (d7 + B * c8)))):int`;
       `c2:int`; `t3:int`; `B:int`;
       `t4 + B * (t5 + B * (t6 + B * (t7 + B * t8))):int`] step)
    (CONJ h2 e3) in
  let e1 = MATCH_MP
    (ISPECL
      [`c2:int`; `d1:int`;
       `d2 + B * (d3 + B * (d4 + B * (d5 + B * (d6 + B *
          (d7 + B * c8))))):int`;
       `c1:int`; `t2:int`; `B:int`;
       `t3 + B * (t4 + B * (t5 + B * (t6 + B * (t7 + B * t8)))):int`]
      step) (CONJ h1 e2) in
  let e0 = MATCH_MP
    (ISPECL
      [`c1:int`; `d0:int`;
       `d1 + B * (d2 + B * (d3 + B * (d4 + B * (d5 + B *
          (d6 + B * (d7 + B * c8)))))):int`;
       `c0:int`; `t1:int`; `B:int`;
       `t2 + B * (t3 + B * (t4 + B * (t5 + B * (t6 + B *
          (t7 + B * t8))))):int`] step) (CONJ h0 e1) in
  GENL
   [`B:int`; `c0:int`; `c1:int`; `c2:int`; `c3:int`; `c4:int`;
    `c5:int`; `c6:int`; `c7:int`; `c8:int`;
    `d0:int`; `d1:int`; `d2:int`; `d3:int`; `d4:int`; `d5:int`;
    `d6:int`; `d7:int`;
    `t1:int`; `t2:int`; `t3:int`; `t4:int`; `t5:int`; `t6:int`;
    `t7:int`; `t8:int`]
   (DISCH premise e0);;

let X24_ROW_TELESCOPE = prove
 (`!a b m l r.
      x24_radix30 (x24_row_output a b m l r) =
      x24_row_carry a b m l r 0 +
      (&64 * a * EL 1 l + &64 * b * EL 1 r) + &2 pow 30 *
       ((&64 * a * EL 2 l + &64 * b * EL 2 r) + &2 pow 30 *
        ((&64 * a * EL 3 l + &64 * b * EL 3 r) + &2 pow 30 *
         ((&64 * a * EL 4 l + &64 * b * EL 4 r) + &2 pow 30 *
          ((&64 * a * EL 5 l + &64 * b * EL 5 r) + &2 pow 30 *
           ((&64 * a * EL 6 l + &64 * b * EL 6 r) + &2 pow 30 *
            ((&64 * a * EL 7 l + &64 * b * EL 7 r) + &2 pow 30 *
             (&64 * a * EL 8 l + &64 * b * EL 8 r +
              &2 pow 21 * m)))))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x24_row_output; x24_radix30] THEN
  MATCH_MP_TAC X24_CARRY_TELESCOPE THEN
  MAP_EVERY EXISTS_TAC
   [`x24_row_carry a b m l r 1`; `x24_row_carry a b m l r 2`;
    `x24_row_carry a b m l r 3`; `x24_row_carry a b m l r 4`;
    `x24_row_carry a b m l r 5`; `x24_row_carry a b m l r 6`;
    `x24_row_carry a b m l r 7`] THEN
  REWRITE_TAC[INT_MUL_RZERO; INT_ADD_RID] THEN
  let step i =
    REWRITE_RULE[x24_row_stage; ARITH; INT_ADD_RID]
     (ISPECL
      [`a:int`; `b:int`; `m:int`; `l:int list`; `r:int list`;
       mk_small_numeral i] X24_ROW_STAGE_DIVISION) in
  REPEAT CONJ_TAC THEN
  FIRST(map MATCH_ACCEPT_TAC (map step (0--7))));;

(* Telescoping the eight radix carries recovers the mathematical row. *)

let X24_ROW_OUTPUT_VALUE = prove
 (`!a b m l r.
      LENGTH l = 9 /\ LENGTH r = 9 /\
      (a * EL 0 l + b * EL 0 r - &19 * m) rem &2 pow 24 = &0
      ==> &2 pow 24 * x24_radix30 (x24_row_output a b m l r) =
          a * x24_radix30 l + b * x24_radix30 r + &p_25519 * m`,
  REPEAT STRIP_TAC THEN
  let lth = MATCH_MP
    (fst(EQ_IMP_RULE(ISPEC `l:int list` X24_LENGTH_9)))
    (ASSUME `LENGTH (l:int list) = 9`) in
  let rth = MATCH_MP
    (fst(EQ_IMP_RULE(ISPEC `r:int list` X24_LENGTH_9)))
    (ASSUME `LENGTH (r:int list) = 9`) in
  SUBST1_TAC lth THEN SUBST1_TAC rth THEN
  MP_TAC(ISPECL
   [`a:int`; `b:int`; `m:int`;
    `[EL 0 l; EL 1 l; EL 2 l; EL 3 l; EL 4 l;
      EL 5 l; EL 6 l; EL 7 l; EL 8 l]:int list`;
    `[EL 0 r; EL 1 r; EL 2 r; EL 3 r; EL 4 r;
      EL 5 r; EL 6 r; EL 7 r; EL 8 r]:int list`]
   X24_ROW_BOTTOM_DIVISION) THEN
  ANTS_TAC THENL
   [CONV_TAC(DEPTH_CONV EL_CONV) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o SYM)] THEN
  REWRITE_TAC[X24_ROW_TELESCOPE; x24_radix30; p_25519] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[INT_MUL_RZERO; INT_ADD_RID] THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV EL_CONV)) THEN
  GEN_REWRITE_TAC LAND_CONV [INT_ADD_LDISTRIB] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING);;

let X24_EXACT_ROW_VALUE = prove
 (`!a b l r.
      LENGTH l = 9 /\ LENGTH r = 9 /\
      (a * EL 0 l + b * EL 0 r) rem &2 pow 24 = &0
      ==> &2 pow 24 * x24_radix30 (x24_row_output a b (&0) l r) =
          a * x24_radix30 l + b * x24_radix30 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `&0:int`; `l:int list`; `r:int list`]
    X24_ROW_OUTPUT_VALUE) THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO; INT_ADD_RID; INT_SUB_RZERO]);;

let X24_MONT_ROW_CONGRUENCE = prove
 (`!a b l r.
      LENGTH l = 9 /\ LENGTH r = 9
      ==> (&2 pow 24 *
           x24_radix30
            (x24_row_output a b (x24_mont_digit a b l r) l r) ==
           a * x24_radix30 l + b * x24_radix30 r)
          (mod &p_25519)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `x24_mont_digit a b l r`;
    `l:int list`; `r:int list`] X24_ROW_OUTPUT_VALUE) THEN
  ASM_REWRITE_TAC[X24_MONT_DIGIT_CANCELS] THEN DISCH_TAC THEN
  REWRITE_TAC[int_congruent] THEN
  EXISTS_TAC `x24_mont_digit a b l r` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* Machine ranges and word-level bridges for the fused updater.              *)
(* ------------------------------------------------------------------------- *)

let x24_i32 = new_definition
 `x24_i32 (x:int) <=> --(&2 pow 31) <= x /\ x < &2 pow 31`;;

let x24_i64 = new_definition
 `x24_i64 (x:int) <=> --(&2 pow 63) <= x /\ x < &2 pow 63`;;

let x24_row_machine_safe = new_definition
 `x24_row_machine_safe (a:int) (b:int) (m:int)
                       (l:int list) (r:int list) <=>
    LENGTH l = 9 /\ LENGTH r = 9 /\
    x24_i32 a /\ x24_i32 b /\
    x24_i32 (&64 * a) /\ x24_i32 (&64 * b) /\
    x24_i32 m /\
    (!i. i < 9 ==> x24_i32 (EL i l) /\ x24_i32 (EL i r)) /\
    x24_i64 (a * EL 0 l + b * EL 0 r) /\
    x24_i64 (a * EL 0 l + b * EL 0 r - &19 * m) /\
    (!i. i < 8
         ==> x24_i64
              (x24_row_stage a b m l r
                (x24_row_carry a b m l r i) (SUC i)))`;;

let x24_update_machine_safe = new_definition
 `x24_update_machine_safe (u:int) (r:int) (v:int) (ss:int)
                          (fl:int list) (gl:int list)
                          (vl:int list) (sl:int list) <=>
    x24_row_machine_safe u v (&0) fl gl /\
    x24_row_machine_safe r ss (&0) fl gl /\
    x24_row_machine_safe u v (x24_mont_digit u v vl sl) vl sl /\
    x24_row_machine_safe r ss (x24_mont_digit r ss vl sl) vl sl`;;

let X24_WORD_OR_JOIN32 = prove
 (`!a:int32 b:int32.
      word_or (word_shl (word_zx b:int64) 32) (word_zx a:int64) =
      (word_join b a:int64)`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST);;

let X24_WORD_SUBWORD_REFL32 = prove
 (`!x:int32. (word_subword x (0,32):int32) = x`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let X24_MONT_WORD32 = prove
 (`!t:int.
      word_sub
       (word_xor
        (word_and
         (word_mul (iword t:int32) (word 7064091:int32))
         (word 16777215:int32))
        (word 8388608:int32))
       (word 8388608:int32) =
      (iword
       (((t * &7064091 + &2 pow 23) rem &2 pow 24) - &2 pow 23):
       int32)`,
  GEN_TAC THEN
  MATCH_ACCEPT_TAC
   (REWRITE_RULE[X24_SUBWORD_IWORD_64_32]
    (SPEC `t:int` X24_MONT_WORD)));;

let X24_WORD_AND_IWORD_MASK30 = prove
 (`!x:int.
      (word_and (iword x:int64) (word 1073741823):int64) =
      iword(x rem &2 pow 30)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`x:int`; `30`] X24_WORD_AND_IWORD_MASK) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X24_MASK32_ZX_SUBWORD = prove
 (`!w:int64.
      word_and w (word 4294967295) =
      (word_zx(word_subword w (0,32):int32):int64)`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let X24_PACK2_IWORD = prove
 (`!a:int b:int.
      word_or
       (word_shl
        (word_and (iword b:int64) (word 4294967295:int64)) 32)
       (word_and (iword a:int64) (word 4294967295:int64)) =
      (word_join (iword b:int32) (iword a:int32):int64)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[X24_MASK32_ZX_SUBWORD; X24_SUBWORD_IWORD_64_32] THEN
  MATCH_ACCEPT_TAC
   (SPECL [`iword a:int32`; `iword b:int32`] X24_WORD_OR_JOIN32));;

let X24_CENTER_LANE0 = prove
 (`!x:int32 y:int32.
      (word_subword
       (word_xor
        (word 664613998047200441398604861529915392:int128)
        (word_join (word_join y x:int64)
                   (word_join y x:int64):int128))
       (0,32):int32) =
      word_xor x (word 8388608:int32)`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST);;

let X24_CENTER_LANE32 = prove
 (`!x:int32 y:int32.
      (word_subword
       (word_xor
        (word 664613998047200441398604861529915392:int128)
        (word_join (word_join y x:int64)
                   (word_join y x:int64):int128))
       (32,32):int32) =
      word_xor y (word 8388608:int32)`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST);;

let X24_CENTER_LANE64 = prove
 (`!x:int32 y:int32.
      (word_subword
       (word_xor
        (word 664613998047200441398604861529915392:int128)
        (word_join (word_join y x:int64)
                   (word_join y x:int64):int128))
       (64,32):int32) =
      word_xor x (word 8388608:int32)`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST);;

let X24_CENTER_LANE96 = prove
 (`!x:int32 y:int32.
      (word_subword
       (word_xor
        (word 664613998047200441398604861529915392:int128)
        (word_join (word_join y x:int64)
                   (word_join y x:int64):int128))
       (96,32):int32) =
      word_xor y (word 8388608:int32)`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST);;

let X24_MONT_WORD32' = prove
 (`!t:int.
      word_sub
       (word_xor
        (word_and (word 16777215:int32)
         (word_mul (iword t:int32) (word 7064091:int32)))
        (word 8388608:int32))
       (word 8388608:int32) =
      (iword
       (((t * &7064091 + &2 pow 23) rem &2 pow 24) - &2 pow 23):
       int32)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[WORD_AND_SYM] THEN
  MATCH_ACCEPT_TAC(SPEC `t:int` X24_MONT_WORD32));;

let X24_MONT_DIGIT_SWAP = prove
 (`!a b:int l r:int list.
      x24_mont_digit b a r l = x24_mont_digit a b l r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x24_mont_digit] THEN
  SUBGOAL_THEN
   `b * EL 0 r + a * EL 0 l = a * EL 0 l + b * EL 0 r:int`
  SUBST1_TAC THENL [CONV_TAC INT_RING; REFL_TAC]);;

let X24_ROW_STAGE_ALT = prove
 (`!a b m:int l r:int list c:int i:num.
      (&64 * b) * EL i r + ((&64 * a) * EL i l + c) +
      (if i = 8 then &2 pow 21 * m else &0) =
      x24_row_stage a b m l r c i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x24_row_stage] THEN INT_ARITH_TAC);;

let X24_ROW_STAGE_NONTOP = prove
 (`!a b m:int l r:int list c:int i:num.
      ~(i = 8)
      ==> (&64 * b) * EL i r + (&64 * a) * EL i l + c =
          x24_row_stage a b m l r c i`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[x24_row_stage] THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let X24_ROW_STAGE_TOP = prove
 (`!a b m:int l r:int list c:int.
      &2 pow 21 * m + (&64 * b) * EL 8 r +
      (&64 * a) * EL 8 l + c =
      x24_row_stage a b m l r c 8`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x24_row_stage] THEN
  CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let X24_ROW_BOTTOM_ALT_INT = prove
 (`!a b m:int l r:int list.
      b * EL 0 r + a * EL 0 l - &19 * m =
      a * EL 0 l + b * EL 0 r - &19 * m`,
  REPEAT GEN_TAC THEN INT_ARITH_TAC);;

let X24_ADD_BOTTOM_ALT_INT = prove
 (`!a b:int l r:int list.
      b * EL 0 r + a * EL 0 l = a * EL 0 l + b * EL 0 r`,
  REPEAT GEN_TAC THEN INT_ARITH_TAC);;

let X24_MUL_19 = prove
 (`!m:int. m * &19 = &19 * m`, INT_ARITH_TAC);;

let X24_WORD_19_IWORD = prove
 (`(word 19:int64) = iword(&19)`, CONV_TAC WORD_REDUCE_CONV);;

let X24_WORD_2097152_IWORD = prove
 (`(word 2097152:int64) = iword(&2097152)`,
  CONV_TAC WORD_REDUCE_CONV);;

let X24_ROW_STAGE_TOP_NUM = prove
 (`!a b m:int l r:int list c:int.
      m * &2097152 + (&64 * b) * EL 8 r +
      (&64 * a) * EL 8 l + c =
      x24_row_stage a b m l r c 8`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x24_row_stage] THEN
  CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let X24_WORD_STAGE_NONTOP = prove
 (`!a b m:int l r:int list c:int i:num.
      ~(i = 8) /\
      --(&2 pow 63) <= x24_row_stage a b m l r c i /\
      x24_row_stage a b m l r c i < &2 pow 63
      ==> (word_ishr
            (word_add (iword ((&64 * b) * EL i r):int64)
             (word_add (iword ((&64 * a) * EL i l):int64)
                       (iword c:int64))) 30:int64) =
          iword(x24_row_stage a b m l r c i div &2 pow 30)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM IWORD_INT_ADD] THEN
  SUBGOAL_THEN
   `(&64 * b) * EL i r + ((&64 * a) * EL i l + c) =
    x24_row_stage a b m l r c i`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM X24_ROW_STAGE_NONTOP] THEN INT_ARITH_TAC;
    MATCH_MP_TAC X24_WORD_ISHR_IWORD_64 THEN ASM_REWRITE_TAC[]]);;

let X24_WORD_STAGE_TOP = prove
 (`!a b m:int l r:int list c:int.
      --(&2 pow 63) <= x24_row_stage a b m l r c 8 /\
      x24_row_stage a b m l r c 8 < &2 pow 63
      ==> (word_ishr
            (word_add (iword (m * &2097152):int64)
             (word_add (iword ((&64 * b) * EL 8 r):int64)
              (word_add (iword ((&64 * a) * EL 8 l):int64)
                        (iword c:int64)))) 30:int64) =
          iword(x24_row_stage a b m l r c 8 div &2 pow 30)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM IWORD_INT_ADD] THEN
  SUBGOAL_THEN
   `m * &2097152 +
      ((&64 * b) * EL 8 r + ((&64 * a) * EL 8 l + c)) =
    x24_row_stage a b m l r c 8`
  SUBST1_TAC THENL
   [REWRITE_TAC[X24_ROW_STAGE_TOP_NUM] THEN INT_ARITH_TAC;
    MATCH_MP_TAC X24_WORD_ISHR_IWORD_64 THEN ASM_REWRITE_TAC[]]);;

let X24_ROW_CARRY0 = prove
 (`!a:int l:int list b:int r:int list m:int.
      x24_row_carry a b m l r 0 =
      (a * EL 0 l + b * EL 0 r - &19 * m) div &2 pow 24`,
  REWRITE_TAC[x24_row_carry]);;

let X24_ROW_CARRY_SUC = prove
 (`!a b m:int l r:int list i:num.
      x24_row_carry a b m l r (SUC i) =
      x24_row_stage a b m l r (x24_row_carry a b m l r i) (SUC i)
      div &2 pow 30`,
  REWRITE_TAC[x24_row_carry]);;

let X24_ROW_CARRY0_ZERO = prove
 (`!a b:int l r:int list.
      x24_row_carry a b (&0) l r 0 =
      (a * EL 0 l + b * EL 0 r) div &2 pow 24`,
  REWRITE_TAC[x24_row_carry; INT_MUL_RZERO; INT_SUB_RZERO]);;

let X24_ROW_MACHINE_SAFE_STAGE = prove
 (`!a b m:int l r:int list i:num.
      x24_row_machine_safe a b m l r /\ i < 8
      ==> --(&2 pow 63) <=
          x24_row_stage a b m l r (x24_row_carry a b m l r i) (SUC i) /\
          x24_row_stage a b m l r (x24_row_carry a b m l r i) (SUC i) <
          &2 pow 63`,
  SIMP_TAC[x24_row_machine_safe; x24_i64]);;

let X24_ROW_WORD_CARRY = prove
 (`!a b m:int l r:int list i:num.
      x24_row_machine_safe a b m l r /\ i < 7
      ==> (word_ishr
            (word_add (iword ((&64 * b) * EL (SUC i) r):int64)
             (word_add (iword ((&64 * a) * EL (SUC i) l):int64)
                       (iword(x24_row_carry a b m l r i):int64)))
            30:int64) =
          iword(x24_row_carry a b m l r (SUC i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[X24_ROW_CARRY_SUC] THEN
  MATCH_MP_TAC X24_WORD_STAGE_NONTOP THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC X24_ROW_MACHINE_SAFE_STAGE THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let X24_ROW_WORD_CARRY0_MACHINE = prove
 (`!a b m:int l r:int list.
      x24_row_machine_safe a b m l r
      ==> (word_ishr
            (iword(a * EL 0 l + b * EL 0 r - &19 * m):int64)
            24:int64) =
          iword(x24_row_carry a b m l r 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `x24_row_machine_safe a b m l r`) THEN
  REWRITE_TAC[x24_row_machine_safe; x24_i64] THEN STRIP_TAC THEN
  REWRITE_TAC[X24_ROW_CARRY0] THEN
  MATCH_MP_TAC X24_WORD_ISHR_IWORD_64 THEN ASM_REWRITE_TAC[]);;

let X24_ADD_SUB_ASSOC = prove
 (`!x y z:int. (x + y) - z = x + (y - z)`, INT_ARITH_TAC);;

let X24_ROW_WORD_CARRY0_MACHINE' = prove
 (`!a b m:int l r:int list.
      x24_row_machine_safe a b m l r
      ==> (word_ishr
            (iword((a * EL 0 l + b * EL 0 r) - &19 * m):int64)
            24:int64) =
          iword(x24_row_carry a b m l r 0)`,
  REWRITE_TAC[X24_ADD_SUB_ASSOC; X24_ROW_WORD_CARRY0_MACHINE]);;

let X24_ROW_TOP_SAFE = prove
 (`!a b m:int l r:int list.
      x24_row_machine_safe a b m l r
      ==> --(&2 pow 63) <=
          x24_row_stage a b m l r (x24_row_carry a b m l r 7) 8 /\
          x24_row_stage a b m l r (x24_row_carry a b m l r 7) 8 <
          &2 pow 63`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `m:int`; `l:int list`;
                `r:int list`; `7`] X24_ROW_MACHINE_SAFE_STAGE) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_MESON_TAC[]);;

let X24_ROW_WORD_CARRY_TOP = prove
 (`!a b m:int l r:int list.
      x24_row_machine_safe a b m l r
      ==> (word_ishr
            (word_add (iword(m * &2097152):int64)
             (word_add (iword((&64 * b) * EL 8 r):int64)
              (word_add (iword((&64 * a) * EL 8 l):int64)
                        (iword(x24_row_carry a b m l r 7):int64))))
            30:int64) =
          iword(x24_row_carry a b m l r 8)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `x24_row_carry a b m l r 8 =
    x24_row_stage a b m l r (x24_row_carry a b m l r 7) 8
    div &2 pow 30`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`a:int`; `b:int`; `m:int`; `l:int list`;
                  `r:int list`; `7`] X24_ROW_CARRY_SUC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[];
    MATCH_MP_TAC X24_WORD_STAGE_TOP THEN
    MATCH_MP_TAC X24_ROW_TOP_SAFE THEN ASM_REWRITE_TAC[]]);;

let X24_IWORD_ZERO = prove
 (`(iword(&0):int64) = word 0`, CONV_TAC WORD_REDUCE_CONV);;

let X24_ROW_WORD_CARRY_TOP_ZERO = prove
 (`!a b:int l r:int list.
      x24_row_machine_safe a b (&0) l r
      ==> (word_ishr
            (word_add (iword((&64 * b) * EL 8 r):int64)
             (word_add (iword((&64 * a) * EL 8 l):int64)
                       (iword(x24_row_carry a b (&0) l r 7):int64)))
            30:int64) =
          iword(x24_row_carry a b (&0) l r 8)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `&0:int`;
                `l:int list`; `r:int list`]
        X24_ROW_WORD_CARRY_TOP) THEN
  REWRITE_TAC[INT_MUL_LZERO; X24_IWORD_ZERO; WORD_ADD_0]);;

let X24_WORD_AND_IWORD_MASK30_LEFT = prove
 (`!x:int.
      (word_and (word 1073741823:int64) (iword x:int64):int64) =
      iword(x rem &2 pow 30)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[WORD_AND_SYM] THEN
  MATCH_ACCEPT_TAC(SPEC `x:int` X24_WORD_AND_IWORD_MASK30));;

let X24_WORD_STAGE_DIGIT = prove
 (`!a b m:int l r:int list c:int i:num.
      ~(i = 8)
      ==> (word_and (word 1073741823:int64)
            (word_add (iword((&64 * b) * EL i r):int64)
             (word_add (iword((&64 * a) * EL i l):int64)
                       (iword c:int64))):int64) =
          iword(x24_row_stage a b m l r c i rem &2 pow 30)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM IWORD_INT_ADD] THEN
  SUBGOAL_THEN
   `(&64 * b) * EL i r + ((&64 * a) * EL i l + c) =
    x24_row_stage a b m l r c i`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[x24_row_stage] THEN INT_ARITH_TAC;
    MATCH_ACCEPT_TAC
     (SPEC `x24_row_stage a b m l r c i`
           X24_WORD_AND_IWORD_MASK30_LEFT)]);;

let X24_WORD_ROW_DIGIT = prove
 (`!a b m:int l r:int list c:int i:num.
      i < 7
      ==> (word_and (word 1073741823:int64)
            (word_add (iword((&64 * b) * EL (SUC i) r):int64)
             (word_add (iword((&64 * a) * EL (SUC i) l):int64)
                       (iword c:int64))):int64) =
          iword((c + &64 * a * EL (SUC i) l +
                 &64 * b * EL (SUC i) r + &0) rem &2 pow 30)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM IWORD_INT_ADD; X24_WORD_AND_IWORD_MASK30_LEFT] THEN
  MATCH_ACCEPT_TAC
   (CONV_RULE (DEPTH_CONV BETA_CONV)
    (AP_TERM
     `\x:int. (iword(x rem &2 pow 30):int64)`
     (INT_RING
      `(&64 * (b:int)) * EL (SUC (i:num)) (r:int list) +
        (&64 * (a:int)) * EL (SUC i) (l:int list) + (c:int) =
        c + &64 * a * EL (SUC i) l +
        &64 * b * EL (SUC i) r + &0`))));;

let X24_WORD_ROW_DIGIT_TOP = prove
 (`!a b m:int l r:int list c:int.
      (word_and (word 1073741823:int64)
        (word_add (iword(m * &2097152):int64)
         (word_add (iword((&64 * b) * EL 8 r):int64)
          (word_add (iword((&64 * a) * EL 8 l):int64)
                    (iword c:int64)))):int64) =
      iword((c + &64 * a * EL 8 l + &64 * b * EL 8 r +
             &2 pow 21 * m) rem &2 pow 30)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM IWORD_INT_ADD; X24_WORD_AND_IWORD_MASK30_LEFT] THEN
  MATCH_ACCEPT_TAC
   (CONV_RULE (DEPTH_CONV BETA_CONV)
    (AP_TERM
     `\x:int. (iword(x rem &2 pow 30):int64)`
     (INT_RING
      `((m:int) * &2097152 +
         (&64 * (b:int)) * EL 8 (r:int list) +
         (&64 * (a:int)) * EL 8 (l:int list) + (c:int)) =
        c + &64 * a * EL 8 l + &64 * b * EL 8 r +
        &2 pow 21 * m`))));;

let X24_MASK32_REM30 = prove
 (`!x:int.
      (word_and (iword(x rem &2 pow 30):int64)
                (word 4294967295:int64):int64) =
      iword(x rem &2 pow 30)`,
  GEN_TAC THEN
  MP_TAC(SPEC `x:int` X24_WORD_AND_IWORD_MASK30) THEN
  DISCH_THEN(fun th -> SUBST1_TAC(SYM th)) THEN
  CONV_TAC WORD_BLAST);;

let X24_PACK2_REM30_CORE = prove
 (`!a b:int.
      word_or
       (word_shl (iword(b rem &2 pow 30):int64) 32)
       (iword(a rem &2 pow 30):int64) =
      (word_join (iword(b rem &2 pow 30):int32)
                 (iword(a rem &2 pow 30):int32):int64)`,
  REPEAT GEN_TAC THEN
  TRANS_TAC EQ_TRANS
   `word_or
      (word_shl
       (word_and (iword(b rem &2 pow 30):int64)
                 (word 4294967295:int64)) 32)
      (word_and (iword(a rem &2 pow 30):int64)
                (word 4294967295:int64))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[X24_MASK32_REM30];
    MATCH_ACCEPT_TAC
     (SPECL [`(a rem &2 pow 30):int`; `(b rem &2 pow 30):int`]
            X24_PACK2_IWORD)]);;

let X24_ZX_IWORD_REM30 = prove
 (`!x:int.
      (word_zx (iword (x rem &2 pow 30):int32):int64) =
      (iword (x rem &2 pow 30):int64)`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM X24_SUBWORD_IWORD_64_32;
              GSYM X24_MASK32_ZX_SUBWORD;
              X24_MASK32_REM30]);;

let X24_MASK30_JOIN64 = prove
 (`!h:int64 l:int64.
      word_and (word 19807040610119340325750177791:int128)
               (word_join h l:int128) =
      word_join (word_and (word 1073741823:int64) h)
                (word_and (word 1073741823:int64) l)`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST);;

let X24_WORD_ROW_DIGIT_TOP_ZERO = prove
 (`!a b:int l r:int list c:int.
      word_and (word 1073741823:int64)
       (word_add (iword ((&64 * b) * EL 8 r):int64)
        (word_add (iword ((&64 * a) * EL 8 l):int64) (iword c))) =
      (iword ((c + &64 * a * EL 8 l + &64 * b * EL 8 r + &0)
              rem &2 pow 30):int64)`,
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC
   (REWRITE_RULE[INT_MUL_LZERO; INT_MUL_RZERO;
                 X24_IWORD_ZERO; WORD_ADD_0]
    (SPECL [`a:int`; `b:int`; `&0:int`;
            `l:int list`; `r:int list`; `c:int`]
           X24_WORD_ROW_DIGIT_TOP)));;

let X24_MONT_RAW_SWAP = prove
 (`!a b:int l r:int list.
      (((b * EL 0 r + a * EL 0 l) * &7064091 + &2 pow 23)
       rem &2 pow 24 - &2 pow 23) =
      x24_mont_digit a b l r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x24_mont_digit] THEN
  SUBGOAL_THEN
   `b * EL 0 r + a * EL 0 l = a * EL 0 l + b * EL 0 r:int`
  SUBST1_TAC THENL [CONV_TAC INT_RING; REFL_TAC]);;

(* The updater acts on these four mathematical rows in this exact order. *)

let X24_MACHINE_ROWS =
 [(`u:int`,`v:int`,`&0:int`,`fl:int list`,`gl:int list`);
  (`r:int`,`ss:int`,`&0:int`,`fl:int list`,`gl:int list`);
  (`u:int`,`v:int`,`x24_mont_digit u v vl sl`,
   `vl:int list`,`sl:int list`);
  (`r:int`,`ss:int`,`x24_mont_digit r ss vl sl`,
   `vl:int list`,`sl:int list`)];;

let X24_SPECIALIZE_ROW th (a,b,m,l,r) = SPECL [a;b;m;l;r] th;;

let X24_ROW_WORD_CARRY_NORM_THMS =
 List.concat
  (List.map
    (fun (a,b,m,l,r) ->
      List.map
       (fun i ->
         REWRITE_RULE[ARITH]
          (SPECL [a;b;m;l;r;mk_small_numeral i]
                 X24_ROW_WORD_CARRY))
       (0--6))
    X24_MACHINE_ROWS);;

let X24_ROW_WORD_CARRY0_THMS' =
 List.map
  (X24_SPECIALIZE_ROW X24_ROW_WORD_CARRY0_MACHINE')
  X24_MACHINE_ROWS;;

let X24_ROW_WORD_CARRY_TOP_THMS =
 List.map
  (X24_SPECIALIZE_ROW X24_ROW_WORD_CARRY_TOP)
  X24_MACHINE_ROWS;;

let X24_ROW_WORD_CARRY_TOP_ZERO_THMS =
 [SPECL [`u:int`; `v:int`; `fl:int list`; `gl:int list`]
        X24_ROW_WORD_CARRY_TOP_ZERO;
  SPECL [`r:int`; `ss:int`; `fl:int list`; `gl:int list`]
        X24_ROW_WORD_CARRY_TOP_ZERO];;

let X24_ROW_WORD_DIGIT_NORM_THMS =
 List.concat
  (List.map
    (fun (a,b,m,l,r) ->
      List.map
       (fun i ->
         REWRITE_RULE[ARITH]
          (SPECL [a;b;m;l;r;
                  list_mk_comb
                   (`x24_row_carry`,[a;b;m;l;r;mk_small_numeral i]);
                  mk_small_numeral i]
                 X24_WORD_ROW_DIGIT))
       (0--6))
    X24_MACHINE_ROWS);;

let X24_QPATS =
 [`read Q0 (s:armstate) = (x:int128)`;
  `read Q1 (s:armstate) = (x:int128)`;
  `read Q2 (s:armstate) = (x:int128)`;
  `read Q3 (s:armstate) = (x:int128)`;
  `read Q4 (s:armstate) = (x:int128)`;
  `read Q5 (s:armstate) = (x:int128)`;
  `read Q6 (s:armstate) = (x:int128)`;
  `read Q7 (s:armstate) = (x:int128)`;
  `read Q8 (s:armstate) = (x:int128)`;
  `read Q9 (s:armstate) = (x:int128)`;
  `read Q10 (s:armstate) = (x:int128)`;
  `read Q11 (s:armstate) = (x:int128)`;
  `read Q12 (s:armstate) = (x:int128)`;
  `read Q13 (s:armstate) = (x:int128)`;
  `read Q14 (s:armstate) = (x:int128)`;
  `read Q15 (s:armstate) = (x:int128)`;
  `read Q16 (s:armstate) = (x:int128)`;
  `read Q17 (s:armstate) = (x:int128)`;
  `read Q18 (s:armstate) = (x:int128)`;
  `read Q19 (s:armstate) = (x:int128)`;
  `read Q20 (s:armstate) = (x:int128)`;
  `read Q21 (s:armstate) = (x:int128)`;
  `read Q22 (s:armstate) = (x:int128)`;
  `read Q23 (s:armstate) = (x:int128)`;
  `read Q24 (s:armstate) = (x:int128)`;
  `read Q25 (s:armstate) = (x:int128)`;
  `read Q26 (s:armstate) = (x:int128)`;
  `read Q27 (s:armstate) = (x:int128)`;
  `read Q28 (s:armstate) = (x:int128)`;
  `read Q29 (s:armstate) = (x:int128)`;
  `read Q30 (s:armstate) = (x:int128)`;
  `read Q31 (s:armstate) = (x:int128)`];;

let X24_QPATS_SAFE =
 [`(x:int) <= y`; `(x:int) < y`; `LENGTH(l:A list) = n`] @ X24_QPATS;;

let X24_QPATS_UPDATE =
 X24_QPATS_SAFE @
 [`read X7 (s:armstate) = (x:int64)`;
  `x24_row_machine_safe a b m l r`];;

(* Local copy of the small, architecture-independent SIMD cleanup used by
   upstream ML-KEM proofs.  Pulling in common/mlkem_mldsa.ml just for this
   conversion would add an unrelated NTT theory dependency. *)

let X24_SIMD_SIMPLIFY_CONV unfold_defs =
 TOP_DEPTH_CONV
  (REWR_CONV WORD_SUBWORD_AND ORELSEC WORD_SIMPLE_SUBWORD_CONV) THENC
 DEPTH_CONV WORD_NUM_RED_CONV THENC
 REWRITE_CONV (map GSYM unfold_defs);;

let X24_SIMD_SIMPLIFY_TAC unfold_defs =
 let arm_simdable =
  can (term_match [] `read X (s:armstate):int128 = whatever`) in
 let simdable tm = arm_simdable tm in
 TRY(FIRST_X_ASSUM
  (ASSUME_TAC o
   CONV_RULE(RAND_CONV (X24_SIMD_SIMPLIFY_CONV unfold_defs)) o
   check (simdable o concl)));;

(* Source: x24_invert25519.ml:2410-2506; row_tactic_helpers. *)
let X24_UPDATE_SAFE_TM =
 `x24_update_machine_safe u r v ss fl gl vl sl`;;

let X24_ROW_SAFE_TM (a,b,m,l,r) =
 list_mk_comb(`x24_row_machine_safe`,[a;b;m;l;r]);;

let X24_ASSUME_MATCHED_IMP_TAC th =
 let ant,_ = dest_imp(concl th) in
 ASSUME_TAC(MATCH_MP th (ASSUME ant));;

let x24_pack_even = new_definition
 `x24_pack_even (a:int) (c:int) =
    (word_join
      (word_zx (iword c:int32):int64)
      (word_zx (iword a:int32):int64):int128)`;;

let x24_register_layout_presli_zx = new_definition
 `x24_register_layout_presli_zx
    (fl:int list) (gl:int list) (vl:int list) (sl:int list)
    (st:armstate) <=>
    LENGTH fl = 9 /\ LENGTH gl = 9 /\
    LENGTH vl = 9 /\ LENGTH sl = 9 /\
    read Q0 st = x24_pack4 (EL 0 fl) (EL 1 fl) (EL 0 gl) (EL 1 gl) /\
    read Q1 st = x24_pack4 (EL 2 fl) (EL 3 fl) (EL 2 gl) (EL 3 gl) /\
    read Q2 st = x24_pack4 (EL 4 fl) (EL 5 fl) (EL 4 gl) (EL 5 gl) /\
    read Q3 st = x24_pack_even (EL 6 fl) (EL 6 gl) /\
    read Q18 st = x24_pack_even (EL 7 fl) (EL 7 gl) /\
    read Q4 st = x24_packtop (EL 8 fl) (EL 8 gl) /\
    read Q5 st = x24_pack4 (EL 0 vl) (EL 1 vl) (EL 0 sl) (EL 1 sl) /\
    read Q6 st = x24_pack4 (EL 2 vl) (EL 3 vl) (EL 2 sl) (EL 3 sl) /\
    read Q7 st = x24_pack4 (EL 4 vl) (EL 5 vl) (EL 4 sl) (EL 5 sl) /\
    read Q16 st = x24_pack4 (EL 6 vl) (EL 7 vl) (EL 6 sl) (EL 7 sl) /\
    read Q17 st = x24_packtop (EL 8 vl) (EL 8 sl)`;;

let X24_SLI_PACK4_ZX = prove
 (`!a b c d:int.
      word_join
       (word_or
         (word_shl (word_zx (iword d:int32):int64) 32)
         (word_zx (iword c:int32):int64))
       (word_or
         (word_shl (word_zx (iword b:int32):int64) 32)
         (word_zx (iword a:int32):int64)) =
      x24_pack4 a b c d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x24_pack4; X24_WORD_OR_JOIN32]);;

let X24_JOIN_HALVES128 = prove
 (`!h:int64 l:int64.
      word_subword (word_join h l:int128) (0,64) = l /\
      word_subword (word_join h l:int128) (64,64) = h`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST);;

let X24_MASK32_WORD_ZX = prove
 (`!x:int32.
      word_and (word_zx x:int64) (word 4294967295) = word_zx x`,
  CONV_TAC WORD_BLAST);;

let X24_PAIR_DIGIT_TAC =
 ASM_REWRITE_TAC
  (X24_ROW_WORD_DIGIT_NORM_THMS @
   [X24_MASK32_REM30; X24_PACK2_REM30_CORE;
    x24_row_digit; x24_row_stage]) THEN
 CONV_TAC NUM_REDUCE_CONV THEN
 REWRITE_TAC[INT_MUL_RZERO];;

let X24_EVEN_DIGIT6_TAC =
 REWRITE_TAC[X24_MASK30_JOIN64] THEN
 ASM_REWRITE_TAC X24_ROW_WORD_DIGIT_NORM_THMS THEN
 REWRITE_TAC[x24_row_digit; x24_row_stage] THEN
 CONV_TAC NUM_REDUCE_CONV THEN
 REWRITE_TAC[INT_MUL_RZERO; X24_ZX_IWORD_REM30];;

let X24_EVEN_DIGIT7_ZERO_TAC =
 REWRITE_TAC[X24_MASK30_JOIN64] THEN
 REWRITE_TAC[X24_WORD_ROW_DIGIT_TOP_ZERO] THEN
 REWRITE_TAC[x24_row_digit; x24_row_stage] THEN
 CONV_TAC NUM_REDUCE_CONV THEN
 REWRITE_TAC[INT_MUL_RZERO; X24_ZX_IWORD_REM30];;

let X24_MONT_PAIR_TAC =
 REWRITE_TAC[X24_ADD_SUB_ASSOC] THEN
 ASM_REWRITE_TAC[] THEN
 X24_PAIR_DIGIT_TAC;;

let X24_MONT_TOPPAIR_TAC =
 REWRITE_TAC[X24_ADD_SUB_ASSOC] THEN
 ASM_REWRITE_TAC[] THEN
 ASM_REWRITE_TAC
  (X24_ROW_WORD_DIGIT_NORM_THMS @
   [X24_WORD_ROW_DIGIT_TOP;
    X24_MASK32_REM30; X24_PACK2_REM30_CORE;
    x24_row_digit; x24_row_stage]) THEN
 CONV_TAC NUM_REDUCE_CONV;;

let X24_MONT_TOP_TAC =
 REWRITE_TAC[X24_ADD_SUB_ASSOC] THEN ASM_REWRITE_TAC[];;

(* Source: x24_invert25519.ml:3172-4084; packed_divstep_arithmetic. *)
let BIT_1_WORD_ISHR = prove
 (`!x:int64. bit 1 x = bit 0 (word_ishr x 1)`,
  CONV_TAC WORD_BLAST);;

let VAL_WORD_AND_2_ISHR = prove
 (`!x:int64. val(word_and x (word 2)) = 0 <=> ~bit 0 (word_ishr x 1)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[ARITH_RULE `2 = 2 EXP 1`] THEN
  REWRITE_TAC[VAL_WORD_AND_POW2; GSYM BIT_1_WORD_ISHR] THEN
  REWRITE_TAC[bitval] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

let x24_fvec1 = define
 `x24_fvec1 n (d,f,g) =
    divstep_f n (d,f rem &2 pow 24,g rem &2 pow 24) -
    &2 pow (37 - n) *
    (divstep_mat n (d,f rem &2 pow 24,g rem &2 pow 24))$1$1 -
    &2 pow (62 - n) *
    (divstep_mat n (d,f rem &2 pow 24,g rem &2 pow 24))$1$2`;;

let x24_gvec1 = define
 `x24_gvec1 n (d,f,g) =
    divstep_g n (d,f rem &2 pow 24,g rem &2 pow 24) -
    &2 pow (37 - n) *
    (divstep_mat n (d,f rem &2 pow 24,g rem &2 pow 24))$2$1 -
    &2 pow (62 - n) *
    (divstep_mat n (d,f rem &2 pow 24,g rem &2 pow 24))$2$2`;;

let x24_dvec1 = define
 `x24_dvec1 n (d,f,g) =
    divstep_d n (d,f rem &2 pow 24,g rem &2 pow 24)`;;

let X24_DVEC1_BOUND = prove
 (`!n d f g. abs(x24_dvec1 n (d,f,g)) <= abs(d) + &2 * &n`,
  REPLICATE_TAC 3
   (GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC) THEN
  REWRITE_TAC[x24_dvec1] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[DIVSTEP_D; GSYM INT_OF_NUM_SUC] THEN
  ASM_INT_ARITH_TAC);;

let X24_FVEC1_PARITY = prove
 (`!n d f g.
        n <= 24
        ==> x24_fvec1 n (d,f,g) rem &2 =
            divstep_f n (d,f rem &2 pow 24,g rem &2 pow 24) rem &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x24_fvec1; INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `n pow 1 divides p /\ n pow 1 divides q
    ==> (x - p * a - q * b:int == x) (mod n)`) THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_ARITH_TAC);;

let X24_GVEC1_PARITY = prove
 (`!n d f g.
        n <= 24
        ==> x24_gvec1 n (d,f,g) rem &2 =
            divstep_g n (d,f rem &2 pow 24,g rem &2 pow 24) rem &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x24_gvec1; INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `n pow 1 divides p /\ n pow 1 divides q
    ==> (x - p * a - q * b:int == x) (mod n)`) THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_ARITH_TAC);;

let X24_DVEC1 = prove
 (`(!d f g. x24_dvec1 0 (d,f,g) = d) /\
   (!n t. n <= 24
          ==> x24_dvec1 (SUC n) t =
              if x24_dvec1 n t >= &0 /\ x24_gvec1 n t rem &2 = &1
              then &2 - x24_dvec1 n t else &2 + x24_dvec1 n t)`,
  REWRITE_TAC[FORALL_PAIR_THM; x24_dvec1; DIVSTEP_D] THEN
  SIMP_TAC[X24_GVEC1_PARITY]);;

let X24_FVEC1 = prove
 (`(!d f g. x24_fvec1 0 (d,f,g) = f rem &2 pow 24 - &2 pow 37) /\
   (!n t. n <= 24
          ==> x24_fvec1 (SUC n) t =
              if x24_dvec1 n t >= &0 /\ x24_gvec1 n t rem &2 = &1
              then x24_gvec1 n t else x24_fvec1 n t)`,
  REWRITE_TAC[FORALL_PAIR_THM; x24_fvec1; DIVSTEP_F; divstep_mat] THEN
  SIMP_TAC[imat_I; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  CONJ_TAC THENL [CONV_TAC INT_ARITH; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `d:int`; `f:int`; `g:int`] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[X24_GVEC1_PARITY] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[x24_dvec1; x24_gvec1] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 24 ==> 37 - n = (37 - SUC n) + 1`] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 24 ==> 62 - n = (62 - SUC n) + 1`] THEN
  REWRITE_TAC[INT_POW_ADD; INT_POW_1; GSYM INT_MUL_ASSOC] THEN
  SIMP_TAC[imat_mul; VECTOR_2; ISUM_2; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  INT_ARITH_TAC);;

let X24_GVEC1 = prove
 (`(!d f g. x24_gvec1 0 (d,f,g) = g rem &2 pow 24 - &2 pow 62) /\
   (!n t. n <= 24
          ==> x24_gvec1 (SUC n) t =
              if x24_dvec1 n t >= &0 /\ x24_gvec1 n t rem &2 = &1
              then (x24_gvec1 n t - x24_fvec1 n t) div &2
              else (x24_gvec1 n t +
                    x24_gvec1 n t rem &2 * x24_fvec1 n t) div &2)`,
  REWRITE_TAC[FORALL_PAIR_THM; x24_gvec1; DIVSTEP_G; divstep_mat] THEN
  REWRITE_TAC[GSYM x24_gvec1] THEN
  SIMP_TAC[imat_I; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  CONJ_TAC THENL [CONV_TAC INT_ARITH; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `d:int`; `f:int`; `g:int`] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[X24_GVEC1_PARITY] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[x24_dvec1; x24_fvec1; x24_gvec1] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 24 ==> 37 - n = 1 + (37 - SUC n)`] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 24 ==> 62 - n = 1 + (62 - SUC n)`] THEN
  REWRITE_TAC[INT_POW_ADD; INT_POW_1; GSYM INT_MUL_ASSOC] THEN
  REWRITE_TAC[INT_ARITH
   `(x - &2 * y - &2 * z) - (x' - &2 * y' - &2 * z'):int =
    (x - x') + &2 * ((y' + z') - (y + z))`] THEN
  REWRITE_TAC[INT_ARITH
   `(x - &2 * y - &2 * z) + b * (x' - &2 * y' - &2 * z'):int =
    (x + b * x') + &2 * --(b * (y' + z') + (y + z))`] THEN
  SIMP_TAC[INT_DIV_MUL_ADD; INT_OF_NUM_EQ; ARITH_EQ] THEN
  SIMP_TAC[imat_mul; VECTOR_2; ISUM_2; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  INT_ARITH_TAC);;

let X24_FGVEC1_PACK = prove
 (`!d f g.
     word_or (word_and (iword f) (word 16777215))
             (word 18446743936270598144):int64 =
       iword(x24_fvec1 0 (d,f,g)) /\
     word_or (word_and (iword g) (word 16777215))
             (word 13835058055282163712):int64 =
       iword(x24_gvec1 0 (d,f,g))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[X24_FVEC1; X24_GVEC1; DIVSTEP_F; DIVSTEP_G; divstep_mat] THEN
  SIMP_TAC[imat_I; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  W(MP_TAC o PART_MATCH (rand o rand) WORD_ADD_OR o lhand o snd) THEN
  (ANTS_TAC THENL [CONV_TAC WORD_BLAST; DISCH_THEN(SUBST1_TAC o SYM)]) THEN
  REWRITE_TAC[INT_SUB] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[IWORD_INT_ADD] THEN
  CONV_TAC WORD_REDUCE_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[WORD_AND_MASK_WORD; GSYM(NUM_REDUCE_CONV `2 EXP 24 - 1`)] THEN
  REWRITE_TAC[WORD_IWORD; IWORD_EQ; GSYM INT_OF_NUM_CLAUSES; DIMINDEX_64] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
  MATCH_MP_TAC INT_EQ_IMP_CONG THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!m:int. (x == y) (mod m) /\ n divides m ==> (x == y) (mod n)`) THEN
  EXISTS_TAC `(&2:int) pow dimindex(:64)` THEN REWRITE_TAC[VAL_IWORD_CONG] THEN
  REWRITE_TAC[DIMINDEX_64; GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV);;

let X24_IVAL_IWORD_DVEC1 = prove
 (`!n d f g.
        abs(d) < &2 pow 63 - &2 * &n
        ==> ival(iword(x24_dvec1 n (d,f,g)):int64) =
            x24_dvec1 n (d,f,g)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] X24_DVEC1_BOUND) THEN
  ASM_INT_ARITH_TAC);;

let X24_FVEC1_BOUNDS,X24_GVEC1_BOUNDS = (CONJ_PAIR o prove)
 (`(!n d f g.
        n <= 12
        ==> --(&2 pow 62) <= x24_fvec1 n (d,f,g) /\
            x24_fvec1 n (d,f,g) < &2 pow 62) /\
   (!n d f g.
        n <= 12
        ==> --(&2 pow 62) <= x24_gvec1 n (d,f,g) /\
            x24_gvec1 n (d,f,g) < &2 pow 62)`,
  REWRITE_TAC[AND_FORALL_THM; TAUT
   `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`] THEN
  REPLICATE_TAC 3
   (GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[X24_FVEC1; X24_GVEC1; ARITH] THEN
    MP_TAC(SPECL [`f:int`; `(&2:int) pow 24`] INT_DIVISION) THEN
    MP_TAC(SPECL [`g:int`; `(&2:int) pow 24`] INT_DIVISION) THEN
    INT_ARITH_TAC;
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `n <= 24` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[X24_FVEC1; X24_GVEC1]] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_LE_DIV_EQ; INT_DIV_LT_EQ; INT_ARITH `(&0:int) < &2`] THEN
  DISJ_CASES_THEN SUBST1_TAC
   (SPEC `x24_gvec1 n (d,f,g)` INT_REM_2_CASES) THEN
  ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Canonicalized packed representation used for the last twelve divsteps.   *)
(* ------------------------------------------------------------------------- *)

let x24_input = define
 `x24_input(d:int,f:int,g:int) =
    (d,f rem &2 pow 24,g rem &2 pow 24)`;;

let x24_mid = define
 `x24_mid t =
    (divstep_d 12 (x24_input t),
     divstep_f 12 (x24_input t) rem &2 pow 12,
     divstep_g 12 (x24_input t) rem &2 pow 12)`;;

let x24_mat2 = define
 `x24_mat2 n t =
    imat_mul (divstep_mat n (x24_mid t))
             (divstep_mat 12 (x24_input t))`;;

let x24_dvec2 = define
 `x24_dvec2 n t = divstep_d n (x24_mid t)`;;

let x24_fvec2 = define
 `x24_fvec2 n t =
    divstep_f n (x24_mid t) -
    &2 pow (25 - n) * (x24_mat2 n t)$1$1 -
    &2 pow (50 - n) * (x24_mat2 n t)$1$2`;;

let x24_gvec2 = define
 `x24_gvec2 n t =
    divstep_g n (x24_mid t) -
    &2 pow (25 - n) * (x24_mat2 n t)$2$1 -
    &2 pow (50 - n) * (x24_mat2 n t)$2$2`;;

let X24_FVEC2_PARITY = prove
 (`!n t. n <= 12
          ==> x24_fvec2 n t rem &2 = divstep_f n (x24_mid t) rem &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x24_fvec2; INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `n pow 1 divides p /\ n pow 1 divides q
    ==> (x - p * a - q * b:int == x) (mod n)`) THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_ARITH_TAC);;

let X24_GVEC2_PARITY = prove
 (`!n t. n <= 12
          ==> x24_gvec2 n t rem &2 = divstep_g n (x24_mid t) rem &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x24_gvec2; INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `n pow 1 divides p /\ n pow 1 divides q
    ==> (x - p * a - q * b:int == x) (mod n)`) THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_ARITH_TAC);;

let X24_MAT2 = prove
 (`(!t. x24_mat2 0 t = divstep_mat 12 (x24_input t)) /\
   (!n t. n <= 12
           ==> x24_mat2 (SUC n) t =
               imat_mul
                (if x24_dvec2 n t >= &0 /\ x24_gvec2 n t rem &2 = &1
                 then vector[vector[&0;&2];vector[-- &1;&1]]
                 else vector[vector[&2;&0];
                             vector[x24_gvec2 n t rem &2;&1]])
                (x24_mat2 n t))`,
  REWRITE_TAC[x24_mat2; divstep_mat; IMAT_MUL_LID] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[x24_dvec2; X24_GVEC2_PARITY; GSYM IMAT_MUL_ASSOC]);;

let X24_DVEC2 = prove
 (`(!t. x24_dvec2 0 t = divstep_d 12 (x24_input t)) /\
   (!n t. n <= 12
           ==> x24_dvec2 (SUC n) t =
               if x24_dvec2 n t >= &0 /\ x24_gvec2 n t rem &2 = &1
               then &2 - x24_dvec2 n t else &2 + x24_dvec2 n t)`,
  CONJ_TAC THENL
   [REWRITE_TAC[x24_dvec2; x24_mid; CONJUNCT1 DIVSTEP_D];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[x24_dvec2; CONJUNCT2 DIVSTEP_D] THEN
    ASM_SIMP_TAC[GSYM X24_GVEC2_PARITY]]);;

let X24_FVEC2 = prove
 (`(!t.
       x24_fvec2 0 t =
       divstep_f 12 (x24_input t) rem &2 pow 12 -
       &2 pow 25 * divstep_mat 12 (x24_input t)$1$1 -
       &2 pow 50 * divstep_mat 12 (x24_input t)$1$2) /\
   (!n t. n <= 12
           ==> x24_fvec2 (SUC n) t =
               if x24_dvec2 n t >= &0 /\ x24_gvec2 n t rem &2 = &1
               then x24_gvec2 n t else x24_fvec2 n t)`,
  CONJ_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[x24_fvec2; x24_mid; X24_MAT2;
                CONJUNCT1 DIVSTEP_F] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV;
    MAP_EVERY X_GEN_TAC [`n:num`; `t:int#int#int`] THEN
    DISCH_TAC THEN
    REWRITE_TAC[x24_fvec2; CONJUNCT2 DIVSTEP_F] THEN
    ASM_SIMP_TAC[X24_MAT2; GSYM X24_GVEC2_PARITY;
                 GSYM x24_dvec2] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[x24_gvec2] THEN
    ASM_SIMP_TAC[ARITH_RULE
      `n <= 12 ==> 25 - n = (25 - SUC n) + 1`] THEN
    ASM_SIMP_TAC[ARITH_RULE
      `n <= 12 ==> 50 - n = (50 - SUC n) + 1`] THEN
    REWRITE_TAC[INT_POW_ADD; INT_POW_1; GSYM INT_MUL_ASSOC] THEN
    SIMP_TAC[imat_mul; VECTOR_2; ISUM_2; LAMBDA_BETA;
             DIMINDEX_2; ARITH] THEN
    INT_ARITH_TAC]);;

let X24_GVEC2 = prove
 (`(!t.
       x24_gvec2 0 t =
       divstep_g 12 (x24_input t) rem &2 pow 12 -
       &2 pow 25 * divstep_mat 12 (x24_input t)$2$1 -
       &2 pow 50 * divstep_mat 12 (x24_input t)$2$2) /\
   (!n t. n <= 12
           ==> x24_gvec2 (SUC n) t =
               if x24_dvec2 n t >= &0 /\ x24_gvec2 n t rem &2 = &1
               then (x24_gvec2 n t - x24_fvec2 n t) div &2
               else (x24_gvec2 n t +
                     x24_gvec2 n t rem &2 * x24_fvec2 n t) div &2)`,
  CONJ_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[x24_gvec2; x24_mid; X24_MAT2;
                CONJUNCT1 DIVSTEP_G] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV;
    MAP_EVERY X_GEN_TAC [`n:num`; `t:int#int#int`] THEN
    DISCH_TAC THEN
    REWRITE_TAC[x24_gvec2; CONJUNCT2 DIVSTEP_G] THEN
    REWRITE_TAC[GSYM x24_gvec2] THEN
    ASM_SIMP_TAC[X24_MAT2; X24_GVEC2_PARITY; GSYM x24_dvec2] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[x24_fvec2; x24_gvec2] THEN
    ASM_SIMP_TAC[ARITH_RULE
      `n <= 12 ==> 25 - n = 1 + (25 - SUC n)`] THEN
    ASM_SIMP_TAC[ARITH_RULE
      `n <= 12 ==> 50 - n = 1 + (50 - SUC n)`] THEN
    REWRITE_TAC[INT_POW_ADD; INT_POW_1; GSYM INT_MUL_ASSOC] THEN
    REWRITE_TAC[INT_ARITH
     `(x - &2 * y - &2 * z) - (x' - &2 * y' - &2 * z'):int =
      (x - x') + &2 * ((y' + z') - (y + z))`] THEN
    REWRITE_TAC[INT_ARITH
     `(x - &2 * y - &2 * z) + b * (x' - &2 * y' - &2 * z'):int =
      (x + b * x') + &2 * --(b * (y' + z') + (y + z))`] THEN
    SIMP_TAC[INT_DIV_MUL_ADD; INT_OF_NUM_EQ; ARITH_EQ] THEN
    SIMP_TAC[imat_mul; VECTOR_2; ISUM_2; LAMBDA_BETA;
             DIMINDEX_2; ARITH] THEN
    INT_ARITH_TAC]);;

let X24_DVEC2_BOUND = prove
 (`!n (d:int) f g.
        abs(x24_dvec2 n (d,f,g)) <= abs d + &24 + &2 * &n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x24_dvec2; x24_mid] THEN
  MP_TAC(SPECL
   [`n:num`; `divstep_d 12 (x24_input(d,f,g)):int`;
    `divstep_f 12 (x24_input(d,f,g)) rem ((&2:int) pow 12)`;
    `divstep_g 12 (x24_input(d,f,g)) rem ((&2:int) pow 12)`]
   DIVSTEP_D_BOUND) THEN
  MP_TAC(SPECL
   [`12`; `d:int`; `f rem ((&2:int) pow 24)`;
    `g rem ((&2:int) pow 24)`] DIVSTEP_D_BOUND) THEN
  REWRITE_TAC[x24_input] THEN CONV_TAC NUM_REDUCE_CONV THEN
  INT_ARITH_TAC);;

let X24_IVAL_IWORD_DVEC2 = prove
 (`!n (d:int) f g.
        abs d < &2 pow 62 /\ n <= 12
        ==> ival(iword(x24_dvec2 n (d,f,g)):int64) =
            x24_dvec2 n (d,f,g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&n:int) <= &12` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_LE]; ALL_TAC] THEN
  MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`] THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`]
    X24_DVEC2_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let X24_FVEC2_BOUNDS,X24_GVEC2_BOUNDS = (CONJ_PAIR o prove)
 (`(!n t:int#int#int.
        n <= 12
        ==> --(&2 pow 62) <= x24_fvec2 n t /\
            x24_fvec2 n t < &2 pow 62) /\
   (!n t:int#int#int.
        n <= 12
        ==> --(&2 pow 62) <= x24_gvec2 n t /\
            x24_gvec2 n t < &2 pow 62)`,
  REWRITE_TAC[AND_FORALL_THM; TAUT
   `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`] THEN
  GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[X24_FVEC2; X24_GVEC2; ARITH] THEN
    MP_TAC(SPECL [`12`; `x24_input(t:int#int#int)`]
      DIVSTEP_MAT_ABS_BOUNDS) THEN
    MP_TAC(SPECL
     [`divstep_f 12 (x24_input(t:int#int#int)):int`;
      `(&2:int) pow 12`] INT_DIVISION) THEN
    MP_TAC(SPECL
     [`divstep_g 12 (x24_input(t:int#int#int)):int`;
      `(&2:int) pow 12`] INT_DIVISION) THEN
    MP_TAC(SPEC `divstep_mat 12 (x24_input(t:int#int#int))$1$1`
      INT_ABS_LE) THEN
    MP_TAC(SPEC `divstep_mat 12 (x24_input(t:int#int#int))$1$2`
      INT_ABS_LE) THEN
    MP_TAC(SPEC `divstep_mat 12 (x24_input(t:int#int#int))$2$1`
      INT_ABS_LE) THEN
    MP_TAC(SPEC `divstep_mat 12 (x24_input(t:int#int#int))$2$2`
      INT_ABS_LE) THEN
    MP_TAC(SPEC `divstep_mat 12 (x24_input(t:int#int#int))$1$1`
      INT_ABS_POS) THEN
    MP_TAC(SPEC `divstep_mat 12 (x24_input(t:int#int#int))$1$2`
      INT_ABS_POS) THEN
    MP_TAC(SPEC `divstep_mat 12 (x24_input(t:int#int#int))$2$1`
      INT_ABS_POS) THEN
    MP_TAC(SPEC `divstep_mat 12 (x24_input(t:int#int#int))$2$2`
      INT_ABS_POS) THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC;
    DISCH_THEN(ASSUME_TAC o MATCH_MP
     (ARITH_RULE `SUC n <= 12 ==> n <= 12`)) THEN
    FIRST_X_ASSUM(MP_TAC o check(is_imp o concl)) THEN
    ASM_SIMP_TAC[X24_FVEC2; X24_GVEC2] THEN STRIP_TAC] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_LE_DIV_EQ; INT_DIV_LT_EQ;
               INT_ARITH `(&0:int) < &2`] THEN
  DISJ_CASES_THEN SUBST1_TAC
   (SPEC `x24_gvec2 n (t:int#int#int)` INT_REM_2_CASES) THEN
  ASM_INT_ARITH_TAC);;

let X24_DVEC2_FINAL = prove
 (`!d f g:int.
        x24_dvec2 12 (d,f,g) = divstep_d 24 (x24_input(d,f,g))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x24_dvec2; x24_mid; ARITH_RULE `24 = 12 + 12`;
              DIVSTEP_DFG_ADD] THEN
  REWRITE_TAC[MATCH_MP DIVSTEP_D_MOD (ARITH_RULE `12 <= 12`)]);;

let X24_MAT2_FINAL = prove
 (`!d f g:int.
        x24_mat2 12 (d,f,g) = divstep_mat 24 (x24_input(d,f,g))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x24_mat2; x24_mid; ARITH_RULE `24 = 12 + 12`;
              DIVSTEP_MAT_ADD] THEN
  REWRITE_TAC[MATCH_MP DIVSTEP_MAT_MOD (ARITH_RULE `12 <= 12`)]);;

let X24_MID_FG_BOUNDS = prove
 (`!d f g:int.
      (--(&2 pow 24) <=
         divstep_f 12 (d,f rem &2 pow 24,g rem &2 pow 24) /\
       divstep_f 12 (d,f rem &2 pow 24,g rem &2 pow 24) < &2 pow 24) /\
      --(&2 pow 24) <=
         divstep_g 12 (d,f rem &2 pow 24,g rem &2 pow 24) /\
      divstep_g 12 (d,f rem &2 pow 24,g rem &2 pow 24) < &2 pow 24`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL
   [`(&2:int) pow 24`; `12`; `d:int`;
    `f rem ((&2:int) pow 24)`; `g rem ((&2:int) pow 24)`]
   DIVSTEP_F_BOUNDS) THEN
  MP_TAC(SPECL
   [`(&2:int) pow 24`; `12`; `d:int`;
    `f rem ((&2:int) pow 24)`; `g rem ((&2:int) pow 24)`]
   DIVSTEP_G_BOUNDS) THEN
  MP_TAC(SPECL [`f:int`; `(&2:int) pow 24`] INT_DIVISION) THEN
  MP_TAC(SPECL [`g:int`; `(&2:int) pow 24`] INT_DIVISION) THEN
  CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let X24_D_CANON_STAGE1 = prove
 (`!d f g:int. x24_dvec1 12 (d,f,g) = x24_dvec2 0 (d,f,g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x24_dvec1; X24_DVEC2; x24_input]);;

let X24_CANON_G_PARITY = prove
 (`!d f g:int.
        x24_gvec1 12 (d,f,g) rem &2 = x24_gvec2 0 (d,f,g) rem &2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC
   [MATCH_MP X24_GVEC1_PARITY (ARITH_RULE `12 <= 24`);
    MATCH_MP X24_GVEC2_PARITY (ARITH_RULE `0 <= 12`);
    x24_mid; CONJUNCT1 DIVSTEP_G; x24_input] THEN
  REWRITE_TAC[ARITH_RULE `12 = SUC 11`; INT_POW;
              CONJUNCT1 INT_REM_REM_MUL]);;

(* The masks below retain the signed high matrix fields and the low 12-bit
   residue while discarding the redundant bits of the 24-bit middle value. *)

let X24_CANON_WORD = prove
 (`!x y:int64.
      word_and x (word 18446744073675997184) = word 0 /\
      word_and y (word 33554431) = word 0
      ==> word_and (word_add x y) (word 18446744073676001279) =
          word_add (word_and x (word 4095)) y`,
  let high = EQT_ELIM(WORD_REDUCE_CONV
   `(word 18446744073675997184:int64) = word_not(word 33554431)`) in
  let canon = EQT_ELIM(WORD_REDUCE_CONV
   `(word 18446744073676001279:int64) =
    word_or(word_not(word 33554431))(word 4095)`) in
  let low = EQT_ELIM(WORD_REDUCE_CONV
   `word_and(word 4095:int64)(word_not(word 33554431)) = word 0`) in
  REWRITE_TAC[high; canon] THEN REPEAT STRIP_TAC THEN ASSUME_TAC low THEN
  SUBGOAL_THEN `word_and(x:int64)y = word 0` ASSUME_TAC THENL
   [POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    CONV_TAC WORD_BITWISE_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `word_and(word_and(x:int64)(word 4095))y = word 0`
  ASSUME_TAC THENL
   [POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    CONV_TAC WORD_BITWISE_RULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[WORD_ADD_OR] THEN REWRITE_TAC[high; canon] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  CONV_TAC WORD_BITWISE_RULE);;

let X24_CANON_LOWHI = prove
 (`!l:int.
      --(&2 pow 24) <= l /\ l < &2 pow 24
      ==> word_and (iword(l + &2 pow 24):int64)
                   (word 18446744073675997184) = word 0`,
  let high = EQT_ELIM(WORD_REDUCE_CONV
   `(word 18446744073675997184:int64) = word_not(word 33554431)`) in
  let p24 = INT_REDUCE_CONV `(&2:int) pow 24` in
  let p64 = INT_REDUCE_CONV `(&2:int) pow 64` in
  REWRITE_TAC[high; GSYM(NUM_REDUCE_CONV `2 EXP 25 - 1`);
              CONJUNCT1 WORD_AND_NOT_MASK_WORD] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ; DIV_EQ_0] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  MP_TAC(ISPEC `l + ((&2:int) pow 24)`
    (INST_TYPE [`:64`,`:N`] INT_VAL_IWORD)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DIMINDEX_64; p24; p64] THEN
    CONJ_TAC THEN ASM_INT_ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[p24] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC]);;

let X24_CANON_ALIGN = prove
 (`!h:int.
      word_and (iword((&2 pow 25) * h):int64) (word 33554431) = word 0`,
  GEN_TAC THEN REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 25 - 1`)] THEN
  REWRITE_TAC[GSYM WORD_SHL_IWORD] THEN
  SIMP_TAC[WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_SHL;
           BIT_MASK_WORD; BIT_WORD_0; DIMINDEX_64] THEN
  ARITH_TAC);;

let X24_CANON_LOW = prove
 (`!l:int.
      --(&2 pow 24) <= l /\ l < &2 pow 24
      ==> word_and (iword(l + &2 pow 24):int64) (word 4095) =
          iword(l rem &2 pow 12)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 12 - 1`);
              GSYM WORD_OF_BITS_MASK] THEN
  REWRITE_TAC[GSYM IVAL_EQ] THEN
  ASM_SIMP_TAC[IVAL_WORD_AND_MASK; DIMINDEX_64; ARITH_RULE `12 < 64`] THEN
  SUBGOAL_THEN
   `ival(iword(l + &2 pow 24):int64) = l + &2 pow 24`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(INT_REDUCE_CONV `(&2:int) pow 24`) THEN
    MP_TAC(INT_REDUCE_CONV `(&2:int) pow 63`) THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ival(iword(l rem &2 pow 12):int64) = l rem &2 pow 12`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
    MP_TAC(SPECL [`l:int`; `(&2:int) pow 12`] INT_DIVISION) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(INT_REDUCE_CONV `(&2:int) pow 12`) THEN
    MP_TAC(INT_REDUCE_CONV `(&2:int) pow 63`) THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM INT_ADD_REM] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[INT_ADD_RID; INT_REM_REM]);;

let X24_CANON_GENERIC = prove
 (`!l h:int.
      --(&2 pow 24) <= l /\ l < &2 pow 24
      ==> word_and
           (word_add (iword(l + &2 pow 25 * h):int64) (word 16777216))
           (word 18446744073676001279) =
          iword(l rem &2 pow 12 + &2 pow 25 * h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `word_add (iword(l + &2 pow 25 * h):int64) (word 16777216) =
    word_add (iword(l + &2 pow 24)) (iword(&2 pow 25 * h))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(word 16777216:int64) = iword(&2 pow 24)`
    SUBST1_TAC THENL
     [CONV_TAC(RAND_CONV INT_REDUCE_CONV) THEN CONV_TAC WORD_REDUCE_CONV;
      REWRITE_TAC[GSYM IWORD_INT_ADD] THEN AP_TERM_TAC THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`iword(l + &2 pow 24):int64`; `iword(&2 pow 25 * h):int64`]
   X24_CANON_WORD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC X24_CANON_LOWHI THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[X24_CANON_ALIGN]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[X24_CANON_LOW] THEN REWRITE_TAC[GSYM IWORD_INT_ADD]);;

let X24_PACK_REWRITE = prove
 (`!l a b:int.
      (l - &2 pow 25 * a - &2 pow 50 * b =
       l + &2 pow 25 * (--a - &2 pow 25 * b)) /\
      (l rem &2 pow 12 - &2 pow 25 * a - &2 pow 50 * b =
       l rem &2 pow 12 + &2 pow 25 * (--a - &2 pow 25 * b))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN CONV_TAC INT_RING);;

let X24_CANON_STAGE1 = prove
 (`!d f g:int.
      word_and
       (word_add (iword(x24_fvec1 12 (d,f,g)):int64) (word 16777216))
       (word 18446744073676001279) = iword(x24_fvec2 0 (d,f,g)) /\
      word_and
       (word_add (iword(x24_gvec1 12 (d,f,g)):int64) (word 16777216))
       (word 18446744073676001279) = iword(x24_gvec2 0 (d,f,g))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x24_fvec1; x24_gvec1; X24_FVEC2; X24_GVEC2;
              x24_input] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[X24_PACK_REWRITE] THEN CONJ_TAC THEN
  MATCH_MP_TAC X24_CANON_GENERIC THEN
  MP_TAC(SPECL [`d:int`; `f:int`; `g:int`] X24_MID_FG_BOUNDS) THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Unpacking the four signed matrix entries after all 24 divsteps.          *)
(* ------------------------------------------------------------------------- *)

let X24_ISHR39 = prove
 (`!k r:int.
      --(&2 pow 24) <= k /\ k < &2 pow 24 /\
      &0 <= r /\ r < &2 pow 39
      ==> word_ishr (iword(&2 pow 39 * k + r):int64) 39 = iword k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_ishr] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC INT_DIV_UNIQ THEN
  EXISTS_TAC `r:int` THEN ASM_REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN
  REWRITE_TAC[INT_MUL_SYM] THEN MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_INT_ARITH_TAC);;

let X24_USHR63 = prove
 (`!x:int64. word_ushr x 63 = word(bitval(bit 63 x))`,
  CONV_TAC WORD_BLAST);;

let X24_MSB_IVAL64 = prove
 (`!x:int64. bit 63 x <=> ival x < &0`,
  GEN_TAC THEN MP_TAC(ISPEC `x:int64` MSB_IVAL) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

let X24_MIDDLE_EXTRACT = prove
 (`!l m h:int.
      --(&2 pow 24) < m /\ m <= &2 pow 24 /\
      --(&2 pow 24) < h /\ h <= &2 pow 24 /\
      &0 <= l /\ l < &2 pow 13
      ==> (word_sxfrom 24
           (word_subword
            (iword(l - &2 pow 13 * m - &2 pow 38 * h):int64)
            (13,25)):int64) = iword(--m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(GENL [`x:int64`; `pos:num`]
   (ISPECL [`x:int64`; `pos:num`; `25`]
    WORD_SXFROM_SUBWORD_AS_ISHR_SHL)) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(fun th -> SIMP_TAC[th; ARITH]) THEN
  REWRITE_TAC[WORD_SHL_IWORD] THEN
  REWRITE_TAC[INT_ARITH
   `&2 pow 26 * (l - &2 pow 13 * m - &2 pow 38 * h):int =
    &2 pow 64 * --h + &2 pow 39 * --m + &2 pow 26 * l`] THEN
  ONCE_REWRITE_TAC[GSYM IWORD_REM_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; INT_REM_MUL_ADD] THEN
  REWRITE_TAC[GSYM DIMINDEX_64; IWORD_REM_SIZE] THEN
  MATCH_MP_TAC X24_ISHR39 THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let X24_HIGH_EXTRACT = prove
 (`!l m h:int.
      --(&2 pow 24) < m /\ m <= &2 pow 24 /\
      --(&2 pow 24) < h /\ h <= &2 pow 24 /\
      &0 <= l /\ l < &2 pow 13
      ==> word_add
           (word_ishr
            (iword(l - &2 pow 13 * m - &2 pow 38 * h):int64) 38)
           (word_ushr (iword(--m):int64) 63) = iword(--h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ival(iword(l - &2 pow 13 * m - &2 pow 38 * h):int64) =
    l - &2 pow 13 * m - &2 pow 38 * h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ival(iword(--m):int64) = --m` ASSUME_TAC THENL
   [MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[word_ishr; X24_USHR63; X24_MSB_IVAL64;
                  WORD_IWORD; GSYM IWORD_INT_ADD] THEN
  AP_TERM_TAC THEN REWRITE_TAC[INT_NEG_LT0] THEN
  ASM_CASES_TAC `(&0:int) < m` THEN ASM_REWRITE_TAC[bitval] THENL
   [SUBGOAL_THEN
     `(l - &2 pow 13 * m - &2 pow 38 * h) div &2 pow 38 =
      --h - &1`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INT_DIV_UNIQ THEN
      EXISTS_TAC `&2 pow 38 + l - &2 pow 13 * m:int` THEN
      REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
      INT_ARITH_TAC];
    SUBGOAL_THEN
     `(l - &2 pow 13 * m - &2 pow 38 * h) div &2 pow 38 = --h`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INT_DIV_UNIQ THEN
      EXISTS_TAC `l - &2 pow 13 * m:int` THEN
      REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
      INT_ARITH_TAC]]);;

let X24_UNPACK_BOUNDS = prove
 (`!d f g:int.
      --(&2 pow 24) < x24_mat2 12 (d,f,g)$1$1 /\
      x24_mat2 12 (d,f,g)$1$1 <= &2 pow 24 /\
      --(&2 pow 24) < x24_mat2 12 (d,f,g)$1$2 /\
      x24_mat2 12 (d,f,g)$1$2 <= &2 pow 24 /\
      --(&2 pow 24) < x24_mat2 12 (d,f,g)$2$1 /\
      x24_mat2 12 (d,f,g)$2$1 <= &2 pow 24 /\
      --(&2 pow 24) < x24_mat2 12 (d,f,g)$2$2 /\
      x24_mat2 12 (d,f,g)$2$2 <= &2 pow 24 /\
      &0 <= divstep_f 12 (x24_mid(d,f,g)) + &2 pow 12 /\
      divstep_f 12 (x24_mid(d,f,g)) + &2 pow 12 < &2 pow 13 /\
      &0 <= divstep_g 12 (x24_mid(d,f,g)) + &2 pow 12 /\
      divstep_g 12 (x24_mid(d,f,g)) + &2 pow 12 < &2 pow 13`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`24`; `x24_input(d:int,f:int,g:int)`]
    DIVSTEP_MAT_BOUNDS) THEN
  MP_TAC(SPECL
   [`(&2:int) pow 12`; `12`;
    `divstep_d 12 (x24_input(d:int,f:int,g:int)):int`;
    `divstep_f 12 (x24_input(d:int,f:int,g:int)) rem ((&2:int) pow 12)`;
    `divstep_g 12 (x24_input(d:int,f:int,g:int)) rem ((&2:int) pow 12)`]
   DIVSTEP_F_BOUNDS) THEN
  MP_TAC(SPECL
   [`(&2:int) pow 12`; `12`;
    `divstep_d 12 (x24_input(d:int,f:int,g:int)):int`;
    `divstep_f 12 (x24_input(d:int,f:int,g:int)) rem ((&2:int) pow 12)`;
    `divstep_g 12 (x24_input(d:int,f:int,g:int)) rem ((&2:int) pow 12)`]
   DIVSTEP_G_BOUNDS) THEN
  MP_TAC(SPECL
   [`divstep_f 12 (x24_input(d:int,f:int,g:int)):int`;
    `(&2:int) pow 12`] INT_DIVISION) THEN
  MP_TAC(SPECL
   [`divstep_g 12 (x24_input(d:int,f:int,g:int)):int`;
    `(&2:int) pow 12`] INT_DIVISION) THEN
  REWRITE_TAC[GSYM X24_MAT2_FINAL; GSYM x24_mid] THEN
  CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let X24_ROW_UNPACK = prove
 (`!d f g:int.
      (word_sxfrom 24
       (word_subword
        (word_add (iword(x24_fvec2 12 (d,f,g)):int64) (word 4096))
        (13,25)):int64) = iword(--(x24_mat2 12 (d,f,g)$1$1)) /\
      word_add
       (word_ishr
        (word_add (iword(x24_fvec2 12 (d,f,g)):int64) (word 4096)) 38)
       (word_ushr (iword(--(x24_mat2 12 (d,f,g)$1$1)):int64) 63) =
       iword(--(x24_mat2 12 (d,f,g)$1$2)) /\
      (word_sxfrom 24
       (word_subword
        (word_add (iword(x24_gvec2 12 (d,f,g)):int64) (word 4096))
        (13,25)):int64) = iword(--(x24_mat2 12 (d,f,g)$2$1)) /\
      word_add
       (word_ishr
        (word_add (iword(x24_gvec2 12 (d,f,g)):int64) (word 4096)) 38)
       (word_ushr (iword(--(x24_mat2 12 (d,f,g)$2$1)):int64) 63) =
       iword(--(x24_mat2 12 (d,f,g)$2$2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x24_fvec2; x24_gvec2] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[WORD_RULE
   `word_add (iword x) (word 4096):int64 = iword(x + &4096)`] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[INT_ARITH
   `x - &8192 * m - &274877906944 * h + &4096:int =
    (x + &4096) - &8192 * m - &274877906944 * h`] THEN
  let middle = CONV_RULE(ONCE_DEPTH_CONV INT_REDUCE_CONV)
    X24_MIDDLE_EXTRACT in
  let high = CONV_RULE(ONCE_DEPTH_CONV INT_REDUCE_CONV)
    X24_HIGH_EXTRACT in
  REPEAT CONJ_TAC THEN
  (MATCH_MP_TAC middle ORELSE MATCH_MP_TAC high) THEN
  MP_TAC(SPECL [`d:int`; `f:int`; `g:int`] X24_UNPACK_BOUNDS) THEN
  CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let X24_MAT2_FINAL_EXPANDED = prove
 (`!d f g:int.
      x24_mat2 12 (d,f,g) =
      divstep_mat 24 (d,f rem &2 pow 24,g rem &2 pow 24)`,
  REWRITE_TAC[X24_MAT2_FINAL; x24_input]);;

(* ------------------------------------------------------------------------- *)
(* Word-level forms of one packed divstep.                                   *)
(* ------------------------------------------------------------------------- *)

let X24_COND_SIMPLE = prove
 (`!d:int p:bool.
      (((if p then d < &0 else true) <=>
        (if p then ~(d - &0 = d) else false)) <=>
       d >= &0 /\ p)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `p:bool` THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let X24_FINAL_COND_EQ = prove
 (`!d g:int.
      ival(iword d:int64) = d
      ==> (((if bit 0 (iword g:int64)
             then ival(iword d:int64) < &0 else true) <=>
            (if bit 0 (iword g:int64)
             then ~(ival(iword d:int64) - &0 =
                    ival(iword d:int64))
             else false)) <=>
           d >= &0 /\ g rem &2 = &1)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_SUB_RZERO; BIT_LSB_IWORD] THEN
  ASM_CASES_TAC `g rem &2 = (&1:int)` THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let X24_TEST_WORD_STEP1 = prove
 (`!n d f g.
      n <= 11
      ==> word_add
           (if ~(x24_dvec1 n (d,f,g) >= &0 /\
                 x24_gvec1 n (d,f,g) rem &2 = &1)
            then iword(x24_dvec1 n (d,f,g))
            else word_neg(iword(x24_dvec1 n (d,f,g))))
           (word 2):int64 =
          iword(x24_dvec1 (SUC n) (d,f,g)) /\
          (if x24_dvec1 n (d,f,g) >= &0 /\
              x24_gvec1 n (d,f,g) rem &2 = &1
           then iword(x24_gvec1 n (d,f,g))
           else iword(x24_fvec1 n (d,f,g))):int64 =
          iword(x24_fvec1 (SUC n) (d,f,g)) /\
          (word_ishr
           (word_add (iword(x24_gvec1 n (d,f,g)))
            (if ~(x24_dvec1 n (d,f,g) >= &0 /\
                  x24_gvec1 n (d,f,g) rem &2 = &1)
             then if x24_gvec1 n (d,f,g) rem &2 = &1
                  then iword(x24_fvec1 n (d,f,g))
                  else word 0
             else word_neg
                  (if x24_gvec1 n (d,f,g) rem &2 = &1
                   then iword(x24_fvec1 n (d,f,g))
                   else word 0))) 1:int64) =
          iword(x24_gvec1 (SUC n) (d,f,g))`,
  let gproof =
    DISJ_CASES_THEN SUBST1_TAC
     (SPEC `x24_gvec1 n (d,f,g)` INT_REM_2_CASES) THEN
    CONV_TAC INT_REDUCE_CONV THEN
    ASM_REWRITE_TAC[INT_MUL_LZERO; INT_MUL_LID; INT_ADD_RID] THEN
    REWRITE_TAC[word_ishr] THEN AP_TERM_TAC THEN
    REWRITE_TAC[WORD_ADD_0; INT_POW_1] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[WORD_RULE
     `word_add x (word_neg y) = word_sub x y`] THEN
    REWRITE_TAC[GSYM IWORD_INT_ADD; GSYM IWORD_INT_SUB] THEN
    MATCH_MP_TAC IVAL_IWORD THEN
    REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`] THEN
    MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`]
      X24_FVEC1_BOUNDS) THEN
    MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`]
      X24_GVEC1_BOUNDS) THEN
    ASM_SIMP_TAC[ARITH_RULE `n <= 11 ==> n <= 12`] THEN
    INT_ARITH_TAC in
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 11 ==> n <= 24`;
               CONJUNCT2 X24_DVEC1; CONJUNCT2 X24_FVEC1;
               CONJUNCT2 X24_GVEC1] THEN
  (COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THENL
   [CONV_TAC WORD_RULE; CONV_TAC WORD_RULE; gproof; gproof]);;

let X24_TEST_WORD_STEP2 = prove
 (`!n d f g.
      n <= 11
      ==> word_add
           (if ~(x24_dvec2 n (d,f,g) >= &0 /\
                 x24_gvec2 n (d,f,g) rem &2 = &1)
            then iword(x24_dvec2 n (d,f,g))
            else word_neg(iword(x24_dvec2 n (d,f,g))))
           (word 2):int64 =
          iword(x24_dvec2 (SUC n) (d,f,g)) /\
          (if x24_dvec2 n (d,f,g) >= &0 /\
              x24_gvec2 n (d,f,g) rem &2 = &1
           then iword(x24_gvec2 n (d,f,g))
           else iword(x24_fvec2 n (d,f,g))):int64 =
          iword(x24_fvec2 (SUC n) (d,f,g)) /\
          (word_ishr
           (word_add (iword(x24_gvec2 n (d,f,g)))
            (if ~(x24_dvec2 n (d,f,g) >= &0 /\
                  x24_gvec2 n (d,f,g) rem &2 = &1)
             then if x24_gvec2 n (d,f,g) rem &2 = &1
                  then iword(x24_fvec2 n (d,f,g))
                  else word 0
             else word_neg
                  (if x24_gvec2 n (d,f,g) rem &2 = &1
                   then iword(x24_fvec2 n (d,f,g))
                   else word 0))) 1:int64) =
          iword(x24_gvec2 (SUC n) (d,f,g))`,
  let gproof =
    DISJ_CASES_THEN SUBST1_TAC
     (SPEC `x24_gvec2 n (d,f,g)` INT_REM_2_CASES) THEN
    CONV_TAC INT_REDUCE_CONV THEN
    ASM_REWRITE_TAC[INT_MUL_LZERO; INT_MUL_LID; INT_ADD_RID] THEN
    REWRITE_TAC[word_ishr] THEN AP_TERM_TAC THEN
    REWRITE_TAC[WORD_ADD_0; INT_POW_1] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[WORD_RULE
     `word_add x (word_neg y) = word_sub x y`] THEN
    REWRITE_TAC[GSYM IWORD_INT_ADD; GSYM IWORD_INT_SUB] THEN
    MATCH_MP_TAC IVAL_IWORD THEN
    REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`] THEN
    MP_TAC(SPECL [`n:num`; `(d:int,f:int,g:int)`]
      X24_FVEC2_BOUNDS) THEN
    MP_TAC(SPECL [`n:num`; `(d:int,f:int,g:int)`]
      X24_GVEC2_BOUNDS) THEN
    ASM_SIMP_TAC[ARITH_RULE `n <= 11 ==> n <= 12`] THEN
    INT_ARITH_TAC in
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 11 ==> n <= 12`;
               CONJUNCT2 X24_DVEC2; CONJUNCT2 X24_FVEC2;
               CONJUNCT2 X24_GVEC2] THEN
  (COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THENL
   [CONV_TAC WORD_RULE; CONV_TAC WORD_RULE; gproof; gproof]);;

(* Source: x24_invert25519.ml:4712-4727; parity_and_ival. *)
let X24_MATCHED_WORD_PARITY = prove
 (`!x y:int64 g:int.
      x = y /\ x = iword g
      ==> (bit 0 y <=> g rem &2 = &1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `y:int64 = iword g` SUBST1_TAC THENL
   [ASM_MESON_TAC[];
    REWRITE_TAC[BIT_LSB_IWORD]]);;

let X24_IVAL_IWORD_ABS62 = prove
 (`!d:int. abs d < &2 pow 62
            ==> ival(iword d:int64) = d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[INT_ABS_BOUNDS] THEN
  CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

(* Source: x24_invert25519.ml:4729-4737; scalar_read_patterns. *)
let X24_QPATS_LOOP =
 X24_QPATS_UPDATE @
 [`read X4 (s:armstate) = (x:int64)`;
  `read X5 (s:armstate) = (x:int64)`;
  `read X6 (s:armstate) = (x:int64)`;
  `read X10 (s:armstate) = (x:int64)`;
  `read X11 (s:armstate) = (x:int64)`;
  `read X16 (s:armstate) = (x:int64)`;
  `read X17 (s:armstate) = (x:int64)`];;

(* Source: x24_invert25519.ml:4750-4776; scalar_only_patterns. *)
let X24_QPATS_SCALAR =
 [`(x:int) <= y`; `(x:int) < y`; `LENGTH(l:A list) = n`;
  `(x:int64) = y`;
  `x24_row_machine_safe a b m l r`;
  `read X2 (s:armstate) = (x:int64)`;
  `read X3 (s:armstate) = (x:int64)`;
  `read X4 (s:armstate) = (x:int64)`;
  `read X5 (s:armstate) = (x:int64)`;
  `read X6 (s:armstate) = (x:int64)`;
  `read X7 (s:armstate) = (x:int64)`;
  `read X10 (s:armstate) = (x:int64)`;
  `read X11 (s:armstate) = (x:int64)`;
  `read X16 (s:armstate) = (x:int64)`;
  `read X17 (s:armstate) = (x:int64)`;
  `read NF (s:armstate) <=> p`;
  `read ZF (s:armstate) <=> p`;
  `read CF (s:armstate) <=> p`;
  `read VF (s:armstate) <=> p`;
  `(~read NF (s:armstate) <=> p)`;
  `(~read ZF (s:armstate) <=> p)`;
  `(~read CF (s:armstate) <=> p)`;
  `(~read VF (s:armstate) <=> p)`;
  `((read NF (s:armstate) <=> read VF s) <=> p)`;
  `read NF (s:armstate)`; `~read NF (s:armstate)`;
  `read ZF (s:armstate)`; `~read ZF (s:armstate)`;
  `read CF (s:armstate)`; `~read CF (s:armstate)`;
  `read VF (s:armstate)`; `~read VF (s:armstate)`];;

(* Source: x24_invert25519.ml:4782-4822; scalar_matched_and_delta_tactics. *)
let X24_MATCHED_READ_EQ_TAC lhs rhs =
  fun (asl,w) ->
    let _,hsem =
      tryfind
       (fun ((_,th) as p) ->
          let l,r = dest_eq(concl th) in
          if aconv l lhs && aconv r rhs then p
          else failwith "not semantic")
       asl in
    let _,hraw =
      tryfind
       (fun ((_,th) as p) ->
          let l,r = dest_eq(concl th) in
          if aconv l lhs && not(aconv r rhs) then p
          else failwith "not raw")
       asl in
    (ASSUME_TAC(TRANS (SYM hraw) hsem)) (asl,w);;

let X24_IVAL_IWORD_DVEC1_ABS62 = prove
 (`!n d f g.
      n <= 12 /\ abs d < &2 pow 62
      ==> ival(iword(x24_dvec1 n (d,f,g)):int64) =
          x24_dvec1 n (d,f,g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X24_IVAL_IWORD_DVEC1 THEN
  SUBGOAL_THEN `(&n:int) <= &12` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LE] THEN ASM_REWRITE_TAC[];
    CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC]);;

let X24_DVEC1_IVAL_TAC n ftm gtm =
  let ntm = mk_small_numeral n in
  let ant =
    subst [ntm,`N:num`]
      `N <= 12 /\ abs(d:int) < &2 pow 62` in
  SUBGOAL_THEN ant ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    (let ivth =
       MATCH_MP
        (ISPECL [ntm; `d:int`; ftm; gtm]
         X24_IVAL_IWORD_DVEC1_ABS62)
        (ASSUME ant) in
     REWRITE_TAC[ivth])];;

(* Source: x24_invert25519.ml:5940-5942; duplicate_low64. *)
let X24_DUP_LOW64 = prove
 (`!x:int64. word_subword (word_join x x:int128) (0,64) = x`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

(* Source: x24_invert25519.ml:6088-6146; init_scalar_word_helpers. *)
let X12_BIT_1_WORD_ISHR = prove
 (`!x:int64. bit 1 x = bit 0 (word_ishr x 1)`,
  CONV_TAC WORD_BLAST);;

let X12_VAL_WORD_AND_2_ISHR = prove
 (`!x:int64. val(word_and x (word 2)) = 0 <=> ~bit 0 (word_ishr x 1)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[ARITH_RULE `2 = 2 EXP 1`] THEN
  REWRITE_TAC[VAL_WORD_AND_POW2; GSYM X12_BIT_1_WORD_ISHR] THEN
  REWRITE_TAC[bitval] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

let X12_COND_SIMPLE = prove
 (`!d:int p.
      (((if p then d < &0 else true) <=>
        (if p then ~(d - &0 = d) else false)) <=>
       d >= &0 /\ p)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

let X24_WORDLIST_LOW20 = prove
 (`!a b c d:int64.
      bignum_of_wordlist [a;b;c;d] MOD 2 EXP 20 =
      val a MOD 2 EXP 20`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bignum_of_wordlist] THEN
  MATCH_MP_TAC MOD_EQ THEN
  EXISTS_TAC
   `2 EXP 44 *
    (val(b:int64) + 2 EXP 64 *
     (val(c:int64) + 2 EXP 64 * (val(d:int64) + 2 EXP 64 * 0)))` THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUM_RING);;

let X24_PACK_GWORD_LOW20 = prove
 (`!x:int64.
      word_or (word_and x (word 1048575))
              (word 13835058055282163712) =
      iword(&(val x MOD 2 EXP 20) - &2 pow 62)`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let X24_FLAG_IWORD_PARITY = prove
 (`!a:int.
      ~(val(word_and (iword a:int64) (word 1)) = 0) <=>
      a rem &2 = &1`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_AND_1_BITVAL; VAL_WORD_BITVAL;
              BITVAL_EQ_0; BIT_LSB_IWORD]);;

let X24_INITIAL_PACKS = prove
 (`!g:int.
      x12_fpack 0 (&1,&p_25519,g) = &1048557 - &2 pow 41 /\
      x12_gpack 0 (&1,&p_25519,g) = g rem &2 pow 20 - &2 pow 62 /\
      x12_dpack 0 (&1,&p_25519,g) = &1`,
  GEN_TAC THEN
  REWRITE_TAC[X12_FPACK; X12_GPACK; X12_DPACK; p_25519] THEN
  CONV_TAC INT_REDUCE_CONV);;

let X24_INITIAL_FWORD = prove
 (`(word 18446741874687344621:int64) =
   iword(&1048557 - &2 pow 41)`,
  CONV_TAC INT_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV);;

(* Source: x24_invert25519.ml:6303-6735; init_matrix_arithmetic. *)
let X12_MASKED_LOW_EXTRACT = prove
 (`!z:int64.
      word_ishr
       (word_shl
        (word_and z (word 18446744073172680959)) 22) 43 =
      word_shl
       (word_sxfrom 12 (word_subword z (29,13)):int64) 8`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let X12_MASKED_ISHR42 = prove
 (`!z:int64.
      word_ishr
       (word_and z (word 18446744073172680959)) 42 =
      word_ishr z 42`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

(* Arithmetic right shift as signed division.  The 21-bit coefficient bound
   is deliberately a little wider than the actual 12-divstep bound, since the
   positive-m branch below temporarily subtracts one. *)

let X12_ISHR42_BASE21 = prove
 (`!h l.
      --(&2 pow 21) <= h /\ h < &2 pow 21 /\
      &0 <= l /\ l < &2 pow 42
      ==> word_ishr (iword(&2 pow 42 * h + l):int64) 42 = iword h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_ishr] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC INT_DIV_UNIQ THEN
  EXISTS_TAC `l:int` THEN ASM_REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN
  REWRITE_TAC[INT_MUL_SYM] THEN MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_INT_ARITH_TAC);;

let X12_USHR63_NEG256 = prove
 (`!m.
      abs m <= &2 pow 12
      ==> word_ushr (iword(--(&256 * m)):int64) 63 =
          word(bitval(&0 < m))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `iword(--(&256 * m)):int64` WORD_USHR_MSB) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPEC `iword(--(&256 * m)):int64` MSB_IVAL) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `ival(iword(--(&256 * m)):int64) = --(&256 * m)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IVAL_IWORD THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_INT_ARITH_TAC;
    INT_ARITH_TAC]);;

(* SSHR #42 extracts the high coefficient.  USRA #63 adds the one-bit
   correction needed when the middle coefficient is positive. *)

let X12_PACKED_HIGH_EXTRACT = prove
 (`!l m h.
      abs m <= &2 pow 12 /\ abs h <= &2 pow 12 /\
      &0 <= l /\ l < &2 pow 29
      ==> word_add
           (word_ishr
             (iword(l - &2 pow 29 * m - &2 pow 50 * h):int64) 42)
           (word_ushr (iword(--(&256 * m)):int64) 63) =
          iword(--(&256 * h))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[X12_USHR63_NEG256] THEN
  ASM_CASES_TAC `(&0:int) < m` THENL
   [SUBGOAL_THEN
     `word_ishr
       (iword(l - &2 pow 29 * m - &2 pow 50 * h):int64) 42 =
      iword(--(&256 * h) - &1)`
    SUBST1_TAC THENL
     [MP_TAC(SPECL
       [`--(&256 * h) - &1:int`;
        `&2 pow 42 + l - &2 pow 29 * m:int`]
       X12_ISHR42_BASE21) THEN
      ANTS_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[INT_ABS_BOUNDS; INT_LT_DISCRETE]) THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC];
      ASM_REWRITE_TAC
       [BITVAL_CLAUSES; WORD_IWORD; GSYM IWORD_INT_ADD] THEN
      AP_TERM_TAC THEN INT_ARITH_TAC];
    SUBGOAL_THEN
     `word_ishr
       (iword(l - &2 pow 29 * m - &2 pow 50 * h):int64) 42 =
      iword(--(&256 * h))`
    SUBST1_TAC THENL
     [MP_TAC(SPECL
       [`--(&256 * h):int`; `l - &2 pow 29 * m:int`]
       X12_ISHR42_BASE21) THEN
      ANTS_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[INT_ABS_BOUNDS]) THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC];
      ASM_REWRITE_TAC[BITVAL_CLAUSES; WORD_ADD_0]]]);;

let X12_PACKED_HIGH_EXTRACT_ASYM = prove
 (`!l m h.
      --(&2 pow 12) < m /\ m <= &2 pow 12 /\
      --(&2 pow 12) < h /\ h <= &2 pow 12 /\
      &0 <= l /\ l < &2 pow 29
      ==> word_add
           (word_ishr
             (iword(l - &2 pow 29 * m - &2 pow 50 * h):int64) 42)
           (word_ushr (iword(--(&256 * m)):int64) 63) =
          iword(--(&256 * h))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X12_PACKED_HIGH_EXTRACT THEN
  REWRITE_TAC[INT_ABS_BOUNDS] THEN ASM_INT_ARITH_TAC);;

let X12_ISHR51_BASE = prove
 (`!h l.
      --(&2 pow 12) <= h /\ h < &2 pow 12 /\
      &0 <= l /\ l < &2 pow 51
      ==> word_ishr (iword(&2 pow 51 * h + l):int64) 51 = iword h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_ishr] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC INT_DIV_UNIQ THEN
  EXISTS_TAC `l:int` THEN ASM_REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN
  REWRITE_TAC[INT_MUL_SYM] THEN MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_INT_ARITH_TAC);;

let X12_PACKED_LOW_EXTRACT = prove
 (`!l m h.
      --(&2 pow 12) < m /\ m <= &2 pow 12 /\
      &0 <= l /\ l < &2 pow 29
      ==> (word_sxfrom 12
            (word_subword
              (iword(l - &2 pow 29 * m - &2 pow 50 * h):int64)
              (29,13)):int64) =
          iword(--m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(GENL [`x:int64`; `pos:num`]
   (ISPECL [`x:int64`; `pos:num`; `13`]
     WORD_SXFROM_SUBWORD_AS_ISHR_SHL)) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(fun th -> SIMP_TAC[th; ARITH]) THEN
  REWRITE_TAC[WORD_SHL_IWORD] THEN
  REWRITE_TAC[INT_ARITH
   `&2 pow 22 * (l - &2 pow 29 * m - &2 pow 50 * h):int =
    &2 pow 72 * --h + &2 pow 51 * --m + &2 pow 22 * l`] THEN
  REWRITE_TAC[INT_ARITH
   `&2 pow 72 * --h + x:int =
    &2 pow 64 * (&2 pow 8 * --h) + x`] THEN
  ONCE_REWRITE_TAC[GSYM IWORD_REM_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; INT_REM_MUL_ADD] THEN
  REWRITE_TAC[GSYM DIMINDEX_64; IWORD_REM_SIZE] THEN
  MATCH_MP_TAC X12_ISHR51_BASE THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let X12_UNPACK_BOUNDS = prove
 (`!d f g.
    let t = (d,f rem &2 pow 20,g rem &2 pow 20) in
    let M = divstep_mat 12 t in
    --(&2 pow 12) < M$1$1 /\ M$1$1 <= &2 pow 12 /\
    --(&2 pow 12) < M$1$2 /\ M$1$2 <= &2 pow 12 /\
    --(&2 pow 12) < M$2$1 /\ M$2$1 <= &2 pow 12 /\
    --(&2 pow 12) < M$2$2 /\ M$2$2 <= &2 pow 12 /\
    &0 <= divstep_f 12 t + &2 pow 28 /\
    divstep_f 12 t + &2 pow 28 < &2 pow 29 /\
    &0 <= divstep_g 12 t + &2 pow 28 /\
    divstep_g 12 t + &2 pow 28 < &2 pow 29`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  MP_TAC(SPECL
   [`12`; `(d:int,f rem &2 pow 20,g rem &2 pow 20)`]
   DIVSTEP_MAT_BOUNDS) THEN
  MP_TAC(SPECL
   [`(&2:int) pow 20`; `12`; `d:int`;
    `f rem &2 pow 20`; `g rem &2 pow 20`]
   DIVSTEP_F_BOUNDS) THEN
  MP_TAC(SPECL
   [`(&2:int) pow 20`; `12`; `d:int`;
    `f rem &2 pow 20`; `g rem &2 pow 20`]
   DIVSTEP_G_BOUNDS) THEN
  MP_TAC(SPECL [`f:int`; `(&2:int) pow 20`] INT_REM_POS) THEN
  MP_TAC(SPECL [`f:int`; `(&2:int) pow 20`] INT_LT_REM) THEN
  MP_TAC(SPECL [`g:int`; `(&2:int) pow 20`] INT_REM_POS) THEN
  MP_TAC(SPECL [`g:int`; `(&2:int) pow 20`] INT_LT_REM) THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let x12_fword = new_definition
 `x12_fword d f g =
    word_add (iword(x12_fpack 12 (d,f,g)):int64) (word(2 EXP 28))`;;

let x12_gword = new_definition
 `x12_gword d f g =
    word_add (iword(x12_gpack 12 (d,f,g)):int64) (word(2 EXP 28))`;;

let X12_PACKED_WORDS = prove
 (`!d f g.
    let t = (d,f rem &2 pow 20,g rem &2 pow 20) in
    let M = divstep_mat 12 t in
    x12_fword d f g =
      iword((divstep_f 12 t + &2 pow 28) -
            &2 pow 29 * M$1$1 - &2 pow 50 * M$1$2) /\
    x12_gword d f g =
      iword((divstep_g 12 t + &2 pow 28) -
            &2 pow 29 * M$2$1 - &2 pow 50 * M$2$2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[x12_fword; x12_gword; x12_fpack; x12_gpack] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_IWORD; GSYM IWORD_INT_ADD] THEN
  CONJ_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let x12_rawlo = new_definition
 `x12_rawlo (z:int64) =
    word_ishr
     (word_shl
      (word_and z (word 18446744073172680959)) 22) 43`;;

let x12_rawhi = new_definition
 `x12_rawhi (z:int64) =
    word_add
     (word_ishr
      (word_and z (word 18446744073172680959)) 42)
     (word_ushr (x12_rawlo z) 63)`;;

let X12_SHL_NEG8 = prove
 (`!m:int.
      word_shl (iword(--m):int64) 8 = iword(--(&256 * m))`,
  GEN_TAC THEN REWRITE_TAC[WORD_SHL_IWORD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let X12_RAW_MATRIX_ROWS = prove
 (`!d f g.
    let t = (d,f rem &2 pow 20,g rem &2 pow 20) in
    let M = divstep_mat 12 t in
    x12_rawlo (x12_fword d f g) = iword(--(&256 * M$1$1)) /\
    x12_rawhi (x12_fword d f g) = iword(--(&256 * M$1$2)) /\
    x12_rawlo (x12_gword d f g) = iword(--(&256 * M$2$1)) /\
    x12_rawhi (x12_gword d f g) = iword(--(&256 * M$2$2))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`d:int`; `f:int`; `g:int`] X12_UNPACK_BOUNDS) THEN
  MP_TAC(SPECL [`d:int`; `f:int`; `g:int`] X12_PACKED_WORDS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC
   [x12_rawlo; x12_rawhi;
    X12_MASKED_LOW_EXTRACT; X12_MASKED_ISHR42] THEN
  ASM_SIMP_TAC
   [X12_PACKED_LOW_EXTRACT; X12_SHL_NEG8;
    X12_PACKED_HIGH_EXTRACT_ASYM]);;

(* The vector instructions below the scalar prefix rearrange those four
   signed coefficients into four 32-bit lanes.  Keeping this layout in one
   definition makes the instruction proof independent of any informal lane
   numbering convention. *)

let X12_INSERT64_JOIN = prove
 (`!q:int128 h:int64 l:int64.
      (word_insert
        (word_insert q (0,64) l:int128)
        (64,64) h:int128) =
      (word_join h l:int128)`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST);;

let X12_JOIN_HALVES = prove
 (`!h:int64 l:int64.
      word_subword (word_join h l:int128) (0,64) = l /\
      word_subword (word_join h l:int128) (64,64) = h`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST);;

let X12_JOIN_LANES32 = prove
 (`!h:int64 l:int64.
      (word_join
       (word_subword (word_join h l:int128) (64,32):int32)
       (word_subword (word_join h l:int128) (0,32):int32):int64) =
      (word_join
       (word_subword h (0,32):int32)
       (word_subword l (0,32):int32):int64)`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST);;

let X12_ZX64_LOW = prove
 (`!x:int64.
      word_subword (word_zx x:int128) (0,64) = x`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let X12_WORD_ZX_IWORD_64_32 = prove
 (`!x:int.
      word_zx (iword x:int64):int32 =
      word_subword (iword x:int64) (0,32)`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let X12_SUBWORD_IWORD_64_32 = prove
 (`!x:int.
      word_subword (iword x:int64) (0,32) = (iword x:int32)`,
  GEN_TAC THEN REWRITE_TAC[WORD_EQ_BITS_ALT] THEN
  GEN_TAC THEN
  REWRITE_TAC[BIT_WORD_SUBWORD; BIT_IWORD; DIMINDEX_32; DIMINDEX_64;
              ADD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_CASES_TAC `&2 divides x div &2 pow i` THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let X12_JOIN4_LANES = prove
 (`!a:int32 b:int32 c:int32 d:int32.
      word_subword
       (word_join (word_join d c:int64)
                  (word_join b a:int64):int128) (0,32) = a /\
      word_subword
       (word_join (word_join d c:int64)
                  (word_join b a:int64):int128) (32,32) = b /\
      word_subword
       (word_join (word_join d c:int64)
                  (word_join b a:int64):int128) (64,32) = c /\
      word_subword
       (word_join (word_join d c:int64)
                  (word_join b a:int64):int128) (96,32) = d`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST);;

let X12_WORD_SUB_ZERO = prove
 (`!x:N word. word_sub (word 0) x = word_neg x`,
  CONV_TAC WORD_RULE);;

let x12_matrix_word = new_definition
 `x12_matrix_word k (M:int^2^2) =
    (word_join
      (word_join (iword(k * M$2$2):int32)
                 (iword(k * M$1$2):int32):int64)
      (word_join (iword(k * M$2$1):int32)
                 (iword(k * M$1$1):int32):int64):int128)`;;

let x12_raw_matrix_vector = new_definition
 `x12_raw_matrix_vector d f g =
    (word_join
      (word_join
        (word_subword (x12_rawhi (x12_gword d f g)) (0,32):int32)
        (word_subword (x12_rawhi (x12_fword d f g)) (0,32):int32):int64)
      (word_join
        (word_subword (x12_rawlo (x12_gword d f g)) (0,32):int32)
        (word_subword (x12_rawlo (x12_fword d f g)) (0,32):int32):int64)
      :int128)`;;

let x12_raw_vector = new_definition
 `x12_raw_vector (zf:int64) (zg:int64) =
    (word_join
      (word_join
        (word_subword (x12_rawhi zg) (0,32):int32)
        (word_subword (x12_rawhi zf) (0,32):int32):int64)
      (word_join
        (word_subword (x12_rawlo zg) (0,32):int32)
        (word_subword (x12_rawlo zf) (0,32):int32):int64)
      :int128)`;;

let X12_RAW_MATRIX_VECTOR = prove
 (`!d f g.
    let M = divstep_mat 12
       (d,f rem &2 pow 20,g rem &2 pow 20) in
    x12_raw_matrix_vector d f g = x12_matrix_word (-- &256) M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[x12_raw_matrix_vector; x12_matrix_word] THEN
  MP_TAC(SPECL [`d:int`; `f:int`; `g:int`] X12_RAW_MATRIX_ROWS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[X12_SUBWORD_IWORD_64_32] THEN
  REWRITE_TAC[INT_ARITH `!x:int. --(&256 * x) = (-- &256) * x`]);;

let x12_negshl32 = new_definition
 `x12_negshl32 n (w:int128) =
    (word_join
      (word_join
        (word_shl (word_neg(word_subword w (96,32):int32)) n)
        (word_shl (word_neg(word_subword w (64,32):int32)) n):int64)
      (word_join
        (word_shl (word_neg(word_subword w (32,32):int32)) n)
        (word_shl (word_neg(word_subword w (0,32):int32)) n):int64)
      :int128)`;;

let X12_NEGSHL_LANE4 = prove
 (`!x:int.
      word_shl (word_neg (iword ((-- &256) * x):int32)) 4 =
      iword (&4096 * x)`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM IWORD_INT_NEG; WORD_SHL_IWORD] THEN
  AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_RING);;

let X12_NEGSHL_LANE10 = prove
 (`!x:int.
      word_shl (word_neg (iword ((-- &256) * x):int32)) 10 =
      iword (&262144 * x)`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM IWORD_INT_NEG; WORD_SHL_IWORD] THEN
  AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_RING);;

let X12_NEGSHL_MATRIX_WORD = prove
 (`!M:int^2^2.
      x12_negshl32 4 (x12_matrix_word (-- &256) M) =
        x12_matrix_word (&4096) M /\
      x12_negshl32 10 (x12_matrix_word (-- &256) M) =
        x12_matrix_word (&262144) M`,
  GEN_TAC THEN
  REWRITE_TAC[x12_negshl32; x12_matrix_word; X12_JOIN4_LANES;
              X12_NEGSHL_LANE4; X12_NEGSHL_LANE10]);;

let X12_MASK_IDEMPOTENT = prove
 (`!z:int64.
      word_and (word_and z (word 18446744073172680959))
               (word 18446744073172680959) =
      word_and z (word 18446744073172680959)`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let X12_RAW_VECTOR_MASKED = prove
 (`!d f g.
      x12_raw_vector
       (word_and (x12_fword d f g) (word 18446744073172680959))
       (word_and (x12_gword d f g) (word 18446744073172680959)) =
      x12_raw_matrix_vector d f g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x12_raw_vector; x12_raw_matrix_vector;
              x12_rawlo; x12_rawhi; X12_MASK_IDEMPOTENT]);;

let X12_RAW_MASKED = prove
 (`(!z:int64.
       x12_rawlo
        (word_and z (word 18446744073172680959)) = x12_rawlo z) /\
   (!z:int64.
       x12_rawhi
        (word_and z (word 18446744073172680959)) = x12_rawhi z)`,
  CONJ_TAC THEN GEN_TAC THEN
  REWRITE_TAC[x12_rawlo; x12_rawhi; X12_MASK_IDEMPOTENT]);;

let X12_RAW_MATRIX_VECTOR_EXPLICIT =
  REWRITE_RULE[LET_DEF; LET_END_DEF] X12_RAW_MATRIX_VECTOR;;

let X12_RAW_VECTOR_DIRECT = prove
 (`!d f g.
      x12_raw_vector (x12_fword d f g) (x12_gword d f g) =
      x12_raw_matrix_vector d f g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x12_raw_vector; x12_raw_matrix_vector]);;

(* Source: x24_invert25519.ml:7534-7705; init_arithmetic_layout. *)
let x24_num30_limbs = new_definition
 `(x24_num30_limbs n:int list) =
   [&(n MOD 2 EXP 30);
    &((n DIV 2 EXP 30) MOD 2 EXP 30);
    &((n DIV 2 EXP 60) MOD 2 EXP 30);
    &((n DIV 2 EXP 90) MOD 2 EXP 30);
    &((n DIV 2 EXP 120) MOD 2 EXP 30);
    &((n DIV 2 EXP 150) MOD 2 EXP 30);
    &((n DIV 2 EXP 180) MOD 2 EXP 30);
    &((n DIV 2 EXP 210) MOD 2 EXP 30);
    &(n DIV 2 EXP 240)]`;;

let X24_NUM30_RADIX = prove
 (`!n. x24_radix30 (x24_num30_limbs n) = &n`,
  GEN_TAC THEN
  REWRITE_TAC[x24_num30_limbs; x24_radix30] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN
  MP_TAC(SPECL [`n:num`; `2 EXP 30`] DIVISION) THEN
  MP_TAC(SPECL [`n DIV 2 EXP 30`; `2 EXP 30`] DIVISION) THEN
  MP_TAC(SPECL [`n DIV 2 EXP 60`; `2 EXP 30`] DIVISION) THEN
  MP_TAC(SPECL [`n DIV 2 EXP 90`; `2 EXP 30`] DIVISION) THEN
  MP_TAC(SPECL [`n DIV 2 EXP 120`; `2 EXP 30`] DIVISION) THEN
  MP_TAC(SPECL [`n DIV 2 EXP 150`; `2 EXP 30`] DIVISION) THEN
  MP_TAC(SPECL [`n DIV 2 EXP 180`; `2 EXP 30`] DIVISION) THEN
  MP_TAC(SPECL [`n DIV 2 EXP 210`; `2 EXP 30`] DIVISION) THEN
  REWRITE_TAC[DIV_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REPEAT STRIP_TAC THEN ASM_ARITH_TAC);;

let X24_NUM30_DIGIT_TAC =
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[INT_OF_NUM_LE; INT_OF_NUM_LT] THEN
  BOUNDER_TAC[];;

let X24_NUM30_NORMALIZED = prove
 (`!n. n < 2 EXP 255
       ==> x24_radix30_normalized (x24_num30_limbs n)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[x24_radix30_normalized; x24_num30_limbs] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `i = 0` THENL
     [ASM_REWRITE_TAC[] THEN X24_NUM30_DIGIT_TAC;
      ASM_CASES_TAC `i = 1` THENL
       [ASM_REWRITE_TAC[] THEN X24_NUM30_DIGIT_TAC;
        ASM_CASES_TAC `i = 2` THENL
         [ASM_REWRITE_TAC[] THEN X24_NUM30_DIGIT_TAC;
          ASM_CASES_TAC `i = 3` THENL
           [ASM_REWRITE_TAC[] THEN X24_NUM30_DIGIT_TAC;
            ASM_CASES_TAC `i = 4` THENL
             [ASM_REWRITE_TAC[] THEN X24_NUM30_DIGIT_TAC;
              ASM_CASES_TAC `i = 5` THENL
               [ASM_REWRITE_TAC[] THEN X24_NUM30_DIGIT_TAC;
                ASM_CASES_TAC `i = 6` THENL
                 [ASM_REWRITE_TAC[] THEN X24_NUM30_DIGIT_TAC;
                  SUBGOAL_THEN `i = 7` SUBST1_TAC THENL
                   [ASM_ARITH_TAC; X24_NUM30_DIGIT_TAC]]]]]]]];
    ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  CONJ_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
    REWRITE_TAC[INT_OF_NUM_LE] THEN ARITH_TAC;
    REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_LT] THEN
    SIMP_TAC[RDIV_LT_EQ] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    ASM_ARITH_TAC]);;

let X24_INITIAL_DATA_INVARIANTS = prove
 (`!n.
    x24_radix30_normalized (x24_num30_limbs p_25519) /\
    x24_radix30_normalized (x24_num30_limbs (n MOD p_25519)) /\
    x24_radix30_normalized (x24_num30_limbs 0) /\
    x24_radix30_normalized (x24_num30_limbs 1) /\
    x24_bezout n
      (x24_radix30 (x24_num30_limbs p_25519))
      (x24_radix30 (x24_num30_limbs (n MOD p_25519)))
      (x24_radix30 (x24_num30_limbs 0))
      (x24_radix30 (x24_num30_limbs 1))`,
  GEN_TAC THEN
  SUBGOAL_THEN `p_25519 < 2 EXP 255` ASSUME_TAC THENL
   [REWRITE_TAC[p_25519] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `n MOD p_25519 < 2 EXP 255` ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`; `p_25519:num`] MOD_LT_EQ) THEN
    REWRITE_TAC[p_25519] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC X24_NUM30_NORMALIZED THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC X24_NUM30_NORMALIZED THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC X24_NUM30_NORMALIZED THEN ARITH_TAC;
    MATCH_MP_TAC X24_NUM30_NORMALIZED THEN ARITH_TAC;
    REWRITE_TAC[X24_NUM30_RADIX; X24_BEZOUT_INITIAL]]);;

let X24_X12_MATRIX_WORD = prove
 (`!k (M:int^2^2).
      x12_matrix_word k M =
      x24_pack4 (k * M$1$1) (k * M$2$1)
                  (k * M$1$2) (k * M$2$2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x12_matrix_word; x24_pack4]);;

(* Twelve divsteps inspect only the low twelve bits.  The scalar pack keeps
   twenty, so delta and the matrix agree with the complete reduced input. *)

let X24_INIT_DPACK12_FULL = prove
 (`!n.
      x12_dpack 12 (&1,&p_25519,&(n MOD p_25519)) =
      divstep_d 12 (&1,&p_25519,&(n MOD p_25519))`,
  GEN_TAC THEN REWRITE_TAC[x12_dpack] THEN
  MATCH_MP_TAC DIVSTEP_D_MOD THEN ARITH_TAC);;

let X24_INIT_MAT12_FULL = prove
 (`!n.
      divstep_mat 12
       (&1,&p_25519 rem &2 pow 20,
            &(n MOD p_25519) rem &2 pow 20) =
      divstep_mat 12 (&1,&p_25519,&(n MOD p_25519))`,
  GEN_TAC THEN MATCH_MP_TAC DIVSTEP_MAT_MOD THEN ARITH_TAC);;

let X24_SCALE_64_4096_MUL = prove
 (`!x:int. &64 * &4096 * x = &262144 * x`,
  GEN_TAC THEN CONV_TAC INT_RING);;

let X24_INIT_SCALAR_TO_MATRIX_LAYOUT = prove
 (`!n (st:armstate).
      read X6 st =
        iword(x12_dpack 12
          (&1,&p_25519,&(n MOD p_25519))) /\
      read Q18 st =
        x12_matrix_word (&4096)
          (divstep_mat 12
            (&1,&p_25519 rem &2 pow 20,
                 &(n MOD p_25519) rem &2 pow 20)) /\
      read Q19 st =
        x12_matrix_word (&262144)
          (divstep_mat 12
            (&1,&p_25519 rem &2 pow 20,
                 &(n MOD p_25519) rem &2 pow 20))
      ==> let M =
            divstep_mat 12 (&1,&p_25519,&(n MOD p_25519)) in
          read X6 st =
            iword(divstep_d 12
              (&1,&p_25519,&(n MOD p_25519))) /\
          x24_matrix_layout
            (&2 pow 12 * M$1$1) (&2 pow 12 * M$2$1)
            (&2 pow 12 * M$1$2) (&2 pow 12 * M$2$2) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; x24_matrix_layout] THEN
  ASM_REWRITE_TAC
   [X24_INIT_DPACK12_FULL; X24_INIT_MAT12_FULL;
    X24_X12_MATRIX_WORD] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[X24_SCALE_64_4096_MUL]);;

let x24_scaled12_boundary = new_definition
 `x24_scaled12_boundary n fl gl vl sl u r v ss d <=>
    let t = (&1,&p_25519,&(n MOD p_25519)) in
    let M = divstep_mat 12 t in
    fl = x24_num30_limbs p_25519 /\
    gl = x24_num30_limbs (n MOD p_25519) /\
    vl = x24_num30_limbs 0 /\
    sl = x24_num30_limbs 1 /\
    u = &2 pow 12 * M$1$1 /\
    r = &2 pow 12 * M$2$1 /\
    v = &2 pow 12 * M$1$2 /\
    ss = &2 pow 12 * M$2$2 /\
    d = divstep_d 12 t`;;

(* Source: x24_invert25519.ml:7735-7808; input_encoding. *)
let X24_NUM30_P25519 = prove
 (`x24_num30_limbs p_25519 =
   [&1073741805; &1073741823; &1073741823; &1073741823;
    &1073741823; &1073741823; &1073741823; &1073741823; &32767]`,
  REWRITE_TAC[x24_num30_limbs; p_25519] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV));;

let X24_NUM30_ZERO = prove
 (`x24_num30_limbs 0 = [&0;&0;&0;&0;&0;&0;&0;&0;&0]`,
  REWRITE_TAC[x24_num30_limbs] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV));;

let X24_NUM30_ONE = prove
 (`x24_num30_limbs 1 = [&1;&0;&0;&0;&0;&0;&0;&0;&0]`,
  REWRITE_TAC[x24_num30_limbs] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV));;

(* The vector unpacker cuts a canonical four-word input into consecutive
   30-bit fields.  These definitions make the connection between the bit-level
   machine operations and [x24_num30_limbs] explicit. *)

let x24_word256 = new_definition
 `x24_word256 (a:int64) (b:int64) (c:int64) (d:int64) =
    (word_join (word_join d c:int128)
               (word_join b a:int128):int256)`;;

let X24_WORD256_VALUE = prove
 (`!a b c d:int64.
      val(x24_word256 a b c d) = bignum_of_wordlist [a;b;c;d]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x24_word256; VAL_WORD_JOIN; DIMINDEX_64; DIMINDEX_128;
              bignum_of_wordlist] THEN
  MAP_EVERY MP_TAC
   [SPEC `a:int64` VAL_BOUND_64; SPEC `b:int64` VAL_BOUND_64;
    SPEC `c:int64` VAL_BOUND_64; SPEC `d:int64` VAL_BOUND_64] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `2 EXP 64 * val(d:int64) + val(c:int64) < 2 EXP 128`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `2 EXP 64 * val(b:int64) + val(a:int64) < 2 EXP 128`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `2 EXP 128 * (2 EXP 64 * val(d:int64) + val(c:int64)) +
    (2 EXP 64 * val(b:int64) + val(a:int64)) < 2 EXP 256`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT; DIMINDEX_256] THEN CONV_TAC NUM_RING);;

let x24_word30_limbs_i = new_definition
 `(x24_word30_limbs_i (a:int64) (b:int64)
     (c:int64) (d:int64):int list) =
   [ &(val(word_subword (x24_word256 a b c d) (0,30):int32));
     &(val(word_subword (x24_word256 a b c d) (30,30):int32));
     &(val(word_subword (x24_word256 a b c d) (60,30):int32));
     &(val(word_subword (x24_word256 a b c d) (90,30):int32));
     &(val(word_subword (x24_word256 a b c d) (120,30):int32));
     &(val(word_subword (x24_word256 a b c d) (150,30):int32));
     &(val(word_subword (x24_word256 a b c d) (180,30):int32));
     &(val(word_subword (x24_word256 a b c d) (210,30):int32));
     &(val(word_subword (x24_word256 a b c d) (240,30):int32)) ]`;;

let X24_WORD30_LIMBS_NUM = prove
 (`!a b c d:int64.
      x24_word30_limbs_i a b c d =
      x24_num30_limbs (bignum_of_wordlist [a;b;c;d])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x24_word30_limbs_i; x24_num30_limbs;
              GSYM X24_WORD256_VALUE; VAL_WORD_SUBWORD;
              DIMINDEX_32] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[DIV_1; CONS_11] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x24_word256 a b c d:int256` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_256] THEN ARITH_TAC);;

(* Source: x24_invert25519.ml:8440-9962; pipeline_arithmetic. *)
let X24_MONT_DIGIT_BOUNDS = prove
 (`!a b l r.
      --(((&2:int) pow 23)) <= x24_mont_digit a b l r /\
      x24_mont_digit a b l r < ((&2:int) pow 23)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x24_mont_digit] THEN
  MP_TAC(SPECL
   [`(a * EL 0 l + b * EL 0 r) * &7064091 + ((&2:int) pow 23)`;
    `((&2:int) pow 24)`] INT_DIVISION) THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let X24_DOT_LOW_BOUND = prove
 (`!a b x y:int.
      abs a + abs b <= (&2:int) pow 24 /\
      &0 <= x /\ x < &2 pow 30 /\
      &0 <= y /\ y < &2 pow 30
      ==> abs(a * x + b * y) < &2 pow 54`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(x:int) = x` ASSUME_TAC THENL
   [REWRITE_TAC[INT_ABS_REFL] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(y:int) = y` ASSUME_TAC THENL
   [REWRITE_TAC[INT_ABS_REFL] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a*x:int`; `b*y:int`] INT_ABS_TRIANGLE) THEN
  ASM_REWRITE_TAC[INT_ABS_MUL] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `abs a * x <= abs a * (((&2:int) pow 30) - &1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INT_LE_LMUL THEN REWRITE_TAC[INT_ABS_POS] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs b * y <= abs b * (((&2:int) pow 30) - &1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INT_LE_LMUL THEN REWRITE_TAC[INT_ABS_POS] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(abs a + abs b) * (((&2:int) pow 30) - &1) <=
    ((&2:int) pow 24) * (((&2:int) pow 30) - &1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INT_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((&2:int) pow 24) * (((&2:int) pow 30) - &1) <
    (&2:int) pow 54`
  ASSUME_TAC THENL
   [CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(INT_RING
   `(abs a + abs b) * (((&2:int) pow 30) - &1) =
    abs a * (((&2:int) pow 30) - &1) +
    abs b * (((&2:int) pow 30) - &1)`) THEN
  ASM_INT_ARITH_TAC);;

let X24_DOT_TOP_BOUND = prove
 (`!a b x y:int.
      abs a + abs b <= (&2:int) pow 24 /\
      --((&2:int) pow 31) <= x /\ x < (&2:int) pow 31 /\
      --((&2:int) pow 31) <= y /\ y < (&2:int) pow 31
      ==> abs(a * x + b * y) <= (&2:int) pow 55`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(x:int) <= (&2:int) pow 31` ASSUME_TAC THENL
   [REWRITE_TAC[INT_ABS_BOUNDS] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(y:int) <= (&2:int) pow 31` ASSUME_TAC THENL
   [REWRITE_TAC[INT_ABS_BOUNDS] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`a*x:int`; `b*y:int`] INT_ABS_TRIANGLE) THEN
  REWRITE_TAC[INT_ABS_MUL] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `abs a * abs x <= abs a * ((&2:int) pow 31)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[INT_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs b * abs y <= abs b * ((&2:int) pow 31)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[INT_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(abs a + abs b) * ((&2:int) pow 31) <=
    ((&2:int) pow 24) * ((&2:int) pow 31)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INT_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((&2:int) pow 24) * ((&2:int) pow 31) = (&2:int) pow 55`
  ASSUME_TAC THENL
   [CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(INT_RING
   `(abs a + abs b) * ((&2:int) pow 31) =
    abs a * ((&2:int) pow 31) + abs b * ((&2:int) pow 31)`) THEN
  ASM_INT_ARITH_TAC);;

let X24_BOTTOM_CARRY_BOUND = prove
 (`!a b x y m:int.
      abs a + abs b <= (&2:int) pow 24 /\
      &0 <= x /\ x < &2 pow 30 /\
      &0 <= y /\ y < &2 pow 30 /\
      --((&2:int) pow 23) <= m /\ m < (&2:int) pow 23
      ==> --((&2:int) pow 31) <=
          (a*x + b*y - &19*m) div ((&2:int) pow 24) /\
          (a*x + b*y - &19*m) div ((&2:int) pow 24) <
          (&2:int) pow 31`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `x:int`; `y:int`]
    X24_DOT_LOW_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[INT_LE_DIV_EQ; INT_DIV_LT_EQ] THEN
  CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let X24_STAGE_CARRY_BOUND = prove
 (`!a b x y c:int.
      abs a + abs b <= (&2:int) pow 24 /\
      &0 <= x /\ x < &2 pow 30 /\
      &0 <= y /\ y < &2 pow 30 /\
      --((&2:int) pow 31) <= c /\ c < (&2:int) pow 31
      ==> (--((&2:int) pow 63) <= c + &64 * (a*x + b*y) /\
           c + &64 * (a*x + b*y) < (&2:int) pow 63) /\
          --((&2:int) pow 31) <=
            (c + &64 * (a*x + b*y)) div ((&2:int) pow 30) /\
          (c + &64 * (a*x + b*y)) div ((&2:int) pow 30) <
            (&2:int) pow 31`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `x:int`; `y:int`]
    X24_DOT_LOW_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_INT_ARITH_TAC;
    ASM_INT_ARITH_TAC;
    ASM_SIMP_TAC[INT_LE_DIV_EQ] THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
    ASM_SIMP_TAC[INT_DIV_LT_EQ] THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC]);;

let X24_TOP_STAGE_BOUND = prove
 (`!a b x y c m:int.
      abs a + abs b <= (&2:int) pow 24 /\
      --((&2:int) pow 31) <= x /\ x < (&2:int) pow 31 /\
      --((&2:int) pow 31) <= y /\ y < (&2:int) pow 31 /\
      --((&2:int) pow 31) <= c /\ c < (&2:int) pow 31 /\
      --((&2:int) pow 23) <= m /\ m < (&2:int) pow 23
      ==> --((&2:int) pow 63) <=
          c + &64 * (a*x + b*y) + ((&2:int) pow 21) * m /\
          c + &64 * (a*x + b*y) + ((&2:int) pow 21) * m <
          (&2:int) pow 63`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `x:int`; `y:int`]
    X24_DOT_TOP_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let X24_NORMALIZED_I32 = prove
 (`!l i.
      x24_radix30_normalized l /\ i < 9
      ==> --((&2:int) pow 31) <= EL i l /\
          EL i l < (&2:int) pow 31`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x24_radix30_normalized] THEN
  STRIP_TAC THEN ASM_CASES_TAC `i < 8` THENL
   [FIRST_X_ASSUM
     (fun th -> if is_forall(concl th)
                then MP_TAC(SPEC `i:num` th)
                else failwith "not forall") THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN INT_ARITH_TAC;
    SUBGOAL_THEN `i = 8` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]]);;

let X24_NORMALIZED_LOW = prove
 (`!l i.
      x24_radix30_normalized l /\ i < 8
      ==> &0 <= EL i l /\ EL i l < (&2:int) pow 30`,
  REWRITE_TAC[x24_radix30_normalized] THEN MESON_TAC[]);;

let X24_COEFF_I32 = prove
 (`!a b:int.
      abs a + abs b <= (&2:int) pow 24
      ==> x24_i32 a /\ x24_i32 b /\
          x24_i32 (&64 * a) /\ x24_i32 (&64 * b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x24_i32] THEN
  MP_TAC(SPEC `a:int` INT_ABS_POS) THEN
  MP_TAC(SPEC `b:int` INT_ABS_POS) THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN ASM_INT_ARITH_TAC);;

let X24_ROW_BOTTOM_I64 = prove
 (`!a b m l r.
      x24_radix30_normalized l /\
      x24_radix30_normalized r /\
      abs a + abs b <= (&2:int) pow 24 /\
      --((&2:int) pow 23) <= m /\ m < (&2:int) pow 23
      ==> x24_i64 (a * EL 0 l + b * EL 0 r) /\
          x24_i64 (a * EL 0 l + b * EL 0 r - &19 * m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x24_radix30_normalized] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM
   (fun th -> if is_forall(concl th)
              then MP_TAC(SPEC `0:num` th)
              else failwith "not forall") THEN
  FIRST_X_ASSUM
   (fun th -> if is_forall(concl th)
              then MP_TAC(SPEC `0:num` th)
              else failwith "not forall") THEN
  REWRITE_TAC[ARITH] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `EL 0 l:int`; `EL 0 r:int`]
    X24_DOT_LOW_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[x24_i64] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN ASM_INT_ARITH_TAC);;

let X24_ROW_CARRY0_I32 = prove
 (`!a b m l r.
      x24_radix30_normalized l /\
      x24_radix30_normalized r /\
      abs a + abs b <= (&2:int) pow 24 /\
      --((&2:int) pow 23) <= m /\ m < (&2:int) pow 23
      ==> x24_i32 (x24_row_carry a b m l r 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x24_i32; x24_row_carry] THEN
  MATCH_MP_TAC X24_BOTTOM_CARRY_BOUND THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ASSUME `x24_radix30_normalized (l:int list)`) THEN
  MP_TAC(ASSUME `x24_radix30_normalized (r:int list)`) THEN
  REWRITE_TAC[x24_radix30_normalized] THEN
  MESON_TAC[ARITH_RULE `0 < 8`]);;

let X24_ROW_STAGE_LOW_SAFE = prove
 (`!a b m l r i.
      x24_radix30_normalized l /\
      x24_radix30_normalized r /\
      abs a + abs b <= (&2:int) pow 24 /\
      i < 7 /\
      x24_i32 (x24_row_carry a b m l r i)
      ==> x24_i64
           (x24_row_stage a b m l r
             (x24_row_carry a b m l r i) (SUC i)) /\
          x24_i32 (x24_row_carry a b m l r (SUC i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:int list`; `SUC i`] X24_NORMALIZED_LOW) THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 7 ==> SUC i < 8`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:int list`; `SUC i`] X24_NORMALIZED_LOW) THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 7 ==> SUC i < 8`] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `EL (SUC i) l:int`; `EL (SUC i) r:int`;
    `x24_row_carry a b m l r i:int`] X24_STAGE_CARRY_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM x24_i32];
    STRIP_TAC] THEN
  REWRITE_TAC[x24_i64; x24_i32; x24_row_stage; x24_row_carry] THEN
  ASM_SIMP_TAC
   [ARITH_RULE `i < 7 ==> ~(SUC i = 8)`;
    INT_ADD_LDISTRIB; INT_MUL_ASSOC; INT_ADD_RID] THEN
  ASM_INT_ARITH_TAC);;

let X24_ROW_STAGE_TOP_SAFE = prove
 (`!a b m l r.
      x24_radix30_normalized l /\
      x24_radix30_normalized r /\
      abs a + abs b <= (&2:int) pow 24 /\
      --((&2:int) pow 23) <= m /\ m < (&2:int) pow 23 /\
      x24_i32 (x24_row_carry a b m l r 7)
      ==> x24_i64
           (x24_row_stage a b m l r
             (x24_row_carry a b m l r 7) 8)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:int list`; `8`] X24_NORMALIZED_I32) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:int list`; `8`] X24_NORMALIZED_I32) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `EL 8 l:int`; `EL 8 r:int`;
    `x24_row_carry a b m l r 7:int`; `m:int`] X24_TOP_STAGE_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM x24_i32];
    STRIP_TAC] THEN
  REWRITE_TAC
   [x24_i64; x24_row_stage; ARITH; INT_ADD_LDISTRIB; INT_MUL_ASSOC] THEN
  ASM_INT_ARITH_TAC);;

let X24_ROW_ALL_STAGES_SAFE = prove
 (`!a b m l r.
      x24_radix30_normalized l /\
      x24_radix30_normalized r /\
      abs a + abs b <= (&2:int) pow 24 /\
      --((&2:int) pow 23) <= m /\ m < (&2:int) pow 23
      ==> !i. i < 8
          ==> x24_i64
               (x24_row_stage a b m l r
                 (x24_row_carry a b m l r i) (SUC i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `m:int`; `l:int list`; `r:int list`]
   X24_ROW_CARRY0_I32) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `m:int`; `l:int list`; `r:int list`; `0`]
   X24_ROW_STAGE_LOW_SAFE) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `m:int`; `l:int list`; `r:int list`; `1`]
   X24_ROW_STAGE_LOW_SAFE) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `m:int`; `l:int list`; `r:int list`; `2`]
   X24_ROW_STAGE_LOW_SAFE) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `m:int`; `l:int list`; `r:int list`; `3`]
   X24_ROW_STAGE_LOW_SAFE) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `m:int`; `l:int list`; `r:int list`; `4`]
   X24_ROW_STAGE_LOW_SAFE) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `m:int`; `l:int list`; `r:int list`; `5`]
   X24_ROW_STAGE_LOW_SAFE) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `m:int`; `l:int list`; `r:int list`; `6`]
   X24_ROW_STAGE_LOW_SAFE) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `m:int`; `l:int list`; `r:int list`]
   X24_ROW_STAGE_TOP_SAFE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[ARITH] THEN
  ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[ARITH] THEN
  ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[ARITH] THEN
  ASM_CASES_TAC `i = 3` THEN ASM_REWRITE_TAC[ARITH] THEN
  ASM_CASES_TAC `i = 4` THEN ASM_REWRITE_TAC[ARITH] THEN
  ASM_CASES_TAC `i = 5` THEN ASM_REWRITE_TAC[ARITH] THEN
  ASM_CASES_TAC `i = 6` THEN ASM_REWRITE_TAC[ARITH] THEN
  SUBGOAL_THEN `i = 7` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[ARITH]]);;

let X24_ROW_MACHINE_SAFE_FROM_NORMALIZED = prove
 (`!a b m l r.
      x24_radix30_normalized l /\
      x24_radix30_normalized r /\
      abs a + abs b <= (&2:int) pow 24 /\
      --((&2:int) pow 23) <= m /\ m < (&2:int) pow 23
      ==> x24_row_machine_safe a b m l r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`] X24_COEFF_I32) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x24_i32 (m:int)` ASSUME_TAC THENL
   [REWRITE_TAC[x24_i32] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < 9 ==> x24_i32 (EL i l) /\ x24_i32 (EL i r)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[x24_i32] THEN
    CONJ_TAC THEN MATCH_MP_TAC X24_NORMALIZED_I32 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `m:int`; `l:int list`; `r:int list`]
   X24_ROW_BOTTOM_I64) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `m:int`; `l:int list`; `r:int list`]
   X24_ROW_ALL_STAGES_SAFE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[x24_row_machine_safe] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[x24_radix30_normalized]);;

let X24_UPDATE_MACHINE_SAFE_FROM_NORMALIZED = prove
 (`!u r v ss fl gl vl sl.
      x24_radix30_normalized fl /\
      x24_radix30_normalized gl /\
      x24_radix30_normalized vl /\
      x24_radix30_normalized sl /\
      abs u + abs v <= (&2:int) pow 24 /\
      abs r + abs ss <= (&2:int) pow 24
      ==> x24_update_machine_safe u r v ss fl gl vl sl`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[x24_update_machine_safe] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC X24_ROW_MACHINE_SAFE_FROM_NORMALIZED THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
    MATCH_MP_TAC X24_ROW_MACHINE_SAFE_FROM_NORMALIZED THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
    MATCH_MP_TAC X24_ROW_MACHINE_SAFE_FROM_NORMALIZED THEN
    ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC X24_MONT_DIGIT_BOUNDS;
    MATCH_MP_TAC X24_ROW_MACHINE_SAFE_FROM_NORMALIZED THEN
    ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC X24_MONT_DIGIT_BOUNDS]);;

let X24_RADIX30_LOW8_BOUNDS = prove
 (`!l:int list.
      LENGTH l = 9 /\
      (!i. i < 8
           ==> &0 <= EL i l /\ EL i l < (&2:int) pow 30)
      ==> &0 <= x24_radix30 l - (&2:int) pow 240 * EL 8 l /\
          x24_radix30 l - (&2:int) pow 240 * EL 8 l <
          (&2:int) pow 240`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY
   (fun i ->
     MP_TAC(SPEC (mk_small_numeral i)
      (ASSUME
       `!j. j < 8
            ==> &0 <= EL j (l:int list) /\
                EL j l < (&2:int) pow 30`)) THEN
     REWRITE_TAC[ARITH] THEN STRIP_TAC)
   (0--7) THEN
  (let lth = MATCH_MP
     (fst(EQ_IMP_RULE(ISPEC `l:int list` X24_LENGTH_9)))
     (ASSUME `LENGTH (l:int list) = 9`) in
   SUBST1_TAC lth) THEN
  REWRITE_TAC[x24_radix30] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let X24_RADIX30_NORMALIZED_FROM_VALUE_BOUND = prove
 (`!l:int list.
      LENGTH l = 9 /\
      (!i. i < 8
           ==> &0 <= EL i l /\ EL i l < (&2:int) pow 30) /\
      abs(x24_radix30 l) < (&2:int) pow 270
      ==> x24_radix30_normalized l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[x24_radix30_normalized] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `l:int list` X24_RADIX30_LOW8_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_ABS_BOUNDS]) THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN ASM_INT_ARITH_TAC);;

let X24_ROW_OUTPUT_LOW_BOUNDS = prove
 (`!a b m l r i.
      i < 8
      ==> &0 <= EL i (x24_row_output a b m l r) /\
          EL i (x24_row_output a b m l r) < (&2:int) pow 30`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `i = 0` THENL
   [ASM_REWRITE_TAC[x24_row_output] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN
    MATCH_ACCEPT_TAC X24_ROW_DIGIT_BOUNDS;
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 1` THENL
   [ASM_REWRITE_TAC[x24_row_output] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN
    MATCH_ACCEPT_TAC X24_ROW_DIGIT_BOUNDS;
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 2` THENL
   [ASM_REWRITE_TAC[x24_row_output] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN
    MATCH_ACCEPT_TAC X24_ROW_DIGIT_BOUNDS;
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 3` THENL
   [ASM_REWRITE_TAC[x24_row_output] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN
    MATCH_ACCEPT_TAC X24_ROW_DIGIT_BOUNDS;
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 4` THENL
   [ASM_REWRITE_TAC[x24_row_output] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN
    MATCH_ACCEPT_TAC X24_ROW_DIGIT_BOUNDS;
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 5` THENL
   [ASM_REWRITE_TAC[x24_row_output] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN
    MATCH_ACCEPT_TAC X24_ROW_DIGIT_BOUNDS;
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 6` THENL
   [ASM_REWRITE_TAC[x24_row_output] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN
    MATCH_ACCEPT_TAC X24_ROW_DIGIT_BOUNDS;
    ALL_TAC] THEN
  SUBGOAL_THEN `i = 7` SUBST1_TAC THENL
   [ASM_ARITH_TAC;
    REWRITE_TAC[x24_row_output] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN
    MATCH_ACCEPT_TAC X24_ROW_DIGIT_BOUNDS]);;

let X24_ROW_OUTPUT_NORMALIZED_FROM_VALUE_BOUND = prove
 (`!a b m l r.
      abs(x24_radix30 (x24_row_output a b m l r)) <
      (&2:int) pow 270
      ==> x24_radix30_normalized (x24_row_output a b m l r)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC X24_RADIX30_NORMALIZED_FROM_VALUE_BOUND THEN
  ASM_REWRITE_TAC[X24_ROW_OUTPUT_LENGTH; X24_ROW_OUTPUT_LOW_BOUNDS]);;

let X24_ABS_MUL_LT_BOUND = prove
 (`!a x B:int.
      abs x < B ==> abs a * abs x <= abs a * (B - &1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_LE_LMUL THEN
  REWRITE_TAC[INT_ABS_POS] THEN ASM_INT_ARITH_TAC);;

let X24_ABS_LINEAR_COMB_BOUND = prove
 (`!a b x y B:int.
      &0 < B /\
      abs a + abs b <= (&2:int) pow 24 /\
      abs x < B /\ abs y < B
      ==> abs(a * x + b * y) < (&2:int) pow 24 * B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `x:int`; `B:int`] X24_ABS_MUL_LT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`b:int`; `y:int`; `B:int`] X24_ABS_MUL_LT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(abs a + abs b) * (B - &1) <=
    (&2:int) pow 24 * (B - &1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INT_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`a*x:int`; `b*y:int`] INT_ABS_TRIANGLE) THEN
  REWRITE_TAC[INT_ABS_MUL] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_ADD_RDISTRIB]) THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN ASM_INT_ARITH_TAC);;

let X24_PM_BOUND = prove
 (`!m:int.
      --((&2:int) pow 23) <= m /\ m < (&2:int) pow 23
      ==> abs(&p_25519 * m) < (&2:int) pow 278`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_ABS_MUL; INT_ABS_NUM; p_25519] THEN
  REWRITE_TAC[INT_ABS_BOUNDS] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN ASM_INT_ARITH_TAC);;

let X24_ROW_OUTPUT_VALUE_BOUND = prove
 (`!k a b m l r.
      LENGTH l = 9 /\ LENGTH r = 9 /\
      (a * EL 0 l + b * EL 0 r - &19 * m) rem
        (&2:int) pow 24 = &0 /\
      abs a + abs b <= (&2:int) pow 24 /\
      abs(x24_radix30 l) < &(k + 1) * (&2:int) pow 256 /\
      abs(x24_radix30 r) < &(k + 1) * (&2:int) pow 256 /\
      --((&2:int) pow 23) <= m /\ m < (&2:int) pow 23
      ==> abs(x24_radix30 (x24_row_output a b m l r)) <
          &(k + 2) * (&2:int) pow 256`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(&0:int) < &(k + 1) * (&2:int) pow 256`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(&1:int) <= &(k + 1)` ASSUME_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_LE] THEN ARITH_TAC;
      CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
      ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `x24_radix30 l:int`; `x24_radix30 r:int`;
    `&(k + 1) * (&2:int) pow 256`] X24_ABS_LINEAR_COMB_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `m:int` X24_PM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`a * x24_radix30 l + b * x24_radix30 r:int`;
    `&p_25519 * m:int`] INT_ABS_TRIANGLE) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `m:int`; `l:int list`; `r:int list`]
   X24_ROW_OUTPUT_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(AP_TERM `abs:int->int`
   (ASSUME
    `(&2:int) pow 24 * x24_radix30 (x24_row_output a b m l r) =
     a * x24_radix30 l + b * x24_radix30 r + &p_25519 * m`)) THEN
  REWRITE_TAC[INT_ABS_MUL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&(k + 2):int) = &(k + 1) + &1` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN ASM_INT_ARITH_TAC);;

let x24_value_bound = new_definition
 `x24_value_bound k fl gl vl sl <=>
    abs(x24_radix30 fl) < &(k + 1) * (&2:int) pow 256 /\
    abs(x24_radix30 gl) < &(k + 1) * (&2:int) pow 256 /\
    abs(x24_radix30 vl) < &(k + 1) * (&2:int) pow 256 /\
    abs(x24_radix30 sl) < &(k + 1) * (&2:int) pow 256`;;

let X24_BATCH_VALUE_BOUND_LT_270 = prove
 (`!k. k < 25
       ==> &(k + 2) * (&2:int) pow 256 < (&2:int) pow 270`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW; INT_OF_NUM_LT] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN ASM_ARITH_TAC);;

let X24_UPDATE_OUTPUT_VALUE_BOUND = prove
 (`!k u r v ss fl gl vl sl.
      x24_radix30_normalized fl /\
      x24_radix30_normalized gl /\
      x24_radix30_normalized vl /\
      x24_radix30_normalized sl /\
      x24_value_bound k fl gl vl sl /\
      abs u + abs v <= (&2:int) pow 24 /\
      abs r + abs ss <= (&2:int) pow 24 /\
      (u * EL 0 fl + v * EL 0 gl) rem (&2:int) pow 24 = &0 /\
      (r * EL 0 fl + ss * EL 0 gl) rem (&2:int) pow 24 = &0
      ==> x24_value_bound (k + 1)
           (x24_row_output u v (&0) fl gl)
           (x24_row_output r ss (&0) fl gl)
           (x24_row_output u v
             (x24_mont_digit u v vl sl) vl sl)
           (x24_row_output r ss
             (x24_mont_digit r ss vl sl) vl sl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `x24_value_bound k (fl:int list) gl vl sl`) THEN
  REWRITE_TAC[x24_value_bound] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `x24_radix30_normalized (fl:int list)`) THEN
  REWRITE_TAC[x24_radix30_normalized] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `x24_radix30_normalized (gl:int list)`) THEN
  REWRITE_TAC[x24_radix30_normalized] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `x24_radix30_normalized (vl:int list)`) THEN
  REWRITE_TAC[x24_radix30_normalized] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `x24_radix30_normalized (sl:int list)`) THEN
  REWRITE_TAC[x24_radix30_normalized] THEN STRIP_TAC THEN
  REWRITE_TAC[x24_value_bound] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `(k + 1) + 1 = k + 2`] THEN
    MATCH_MP_TAC X24_ROW_OUTPUT_VALUE_BOUND THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO; INT_SUB_RZERO] THEN
    CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[ARITH_RULE `(k + 1) + 1 = k + 2`] THEN
    MATCH_MP_TAC X24_ROW_OUTPUT_VALUE_BOUND THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO; INT_SUB_RZERO] THEN
    CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[ARITH_RULE `(k + 1) + 1 = k + 2`] THEN
    MATCH_MP_TAC X24_ROW_OUTPUT_VALUE_BOUND THEN
    ASM_REWRITE_TAC[X24_MONT_DIGIT_CANCELS] THEN
    MATCH_ACCEPT_TAC X24_MONT_DIGIT_BOUNDS;
    REWRITE_TAC[ARITH_RULE `(k + 1) + 1 = k + 2`] THEN
    MATCH_MP_TAC X24_ROW_OUTPUT_VALUE_BOUND THEN
    ASM_REWRITE_TAC[X24_MONT_DIGIT_CANCELS] THEN
    MATCH_ACCEPT_TAC X24_MONT_DIGIT_BOUNDS]);;

let X24_UPDATE_OUTPUT_NORMALIZED = prove
 (`!k u r v ss fl gl vl sl.
      k < 25 /\
      x24_radix30_normalized fl /\
      x24_radix30_normalized gl /\
      x24_radix30_normalized vl /\
      x24_radix30_normalized sl /\
      x24_value_bound k fl gl vl sl /\
      abs u + abs v <= (&2:int) pow 24 /\
      abs r + abs ss <= (&2:int) pow 24 /\
      (u * EL 0 fl + v * EL 0 gl) rem (&2:int) pow 24 = &0 /\
      (r * EL 0 fl + ss * EL 0 gl) rem (&2:int) pow 24 = &0
      ==> x24_radix30_normalized
           (x24_row_output u v (&0) fl gl) /\
          x24_radix30_normalized
           (x24_row_output r ss (&0) fl gl) /\
          x24_radix30_normalized
           (x24_row_output u v
             (x24_mont_digit u v vl sl) vl sl) /\
          x24_radix30_normalized
           (x24_row_output r ss
             (x24_mont_digit r ss vl sl) vl sl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:num`; `u:int`; `r:int`; `v:int`; `ss:int`;
    `fl:int list`; `gl:int list`; `vl:int list`; `sl:int list`]
   X24_UPDATE_OUTPUT_VALUE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `k:num` X24_BATCH_VALUE_BOUND_LT_270) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ASSUME
   `x24_value_bound (k + 1)
     (x24_row_output u v (&0) fl gl)
     (x24_row_output r ss (&0) fl gl)
     (x24_row_output u v (x24_mont_digit u v vl sl) vl sl)
     (x24_row_output r ss (x24_mont_digit r ss vl sl) vl sl)`) THEN
  REWRITE_TAC[x24_value_bound] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&((k + 1) + 1):int) = &(k + 2)` ASSUME_TAC THENL
   [AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  MATCH_MP_TAC X24_ROW_OUTPUT_NORMALIZED_FROM_VALUE_BOUND THEN
  ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Exact low-word and arithmetic interfaces for one 24-divstep update.       *)
(* ------------------------------------------------------------------------- *)

let X24_RADIX30_CONS_REM24 = prove
 (`!h t.
      x24_radix30 (CONS h t) rem (&2:int) pow 24 =
      h rem (&2:int) pow 24`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x24_radix30; INT_REM_EQ] THEN
  INTEGER_TAC);;

let X24_RADIX30_REM24_EL0 = prove
 (`!l.
      LENGTH l = 9
      ==> x24_radix30 l rem (&2:int) pow 24 =
          EL 0 l rem (&2:int) pow 24`,
  GEN_TAC THEN DISCH_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `h:int`
    (X_CHOOSE_THEN `t:int list` SUBST_ALL_TAC))
   (ISPEC `l:int list` list_CASES) THENL
   [UNDISCH_TAC `LENGTH ([]:int list) = 9` THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    REWRITE_TAC[X24_RADIX30_CONS_REM24; EL; HD]]);;

let X24_ROW_OUTPUT_REM24_DIGIT0 = prove
 (`!a b m l r.
      x24_radix30 (x24_row_output a b m l r) rem (&2:int) pow 24 =
      x24_row_digit a b m l r 0 rem (&2:int) pow 24`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x24_row_output; X24_RADIX30_CONS_REM24]);;

let X24_EXACT_ROW_OUTPUT_EQ = prove
 (`!a b l r z.
      LENGTH l = 9 /\ LENGTH r = 9 /\
      (a * EL 0 l + b * EL 0 r) rem (&2:int) pow 24 = &0 /\
      a * x24_radix30 l + b * x24_radix30 r =
        (&2:int) pow 24 * z
      ==> x24_radix30 (x24_row_output a b (&0) l r) = z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `l:int list`; `r:int list`]
   X24_EXACT_ROW_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN INT_ARITH_TAC);;

let X24_UPDATE_OUTPUT_REL = prove
 (`!u r v ss fl gl vl sl.
      LENGTH fl = 9 /\ LENGTH gl = 9 /\
      LENGTH vl = 9 /\ LENGTH sl = 9 /\
      (u * EL 0 fl + v * EL 0 gl) rem (&2:int) pow 24 = &0 /\
      (r * EL 0 fl + ss * EL 0 gl) rem (&2:int) pow 24 = &0
      ==> x24_update_rel 24 u r v ss
           (x24_radix30 fl) (x24_radix30 gl)
           (x24_radix30 vl) (x24_radix30 sl)
           (x24_radix30 (x24_row_output u v (&0) fl gl))
           (x24_radix30 (x24_row_output r ss (&0) fl gl))
           (x24_radix30
             (x24_row_output u v
               (x24_mont_digit u v vl sl) vl sl))
           (x24_radix30
             (x24_row_output r ss
               (x24_mont_digit r ss vl sl) vl sl))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[x24_update_rel] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC X24_EXACT_ROW_VALUE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC X24_EXACT_ROW_VALUE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC X24_MONT_ROW_CONGRUENCE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC X24_MONT_ROW_CONGRUENCE THEN ASM_REWRITE_TAC[]]);;

let X24_UPDATE_OUTPUT_INVARIANTS = prove
 (`!n k u r v ss fl gl vl sl.
      k < 25 /\
      x24_radix30_normalized fl /\
      x24_radix30_normalized gl /\
      x24_radix30_normalized vl /\
      x24_radix30_normalized sl /\
      x24_value_bound k fl gl vl sl /\
      x24_bezout n
        (x24_radix30 fl) (x24_radix30 gl)
        (x24_radix30 vl) (x24_radix30 sl) /\
      abs u + abs v <= (&2:int) pow 24 /\
      abs r + abs ss <= (&2:int) pow 24 /\
      (u * EL 0 fl + v * EL 0 gl) rem (&2:int) pow 24 = &0 /\
      (r * EL 0 fl + ss * EL 0 gl) rem (&2:int) pow 24 = &0
      ==> let fl' = x24_row_output u v (&0) fl gl in
          let gl' = x24_row_output r ss (&0) fl gl in
          let vl' = x24_row_output u v
                      (x24_mont_digit u v vl sl) vl sl in
          let sl' = x24_row_output r ss
                      (x24_mont_digit r ss vl sl) vl sl in
          x24_radix30_normalized fl' /\
          x24_radix30_normalized gl' /\
          x24_radix30_normalized vl' /\
          x24_radix30_normalized sl' /\
          x24_value_bound (k + 1) fl' gl' vl' sl' /\
          x24_bezout n
            (x24_radix30 fl') (x24_radix30 gl')
            (x24_radix30 vl') (x24_radix30 sl')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  MP_TAC(SPECL
   [`k:num`; `u:int`; `r:int`; `v:int`; `ss:int`;
    `fl:int list`; `gl:int list`; `vl:int list`; `sl:int list`]
   X24_UPDATE_OUTPUT_NORMALIZED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:num`; `u:int`; `r:int`; `v:int`; `ss:int`;
    `fl:int list`; `gl:int list`; `vl:int list`; `sl:int list`]
   X24_UPDATE_OUTPUT_VALUE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `x24_update_rel 24 u r v ss
     (x24_radix30 fl) (x24_radix30 gl)
     (x24_radix30 vl) (x24_radix30 sl)
     (x24_radix30 (x24_row_output u v (&0) fl gl))
     (x24_radix30 (x24_row_output r ss (&0) fl gl))
     (x24_radix30
       (x24_row_output u v (x24_mont_digit u v vl sl) vl sl))
     (x24_radix30
       (x24_row_output r ss (x24_mont_digit r ss vl sl) vl sl))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC X24_UPDATE_OUTPUT_REL THEN
    ASM_MESON_TAC[x24_radix30_normalized];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC(SPECL
     [`n:num`; `24`; `u:int`; `r:int`; `v:int`; `ss:int`;
      `x24_radix30 fl:int`; `x24_radix30 gl:int`;
      `x24_radix30 vl:int`; `x24_radix30 sl:int`;
      `x24_radix30 (x24_row_output u v (&0) fl gl):int`;
      `x24_radix30 (x24_row_output r ss (&0) fl gl):int`;
      `x24_radix30
        (x24_row_output u v
          (x24_mont_digit u v vl sl) vl sl):int`;
      `x24_radix30
        (x24_row_output r ss
          (x24_mont_digit r ss vl sl) vl sl):int`]
     X24_UPDATE_PRESERVES_BEZOUT) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Divstep matrix bounds and exact connection to the global divstep stream.  *)
(* ------------------------------------------------------------------------- *)

let X24_DIVSTEP_MAT24_ROW_BOUNDS = prove
 (`!t:int#int#int.
      abs((divstep_mat 24 t)$1$1) +
      abs((divstep_mat 24 t)$1$2) <= (&2:int) pow 24 /\
      abs((divstep_mat 24 t)$2$1) +
      abs((divstep_mat 24 t)$2$2) <= (&2:int) pow 24`,
  MESON_TAC[DIVSTEP_MAT_ABS_BOUNDS]);;

let X24_DIVSTEP_MAT12_SCALED_ROW_BOUNDS = prove
 (`!t:int#int#int.
      abs(((&2:int) pow 12) * (divstep_mat 12 t)$1$1) +
      abs(((&2:int) pow 12) * (divstep_mat 12 t)$1$2) <=
        (&2:int) pow 24 /\
      abs(((&2:int) pow 12) * (divstep_mat 12 t)$2$1) +
      abs(((&2:int) pow 12) * (divstep_mat 12 t)$2$2) <=
        (&2:int) pow 24`,
  GEN_TAC THEN
  MP_TAC(SPECL [`12`; `t:int#int#int`] DIVSTEP_MAT_ABS_BOUNDS) THEN
  REWRITE_TAC[INT_ABS_MUL; INT_ABS_NUM] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN INT_ARITH_TAC);;

let X24_DIVSTEP_BATCH_ROWS = prove
 (`!n b t:int#int#int.
      divstep_f n t rem (&2:int) = &1
      ==> let q = (divstep_d n t,divstep_f n t,divstep_g n t) in
          let M = divstep_mat b q in
          M$1$1 * divstep_f n t + M$1$2 * divstep_g n t =
            (&2:int) pow b * divstep_f (b + n) t /\
          M$2$1 * divstep_f n t + M$2$2 * divstep_g n t =
            (&2:int) pow b * divstep_g (b + n) t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  MP_TAC(SPECL
   [`divstep_d n (t:int#int#int):int`;
    `divstep_f n (t:int#int#int):int`;
    `divstep_g n (t:int#int#int):int`; `b:num`]
   X24_DIVSTEP_MATRIX_ROWS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th)) THEN
  ASM_REWRITE_TAC[DIVSTEP_DFG_ADD]);;

let X24_GLOBAL_F_ODD = prove
 (`!n k.
      divstep_f k (&1,&p_25519,&(n MOD p_25519)) rem (&2:int) = &1`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC DIVSTEP_F_ODD THEN
  REWRITE_TAC[p_25519] THEN CONV_TAC INT_REDUCE_CONV);;

let X24_LINEAR_REM24_EL0 = prove
 (`!a b l r.
      LENGTH l = 9 /\ LENGTH r = 9
      ==> (a * x24_radix30 l + b * x24_radix30 r) rem
            (&2:int) pow 24 =
          (a * EL 0 l + b * EL 0 r) rem (&2:int) pow 24`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `l:int list` X24_RADIX30_REM24_EL0) THEN
  MP_TAC(ISPEC `r:int list` X24_RADIX30_REM24_EL0) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[INT_REM_EQ] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(x:int == x') (mod m) /\ (y:int == y') (mod m)
    ==> (a * x + b * y == a * x' + b * y') (mod m)`) THEN
  ASM_REWRITE_TAC[]);;

let X24_EXACT_ROW_CANCELS = prove
 (`!a b l r z.
      LENGTH l = 9 /\ LENGTH r = 9 /\
      a * x24_radix30 l + b * x24_radix30 r =
        (&2:int) pow 24 * z
      ==> (a * EL 0 l + b * EL 0 r) rem (&2:int) pow 24 = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `l:int list`; `r:int list`]
   X24_LINEAR_REM24_EL0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ONCE_REWRITE_TAC[GSYM th]) THEN
  ASM_REWRITE_TAC[INT_REM_MUL]);;

let X24_GLOBAL_BATCH_FG = prove
 (`!n k fl gl.
      LENGTH fl = 9 /\ LENGTH gl = 9 /\
      x24_radix30 fl =
        divstep_f k (&1,&p_25519,&(n MOD p_25519)) /\
      x24_radix30 gl =
        divstep_g k (&1,&p_25519,&(n MOD p_25519))
      ==> let q =
            (divstep_d k (&1,&p_25519,&(n MOD p_25519)),
             divstep_f k (&1,&p_25519,&(n MOD p_25519)),
             divstep_g k (&1,&p_25519,&(n MOD p_25519))) in
          let M = divstep_mat 24 q in
          (M$1$1 * EL 0 fl + M$1$2 * EL 0 gl) rem
            (&2:int) pow 24 = &0 /\
          (M$2$1 * EL 0 fl + M$2$2 * EL 0 gl) rem
            (&2:int) pow 24 = &0 /\
          x24_radix30
            (x24_row_output (M$1$1) (M$1$2) (&0) fl gl) =
          divstep_f (24 + k) (&1,&p_25519,&(n MOD p_25519)) /\
          x24_radix30
            (x24_row_output (M$2$1) (M$2$2) (&0) fl gl) =
          divstep_g (24 + k) (&1,&p_25519,&(n MOD p_25519))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LET_TAC THEN LET_TAC THEN
  MP_TAC(SPECL
   [`k:num`; `24`;
    `(&1,&p_25519,&(n MOD p_25519)):int#int#int`]
   X24_DIVSTEP_BATCH_ROWS) THEN
  ASM_REWRITE_TAC[X24_GLOBAL_F_ODD] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th)) THEN
  SUBGOAL_THEN
   `(((M:int^2^2)$1$1) * EL 0 fl +
      ((M:int^2^2)$1$2) * EL 0 gl) rem
     (&2:int) pow 24 = &0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC X24_EXACT_ROW_CANCELS THEN
    EXISTS_TAC
     `divstep_f (24 + k) (&1,&p_25519,&(n MOD p_25519))` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(((M:int^2^2)$2$1) * EL 0 fl +
      ((M:int^2^2)$2$2) * EL 0 gl) rem
     (&2:int) pow 24 = &0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC X24_EXACT_ROW_CANCELS THEN
    EXISTS_TAC
     `divstep_g (24 + k) (&1,&p_25519,&(n MOD p_25519))` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC X24_EXACT_ROW_OUTPUT_EQ THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let X24_NEXT_MATRIX_FROM_OUTPUT = prove
 (`!d a b c e l r.
      x24_mat2 12
       (d,
        x24_row_digit a b (&0) l r 0,
        x24_row_digit c e (&0) l r 0) =
      divstep_mat 24
       (d,
        x24_radix30 (x24_row_output a b (&0) l r),
        x24_radix30 (x24_row_output c e (&0) l r))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC
   [X24_MAT2_FINAL_EXPANDED; GSYM X24_ROW_OUTPUT_REM24_DIGIT0] THEN
  MATCH_MP_TAC DIVSTEP_MAT_MOD THEN ARITH_TAC);;

let X24_NEXT_D_FROM_OUTPUT = prove
 (`!d a b c e l r.
      x24_dvec2 12
       (d,
        x24_row_digit a b (&0) l r 0,
        x24_row_digit c e (&0) l r 0) =
      divstep_d 24
       (d,
        x24_radix30 (x24_row_output a b (&0) l r),
        x24_radix30 (x24_row_output c e (&0) l r))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC
   [X24_DVEC2_FINAL; x24_input;
    GSYM X24_ROW_OUTPUT_REM24_DIGIT0] THEN
  MATCH_MP_TAC DIVSTEP_D_MOD THEN ARITH_TAC);;

(* If the input residue is zero, the right-hand Bezout row must stay zero.
   Congruence alone cannot express this degenerate case: when p divides n it
   places no restriction on V.  The diagonal divstep matrix and the exact
   Montgomery row update give the stronger fact needed by the final theorem. *)

let X24_PIPELINE_RADIX30_CONS_REM30 = prove
 (`!h t.
      x24_radix30 (CONS h t) rem (&2:int) pow 30 =
      h rem (&2:int) pow 30`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x24_radix30; INT_REM_EQ] THEN
  INTEGER_TAC);;

let X24_PIPELINE_RADIX30_REM30_EL0 = prove
 (`!l:int list.
      LENGTH l = 9
      ==> x24_radix30 l rem (&2:int) pow 30 =
          EL 0 l rem (&2:int) pow 30`,
  GEN_TAC THEN DISCH_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `h:int`
    (X_CHOOSE_THEN `t:int list` SUBST_ALL_TAC))
   (ISPEC `l:int list` list_CASES) THENL
   [UNDISCH_TAC `LENGTH ([]:int list) = 9` THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    REWRITE_TAC[X24_PIPELINE_RADIX30_CONS_REM30; EL; HD]]);;

let X24_PIPELINE_NORMALIZED_ZERO_EL0 = prove
 (`!l:int list.
      x24_radix30_normalized l /\ x24_radix30 l = &0
      ==> EL 0 l = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[x24_radix30_normalized]
   (ASSUME `x24_radix30_normalized (l:int list)`)) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `l:int list` X24_PIPELINE_RADIX30_REM30_EL0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `EL 0 (l:int list) rem (&2:int) pow 30 = EL 0 l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INT_REM_LT THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  ASM_INT_ARITH_TAC);;

let X24_PIPELINE_ZERO_MONT_DIGIT = prove
 (`!a l r.
      x24_radix30_normalized l /\ x24_radix30 l = &0
      ==> x24_mont_digit a (&0) l r = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `l:int list` X24_PIPELINE_NORMALIZED_ZERO_EL0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC
   [x24_mont_digit; INT_MUL_RZERO; INT_MUL_LZERO;
    INT_ADD_RID; INT_ADD_LID] THEN
  CONV_TAC INT_REDUCE_CONV);;

let X24_PIPELINE_ZERO_V_ROW = prove
 (`!a l r.
      x24_radix30_normalized l /\
      x24_radix30_normalized r /\
      x24_radix30 l = &0
      ==> x24_radix30
           (x24_row_output a (&0)
             (x24_mont_digit a (&0) l r) l r) = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `x24_mont_digit a (&0) (l:int list) r = &0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC X24_PIPELINE_ZERO_MONT_DIGIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[x24_radix30_normalized]
   (ASSUME `x24_radix30_normalized (l:int list)`)) THEN
  MP_TAC(REWRITE_RULE[x24_radix30_normalized]
   (ASSUME `x24_radix30_normalized (r:int list)`)) THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `&0:int`; `&0:int`; `l:int list`; `r:int list`]
   X24_ROW_OUTPUT_VALUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `l:int list` X24_PIPELINE_NORMALIZED_ZERO_EL0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC
     [INT_MUL_RZERO; INT_MUL_LZERO; INT_ADD_RID;
      INT_ADD_LID; INT_SUB_RZERO; INT_REM_ZERO];
    ASM_REWRITE_TAC
     [INT_MUL_RZERO; INT_MUL_LZERO; INT_ADD_RID; INT_ADD_LID] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
    INT_ARITH_TAC]);;

let X24_DIVIDES_INITIAL_MAT12_V_ZERO = prove
 (`!n.
      p_25519 divides n
      ==> (divstep_mat 12
            (&1,&p_25519,&(n MOD p_25519)))$1$2 = &0`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC DIVSTEP_MAT_DIAGONAL_1 THEN
  FIRST_X_ASSUM MP_TAC THEN
  REWRITE_TAC[DIVIDES_MOD] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES]);;

let X24_DIVIDES_PREPARED_MAT24_V_ZERO = prove
 (`!n t.
      p_25519 divides n
      ==> (divstep_mat 24
            (divstep_d t (&1,&p_25519,&(n MOD p_25519)),
             divstep_f t (&1,&p_25519,&(n MOD p_25519)),
             divstep_g t (&1,&p_25519,&(n MOD p_25519))))$1$2 = &0`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC DIVSTEP_MAT_DIAGONAL_1 THEN
  MATCH_MP_TAC DIVSTEP_G_ZERO THEN
  FIRST_X_ASSUM MP_TAC THEN
  REWRITE_TAC[DIVIDES_MOD] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Logical loop boundary.  The resident F/G/V/S trails the matrix and delta  *)
(* by one prepared 24-divstep batch.                                         *)
(* ------------------------------------------------------------------------- *)

let x24_regular_boundary = new_definition
 `x24_regular_boundary n i fl gl vl sl u r v ss d <=>
    let t = 12 + 24 * i in
    let q =
      (divstep_d t (&1,&p_25519,&(n MOD p_25519)),
       divstep_f t (&1,&p_25519,&(n MOD p_25519)),
       divstep_g t (&1,&p_25519,&(n MOD p_25519))) in
    let M = divstep_mat 24 q in
    x24_radix30 fl =
      divstep_f t (&1,&p_25519,&(n MOD p_25519)) /\
    x24_radix30 gl =
      divstep_g t (&1,&p_25519,&(n MOD p_25519)) /\
    x24_bezout n
      (x24_radix30 fl) (x24_radix30 gl)
      (x24_radix30 vl) (x24_radix30 sl) /\
    x24_radix30_normalized fl /\
    x24_radix30_normalized gl /\
    x24_radix30_normalized vl /\
    x24_radix30_normalized sl /\
    x24_value_bound (i + 1) fl gl vl sl /\
    u = M$1$1 /\ r = M$2$1 /\
    v = M$1$2 /\ ss = M$2$2 /\
    d = divstep_d (24 + t) (&1,&p_25519,&(n MOD p_25519)) /\
    (p_25519 divides n ==> x24_radix30 vl = &0)`;;

let X24_REGULAR_BOUNDARY_MACHINE_SAFE = prove
 (`!n i fl gl vl sl u r v ss d.
      x24_regular_boundary n i fl gl vl sl u r v ss d
      ==> x24_update_machine_safe u r v ss fl gl vl sl`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x24_regular_boundary; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC X24_UPDATE_MACHINE_SAFE_FROM_NORMALIZED THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC
   `(divstep_d (12 + 24 * i)
       (&1,&p_25519,&(n MOD p_25519)),
      divstep_f (12 + 24 * i)
       (&1,&p_25519,&(n MOD p_25519)),
      divstep_g (12 + 24 * i)
       (&1,&p_25519,&(n MOD p_25519))):int#int#int`
   X24_DIVSTEP_MAT24_ROW_BOUNDS) THEN
  ASM_MESON_TAC[]);;

let X24_REGULAR_BOUNDARY_D_BOUND = prove
 (`!n i fl gl vl sl u r v ss d.
      i <= 23 /\
      x24_regular_boundary n i fl gl vl sl u r v ss d
      ==> abs d < (&2:int) pow 62`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x24_regular_boundary; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`24 + (12 + 24 * i)`; `&1:int`; `&p_25519:int`;
    `&(n MOD p_25519):int`]
   DIVSTEP_D_BOUND) THEN
  SUBGOAL_THEN `24 + (12 + 24 * i) <= 588` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&(24 + (12 + 24 * i)):int) <= &588`
  ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LE] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  ASM_INT_ARITH_TAC);;

let X24_REGULAR_BOUNDARY_STEP = prove
 (`!n i fl gl vl sl u r v ss d.
      i < 23 /\
      x24_regular_boundary n i fl gl vl sl u r v ss d
      ==> let fl' = x24_row_output u v (&0) fl gl in
          let gl' = x24_row_output r ss (&0) fl gl in
          let vl' = x24_row_output u v
                      (x24_mont_digit u v vl sl) vl sl in
          let sl' = x24_row_output r ss
                      (x24_mont_digit r ss vl sl) vl sl in
          let M' =
            x24_mat2 12
             (d,
              x24_row_digit u v (&0) fl gl 0,
              x24_row_digit r ss (&0) fl gl 0) in
          let d' =
            x24_dvec2 12
             (d,
              x24_row_digit u v (&0) fl gl 0,
              x24_row_digit r ss (&0) fl gl 0) in
          x24_regular_boundary n (i + 1)
            fl' gl' vl' sl'
            (M'$1$1) (M'$2$1) (M'$1$2) (M'$2$2) d'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[x24_regular_boundary; LET_DEF; LET_END_DEF]
   (ASSUME
    `x24_regular_boundary n i fl gl vl sl u r v ss d`)) THEN
  STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[x24_radix30_normalized]
   (ASSUME `x24_radix30_normalized fl`)) THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[x24_radix30_normalized]
   (ASSUME `x24_radix30_normalized gl`)) THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[x24_radix30_normalized]
   (ASSUME `x24_radix30_normalized vl`)) THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[x24_radix30_normalized]
   (ASSUME `x24_radix30_normalized sl`)) THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `12 + 24 * i`;
    `fl:int list`; `gl:int list`]
   X24_GLOBAL_BATCH_FG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th ->
      STRIP_ASSUME_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th))] THEN
  MP_TAC(ISPEC
   `(divstep_d (12 + 24 * i)
       (&1,&p_25519,&(n MOD p_25519)),
      divstep_f (12 + 24 * i)
       (&1,&p_25519,&(n MOD p_25519)),
      divstep_g (12 + 24 * i)
       (&1,&p_25519,&(n MOD p_25519))):int#int#int`
   X24_DIVSTEP_MAT24_ROW_BOUNDS) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `i + 1`;
    `u:int`; `r:int`; `v:int`; `ss:int`;
    `fl:int list`; `gl:int list`; `vl:int list`; `sl:int list`]
   X24_UPDATE_OUTPUT_INVARIANTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN(fun th ->
      STRIP_ASSUME_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th))] THEN
  SUBGOAL_THEN
   `12 + 24 * (i + 1) = 24 + 12 + 24 * i`
  ASSUME_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `x24_mat2 12
     (d,
      x24_row_digit u v (&0) fl gl 0,
      x24_row_digit r ss (&0) fl gl 0) =
    divstep_mat 24
     (divstep_d (12 + 24 * (i + 1))
       (&1,&p_25519,&(n MOD p_25519)),
      divstep_f (12 + 24 * (i + 1))
       (&1,&p_25519,&(n MOD p_25519)),
      divstep_g (12 + 24 * (i + 1))
       (&1,&p_25519,&(n MOD p_25519)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[X24_NEXT_MATRIX_FROM_OUTPUT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x24_dvec2 12
     (d,
      x24_row_digit u v (&0) fl gl 0,
      x24_row_digit r ss (&0) fl gl 0) =
    divstep_d (24 + (12 + 24 * (i + 1)))
     (&1,&p_25519,&(n MOD p_25519))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[X24_NEXT_D_FROM_OUTPUT] THEN
    MESON_TAC[DIVSTEP_DFG_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p_25519 divides n
    ==> x24_radix30
         (x24_row_output u v (x24_mont_digit u v vl sl) vl sl) = &0`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `v:int = &0` ASSUME_TAC THENL
     [MP_TAC(SPECL
      [`n:num`; `12 + 24 * i`]
       X24_DIVIDES_PREPARED_MAT24_V_ZERO) THEN
      ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[ASSUME `v:int = &0`] THEN
      MATCH_MP_TAC X24_PIPELINE_ZERO_V_ROW THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; x24_regular_boundary] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Inlined from invert25519_x24/proof/x24_pipeline_init.ml. *)
(* ------------------------------------------------------------------------- *)
(* ========================================================================= *)
(* Arithmetic bridge from the 12-divstep initializer to the 588 loop.      *)
(* ========================================================================= *)


let X24_INITIAL_DATA_PIPELINE_INVARIANTS = prove
 (`!n.
    x24_radix30_normalized (x24_num30_limbs p_25519) /\
    x24_radix30_normalized (x24_num30_limbs (n MOD p_25519)) /\
    x24_radix30_normalized (x24_num30_limbs 0) /\
    x24_radix30_normalized (x24_num30_limbs 1) /\
    x24_value_bound 0
      (x24_num30_limbs p_25519)
      (x24_num30_limbs (n MOD p_25519))
      (x24_num30_limbs 0) (x24_num30_limbs 1) /\
    x24_bezout n
      (x24_radix30 (x24_num30_limbs p_25519))
      (x24_radix30 (x24_num30_limbs (n MOD p_25519)))
      (x24_radix30 (x24_num30_limbs 0))
      (x24_radix30 (x24_num30_limbs 1))`,
  GEN_TAC THEN
  SUBGOAL_THEN `p_25519 < 2 EXP 255` ASSUME_TAC THENL
   [REWRITE_TAC[p_25519] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `n MOD p_25519 < 2 EXP 255` ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`; `p_25519:num`] MOD_LT_EQ) THEN
    REWRITE_TAC[p_25519] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC X24_NUM30_NORMALIZED THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC X24_NUM30_NORMALIZED THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC X24_NUM30_NORMALIZED THEN ARITH_TAC;
    MATCH_MP_TAC X24_NUM30_NORMALIZED THEN ARITH_TAC;
    REWRITE_TAC[x24_value_bound; X24_NUM30_RADIX; INT_ABS_NUM] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
    REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
    REWRITE_TAC[X24_NUM30_RADIX; X24_BEZOUT_INITIAL]]);;


let X24_SCALED12_MACHINE_SAFE = prove
 (`!n fl gl vl sl u r v ss d.
      x24_scaled12_boundary n fl gl vl sl u r v ss d
      ==> x24_update_machine_safe u r v ss fl gl vl sl`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x24_scaled12_boundary; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC X24_UPDATE_MACHINE_SAFE_FROM_NORMALIZED THEN
  MP_TAC(SPEC `n:num` X24_INITIAL_DATA_PIPELINE_INVARIANTS) THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC
   `(&1,&p_25519,&(n MOD p_25519)):int#int#int`
   X24_DIVSTEP_MAT12_SCALED_ROW_BOUNDS) THEN
  ASM_MESON_TAC[]);;

let X24_SCALED12_D_BOUND = prove
 (`!n fl gl vl sl u r v ss d.
      x24_scaled12_boundary n fl gl vl sl u r v ss d
      ==> abs d < (&2:int) pow 62`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x24_scaled12_boundary; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`12`; `&1:int`; `&p_25519:int`; `&(n MOD p_25519):int`]
   DIVSTEP_D_BOUND) THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  INT_ARITH_TAC);;

let X24_SCALED12_DIVISIBLE_V_ROW_ZERO = prove
 (`!n fl gl vl sl u r v ss d.
      p_25519 divides n /\
      x24_scaled12_boundary n fl gl vl sl u r v ss d
      ==> x24_radix30
           (x24_row_output u v (x24_mont_digit u v vl sl) vl sl) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE
   [x24_scaled12_boundary; LET_DEF; LET_END_DEF]
   (ASSUME `x24_scaled12_boundary n fl gl vl sl u r v ss d`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `v:int = &0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `n:num` X24_DIVIDES_INITIAL_MAT12_V_ZERO) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[ASSUME `v:int = &0`] THEN
  MATCH_MP_TAC X24_PIPELINE_ZERO_V_ROW THEN
  MP_TAC(SPEC `n:num` X24_INITIAL_DATA_PIPELINE_INVARIANTS) THEN
  ASM_REWRITE_TAC[X24_NUM30_RADIX] THEN MESON_TAC[]);;

let X24_SCALED12_TO_REGULAR0 = prove
 (`!n fl gl vl sl u r v ss d.
      x24_scaled12_boundary n fl gl vl sl u r v ss d
      ==> let fl' = x24_row_output u v (&0) fl gl in
          let gl' = x24_row_output r ss (&0) fl gl in
          let vl' = x24_row_output u v
                      (x24_mont_digit u v vl sl) vl sl in
          let sl' = x24_row_output r ss
                      (x24_mont_digit r ss vl sl) vl sl in
          let M' =
            x24_mat2 12
             (d,
              x24_row_digit u v (&0) fl gl 0,
              x24_row_digit r ss (&0) fl gl 0) in
          let d' =
            x24_dvec2 12
             (d,
              x24_row_digit u v (&0) fl gl 0,
              x24_row_digit r ss (&0) fl gl 0) in
          x24_regular_boundary n 0 fl' gl' vl' sl'
            (M'$1$1) (M'$2$1) (M'$1$2) (M'$2$2) d'`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE
   [x24_scaled12_boundary; LET_DEF; LET_END_DEF]
   (ASSUME `x24_scaled12_boundary n fl gl vl sl u r v ss d`)) THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `n:num` X24_INITIAL_DATA_PIPELINE_INVARIANTS) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `LENGTH (fl:int list) = 9 /\ LENGTH (gl:int list) = 9 /\
    LENGTH (vl:int list) = 9 /\ LENGTH (sl:int list) = 9`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[x24_num30_limbs; LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`&1:int`; `&p_25519:int`; `&(n MOD p_25519):int`; `12`]
   X24_DIVSTEP_MATRIX_ROWS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[p_25519] THEN CONV_TAC INT_REDUCE_CONV;
    DISCH_THEN(fun th ->
     STRIP_ASSUME_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th))] THEN
  SUBGOAL_THEN
   `u * x24_radix30 fl + v * x24_radix30 gl =
    &2 pow 24 *
    divstep_f 12 (&1,&p_25519,&(n MOD p_25519))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[X24_NUM30_RADIX] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `r * x24_radix30 fl + ss * x24_radix30 gl =
    &2 pow 24 *
    divstep_g 12 (&1,&p_25519,&(n MOD p_25519))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[X24_NUM30_RADIX] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u * EL 0 fl + v * EL 0 gl) rem &2 pow 24 = &0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL
     [`u:int`; `v:int`; `fl:int list`; `gl:int list`;
      `divstep_f 12 (&1,&p_25519,&(n MOD p_25519))`]
     X24_EXACT_ROW_CANCELS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r * EL 0 fl + ss * EL 0 gl) rem &2 pow 24 = &0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL
     [`r:int`; `ss:int`; `fl:int list`; `gl:int list`;
      `divstep_g 12 (&1,&p_25519,&(n MOD p_25519))`]
     X24_EXACT_ROW_CANCELS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x24_radix30 (x24_row_output u v (&0) fl gl) =
    divstep_f 12 (&1,&p_25519,&(n MOD p_25519))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL
     [`u:int`; `v:int`; `fl:int list`; `gl:int list`;
      `divstep_f 12 (&1,&p_25519,&(n MOD p_25519))`]
     X24_EXACT_ROW_OUTPUT_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x24_radix30 (x24_row_output r ss (&0) fl gl) =
    divstep_g 12 (&1,&p_25519,&(n MOD p_25519))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL
     [`r:int`; `ss:int`; `fl:int list`; `gl:int list`;
      `divstep_g 12 (&1,&p_25519,&(n MOD p_25519))`]
     X24_EXACT_ROW_OUTPUT_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `(&1,&p_25519,&(n MOD p_25519)):int#int#int`
   X24_DIVSTEP_MAT12_SCALED_ROW_BOUNDS) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `0`; `u:int`; `r:int`; `v:int`; `ss:int`;
    `fl:int list`; `gl:int list`; `vl:int list`; `sl:int list`]
   X24_UPDATE_OUTPUT_INVARIANTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC;
    DISCH_THEN(fun th ->
     STRIP_ASSUME_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th))] THEN
  SUBGOAL_THEN
   `x24_mat2 12
     (d,
      x24_row_digit u v (&0) fl gl 0,
      x24_row_digit r ss (&0) fl gl 0) =
    divstep_mat 24
     (divstep_d 12 (&1,&p_25519,&(n MOD p_25519)),
      divstep_f 12 (&1,&p_25519,&(n MOD p_25519)),
      divstep_g 12 (&1,&p_25519,&(n MOD p_25519)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[X24_NEXT_MATRIX_FROM_OUTPUT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x24_dvec2 12
     (d,
      x24_row_digit u v (&0) fl gl 0,
      x24_row_digit r ss (&0) fl gl 0) =
    divstep_d 36 (&1,&p_25519,&(n MOD p_25519))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[X24_NEXT_D_FROM_OUTPUT] THEN
    MP_TAC(CONJUNCT1(INST
     [`24`,`m:num`; `12`,`n:num`;
      `(&1,&p_25519,&(n MOD p_25519)):int#int#int`,`t:int#int#int`]
     DIVSTEP_DFG_ADD)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p_25519 divides n
    ==> x24_radix30
         (x24_row_output u v (x24_mont_digit u v vl sl) vl sl) = &0`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MATCH_MP_TAC X24_SCALED12_DIVISIBLE_V_ROW_ZERO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; x24_regular_boundary] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* Source: x24_invert25519.ml:11329-11338; inverse_uniqueness. *)
let X24_INVERSE_MOD_UNIQUE = prove
 (`!n z.
      z < p_25519 /\ ((&n * &z:int) == &1) (mod &p_25519)
      ==> z = inverse_mod p_25519 n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC INVERSE_MOD_UNIQUE THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `((&n * &z:int) == &1) (mod &p_25519)` THEN
    REWRITE_TAC[GSYM num_congruent; INT_OF_NUM_CLAUSES];
    ASM_ARITH_TAC;
    REWRITE_TAC[p_25519] THEN ARITH_TAC]);;

(* Source: x24_invert25519.ml:11546-11553; vs_layout. *)
let x24_vs_layout = new_definition
 `x24_vs_layout (vl:int list) (sl:int list) (st:armstate) <=>
    LENGTH vl = 9 /\ LENGTH sl = 9 /\
    read Q5 st = x24_pack4 (EL 0 vl) (EL 1 vl) (EL 0 sl) (EL 1 sl) /\
    read Q6 st = x24_pack4 (EL 2 vl) (EL 3 vl) (EL 2 sl) (EL 3 sl) /\
    read Q7 st = x24_pack4 (EL 4 vl) (EL 5 vl) (EL 4 sl) (EL 5 sl) /\
    read Q16 st = x24_pack4 (EL 6 vl) (EL 7 vl) (EL 6 sl) (EL 7 sl) /\
    read Q17 st = x24_packtop (EL 8 vl) (EL 8 sl)`;;

(* Source: x24_invert25519.ml:11562-11566; vs_layout_projection. *)
let X24_REGISTER_LAYOUT_VS = prove
 (`!fl gl vl sl st.
      x24_register_layout fl gl vl sl st ==> x24_vs_layout vl sl st`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x24_register_layout; x24_vs_layout] THEN MESON_TAC[]);;

(* Source: x24_invert25519.ml:11741-11831; final_row_helpers. *)
let x24_final_update_machine_safe = new_definition
 `x24_final_update_machine_safe (a:int) (b:int) (c:int) (d:int)
                                (vl:int list) (sl:int list) <=>
    x24_row_machine_safe a c (x24_mont_digit a c vl sl) vl sl /\
    x24_row_machine_safe b d (x24_mont_digit b d vl sl) vl sl`;;

let X24_FINAL_MACHINE_ROWS =
 [(`a:int`,`c:int`,`x24_mont_digit a c vl sl`,
   `vl:int list`,`sl:int list`);
  (`b:int`,`d:int`,`x24_mont_digit b d vl sl`,
   `vl:int list`,`sl:int list`)];;

let X24_FINAL_ROW_WORD_CARRY_NORM_THMS =
  List.concat
   (List.map
     (fun (a,b,m,l,r) ->
       List.map
        (fun i ->
          REWRITE_RULE[ARITH]
           (SPECL [a;b;m;l;r;mk_small_numeral i]
                  X24_ROW_WORD_CARRY))
        (0--6))
     X24_FINAL_MACHINE_ROWS);;

let X24_FINAL_ROW_WORD_CARRY0_THMS =
  List.map
   (X24_SPECIALIZE_ROW X24_ROW_WORD_CARRY0_MACHINE')
   X24_FINAL_MACHINE_ROWS;;

let X24_FINAL_ROW_WORD_CARRY_TOP_THMS =
  List.map
   (X24_SPECIALIZE_ROW X24_ROW_WORD_CARRY_TOP)
   X24_FINAL_MACHINE_ROWS;;

let X24_FINAL_ROW_WORD_DIGIT_NORM_THMS =
  List.concat
   (List.map
     (fun (a,b,m,l,r) ->
       List.map
        (fun i ->
          REWRITE_RULE[ARITH]
           (SPECL
             [a;b;m;l;r;
              list_mk_comb
               (`x24_row_carry`,
                [a;b;m;l;r;mk_small_numeral i]);
              mk_small_numeral i]
             X24_WORD_ROW_DIGIT))
        (0--6))
     X24_FINAL_MACHINE_ROWS);;

let X24_FINAL_ALL_CARRY_THMS =
  X24_FINAL_ROW_WORD_CARRY0_THMS @
  X24_FINAL_ROW_WORD_CARRY_NORM_THMS @
  X24_FINAL_ROW_WORD_CARRY_TOP_THMS;;

let X24_SHL6_IWORD_32 = prove
 (`!a:int. (word_shl(iword a:int32) 6:int32) = iword(&64 * a)`,
  GEN_TAC THEN REWRITE_TAC[WORD_SHL_IWORD] THEN
  AP_TERM_TAC THEN CONV_TAC INT_RING);;

(* Carry equalities become applicable from the bottom upwards.  Alternate
   their conditional rewrites with IWORD addition normalization; eleven
   passes cover the low carry plus all eight radix-2^30 stages.  TRY is
   deliberate: shallow packed-pair goals stabilize before the full pass
   count. *)

let X24_FINAL_COLLAPSE_CARRIES_TAC =
  MAP_EVERY
   (fun _ ->
      TRY(IMP_REWRITE_TAC X24_FINAL_ALL_CARRY_THMS) THEN
      TRY(REWRITE_TAC[GSYM IWORD_INT_ADD]))
   (0--10);;

let X24_FINAL_PAIR_WORD_TAC =
  X24_FINAL_COLLAPSE_CARRIES_TAC THEN
  REWRITE_TAC
   (map (REWRITE_RULE[GSYM IWORD_INT_ADD])
        X24_FINAL_ROW_WORD_DIGIT_NORM_THMS) THEN
  REWRITE_TAC[X24_MASK32_REM30; X24_PACK2_REM30_CORE] THEN
  REWRITE_TAC[x24_row_digit; x24_row_stage; ARITH];;

let X24_FINAL_TOPPAIR_WORD_TAC =
  X24_FINAL_COLLAPSE_CARRIES_TAC THEN
  REWRITE_TAC
   (map (REWRITE_RULE[GSYM IWORD_INT_ADD])
        X24_FINAL_ROW_WORD_DIGIT_NORM_THMS) THEN
  REWRITE_TAC
   [REWRITE_RULE[GSYM IWORD_INT_ADD] X24_WORD_ROW_DIGIT_TOP] THEN
  REWRITE_TAC[X24_MASK32_REM30; X24_PACK2_REM30_CORE] THEN
  REWRITE_TAC[x24_row_digit; x24_row_stage; ARITH];;
