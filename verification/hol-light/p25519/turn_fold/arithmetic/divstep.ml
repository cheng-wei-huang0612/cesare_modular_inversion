(* The 36-bit negative low limbs use coefficient offsets 49 and 62. *)
needs "/work/arithmetic/pipeline.ml";;

let tf12_fpack = define
 `tf12_fpack n (d,f,g) =
    divstep_f n (d,f rem &2 pow 36,g rem &2 pow 36) -
    &2 pow (49 - n) *
    (divstep_mat n (d,f rem &2 pow 36,g rem &2 pow 36))$1$1 -
    &2 pow (62 - n) *
    (divstep_mat n (d,f rem &2 pow 36,g rem &2 pow 36))$1$2`;;

let tf12_gpack = define
 `tf12_gpack n (d,f,g) =
    divstep_g n (d,f rem &2 pow 36,g rem &2 pow 36) -
    &2 pow (49 - n) *
    (divstep_mat n (d,f rem &2 pow 36,g rem &2 pow 36))$2$1 -
    &2 pow (62 - n) *
    (divstep_mat n (d,f rem &2 pow 36,g rem &2 pow 36))$2$2`;;

let tf12_dpack = define
 `tf12_dpack n (d,f,g) =
    divstep_d n (d,f rem &2 pow 36,g rem &2 pow 36)`;;

let TF12_DPACK_BOUND = prove
 (`!n d f g. abs(tf12_dpack n (d,f,g)) <= abs(d) + &2 * &n`,
  REPLICATE_TAC 3
   (GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC) THEN
  REWRITE_TAC[tf12_dpack] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[DIVSTEP_D; GSYM INT_OF_NUM_SUC] THEN
  ASM_INT_ARITH_TAC);;

let TF12_FPACK_PARITY = prove
 (`!n d f g.
        n <= 12
        ==> tf12_fpack n (d,f,g) rem &2 =
            divstep_f n (d,f rem &2 pow 36,g rem &2 pow 36) rem &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tf12_fpack; INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `n pow 1 divides p /\ n pow 1 divides q
    ==> (x - p * a - q * b:int == x) (mod n)`) THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_ARITH_TAC);;

let TF12_GPACK_PARITY = prove
 (`!n d f g.
        n <= 12
        ==> tf12_gpack n (d,f,g) rem &2 =
            divstep_g n (d,f rem &2 pow 36,g rem &2 pow 36) rem &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tf12_gpack; INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `n pow 1 divides p /\ n pow 1 divides q
    ==> (x - p * a - q * b:int == x) (mod n)`) THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_ARITH_TAC);;

let TF12_DPACK = prove
 (`(!d f g. tf12_dpack 0 (d,f,g) = d) /\
   (!n t. n <= 12
          ==> tf12_dpack (SUC n) t =
              if tf12_dpack n t >= &0 /\ tf12_gpack n t rem &2 = &1
              then &2 - tf12_dpack n t else &2 + tf12_dpack n t)`,
  REWRITE_TAC[FORALL_PAIR_THM; tf12_dpack; DIVSTEP_D] THEN
  SIMP_TAC[TF12_GPACK_PARITY]);;

let TF12_FPACK = prove
 (`(!d f g. tf12_fpack 0 (d,f,g) = f rem &2 pow 36 - &2 pow 49) /\
   (!n t. n <= 12
          ==> tf12_fpack (SUC n) t =
              if tf12_dpack n t >= &0 /\ tf12_gpack n t rem &2 = &1
              then tf12_gpack n t else tf12_fpack n t)`,
  REWRITE_TAC[FORALL_PAIR_THM; tf12_fpack; DIVSTEP_F; divstep_mat] THEN
  SIMP_TAC[imat_I; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  CONJ_TAC THENL [CONV_TAC INT_ARITH; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `d:int`; `f:int`; `g:int`] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[TF12_GPACK_PARITY] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[tf12_dpack; tf12_gpack] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 12 ==> 49 - n = (49 - SUC n) + 1`] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 12 ==> 62 - n = (62 - SUC n) + 1`] THEN
  REWRITE_TAC[INT_POW_ADD; INT_POW_1; GSYM INT_MUL_ASSOC] THEN
  SIMP_TAC[imat_mul; VECTOR_2; ISUM_2; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  INT_ARITH_TAC);;

let TF12_GPACK = prove
 (`(!d f g. tf12_gpack 0 (d,f,g) = g rem &2 pow 36 - &2 pow 62) /\
   (!n t. n <= 12
          ==> tf12_gpack (SUC n) t =
              if tf12_dpack n t >= &0 /\ tf12_gpack n t rem &2 = &1
              then (tf12_gpack n t - tf12_fpack n t) div &2
              else (tf12_gpack n t +
                    tf12_gpack n t rem &2 * tf12_fpack n t) div &2)`,
  REWRITE_TAC[FORALL_PAIR_THM; tf12_gpack; DIVSTEP_G; divstep_mat] THEN
  REWRITE_TAC[GSYM tf12_gpack] THEN
  SIMP_TAC[imat_I; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  CONJ_TAC THENL [CONV_TAC INT_ARITH; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `d:int`; `f:int`; `g:int`] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[TF12_GPACK_PARITY] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[tf12_dpack; tf12_fpack; tf12_gpack] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 12 ==> 49 - n = 1 + (49 - SUC n)`] THEN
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

let TF12_FPACK_BOUNDS,TF12_GPACK_BOUNDS = (CONJ_PAIR o prove)
 (`(!n d f g.
        n <= 12
        ==> --(&2 pow 62) <= tf12_fpack n (d,f,g) /\
            tf12_fpack n (d,f,g) < &2 pow 62) /\
   (!n d f g.
        n <= 12
        ==> --(&2 pow 62) <= tf12_gpack n (d,f,g) /\
            tf12_gpack n (d,f,g) < &2 pow 62)`,
  REWRITE_TAC[AND_FORALL_THM; TAUT
   `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`] THEN
  REPLICATE_TAC 3
   (GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[TF12_FPACK; TF12_GPACK; ARITH] THEN
    MP_TAC(SPECL [`f:int`; `(&2:int) pow 36`] INT_DIVISION) THEN
    MP_TAC(SPECL [`g:int`; `(&2:int) pow 36`] INT_DIVISION) THEN
    INT_ARITH_TAC;
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `n <= 12` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[TF12_FPACK; TF12_GPACK]] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_LE_DIV_EQ; INT_DIV_LT_EQ; INT_ARITH `(&0:int) < &2`] THEN
  DISJ_CASES_THEN SUBST1_TAC
   (SPEC `tf12_gpack n (d,f,g)` INT_REM_2_CASES) THEN
  ASM_INT_ARITH_TAC);;

let TF12_IVAL_IWORD_DPACK = prove
 (`!n d f g.
        abs(d) < &2 pow 63 - &2 * &n
        ==> ival(iword(tf12_dpack n (d,f,g)):int64) =
            tf12_dpack n (d,f,g)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] TF12_DPACK_BOUND) THEN
  ASM_INT_ARITH_TAC);;

let TF12_UNPACK_BOUNDS = prove
 (`!d f g.
    let t = (d,f rem &2 pow 36,g rem &2 pow 36) in
    let M = divstep_mat 12 t in
    --(&2 pow 12) < M$1$1 /\ M$1$1 <= &2 pow 12 /\
    --(&2 pow 12) < M$1$2 /\ M$1$2 <= &2 pow 12 /\
    --(&2 pow 12) < M$2$1 /\ M$2$1 <= &2 pow 12 /\
    --(&2 pow 12) < M$2$2 /\ M$2$2 <= &2 pow 12 /\
    &0 <= divstep_f 12 t + &2 pow 36 /\
    divstep_f 12 t + &2 pow 36 < &2 pow 37 /\
    &0 <= divstep_g 12 t + &2 pow 36 /\
    divstep_g 12 t + &2 pow 36 < &2 pow 37`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  MP_TAC(SPECL
   [`12`; `(d:int,f rem &2 pow 36,g rem &2 pow 36)`]
   DIVSTEP_MAT_BOUNDS) THEN
  MP_TAC(SPECL
   [`(&2:int) pow 36`; `12`; `d:int`;
    `f rem &2 pow 36`; `g rem &2 pow 36`]
   DIVSTEP_F_BOUNDS) THEN
  MP_TAC(SPECL
   [`(&2:int) pow 36`; `12`; `d:int`;
    `f rem &2 pow 36`; `g rem &2 pow 36`]
   DIVSTEP_G_BOUNDS) THEN
  MP_TAC(SPECL [`f:int`; `(&2:int) pow 36`] INT_REM_POS) THEN
  MP_TAC(SPECL [`f:int`; `(&2:int) pow 36`] INT_LT_REM) THEN
  MP_TAC(SPECL [`g:int`; `(&2:int) pow 36`] INT_REM_POS) THEN
  MP_TAC(SPECL [`g:int`; `(&2:int) pow 36`] INT_LT_REM) THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let tf12_fword = new_definition
 `tf12_fword d f g =
    word_add (iword(tf12_fpack 12 (d,f,g)):int64) (word(2 EXP 36))`;;

let tf12_gword = new_definition
 `tf12_gword d f g =
    word_add (iword(tf12_gpack 12 (d,f,g)):int64) (word(2 EXP 36))`;;

let TF12_PACKED_WORDS = prove
 (`!d f g.
    let t = (d,f rem &2 pow 36,g rem &2 pow 36) in
    let M = divstep_mat 12 t in
    tf12_fword d f g =
      iword((divstep_f 12 t + &2 pow 36) -
            &2 pow 37 * M$1$1 - &2 pow 50 * M$1$2) /\
    tf12_gword d f g =
      iword((divstep_g 12 t + &2 pow 36) -
            &2 pow 37 * M$2$1 - &2 pow 50 * M$2$2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[tf12_fword; tf12_gword; tf12_fpack; tf12_gpack] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_IWORD; GSYM IWORD_INT_ADD] THEN
  CONJ_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;
