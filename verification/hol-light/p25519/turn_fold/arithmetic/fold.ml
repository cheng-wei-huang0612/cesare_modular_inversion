(* Arithmetic of the signed five-chunk exit, with the negated first row.
   R is the sum after folding the top column; m is the signed 24-bit
   cancellation digit. All intermediate values here are unbounded integers. *)
needs "/work/arithmetic/support.ml";;

let tf_center = new_definition
 `tf_center (x:int) = (x + &2 pow 23) rem &2 pow 24 - &2 pow 23`;;

let tf_fold = new_definition
 `tf_fold (x:int) =
   (x + &p_25519 * tf_center (x * &7064091)) div &2 pow 24`;;

let TF_CENTER_BOUND = prove
 (`!x. --(&2 pow 23) <= tf_center x /\ tf_center x < &2 pow 23`,
  GEN_TAC THEN REWRITE_TAC[tf_center] THEN
  MP_TAC(SPECL [`x + (&2:int) pow 23`; `(&2:int) pow 24`] INT_DIVISION) THEN
  INT_ARITH_TAC);;

let TF_CENTER_LOW = prove
 (`!D h x:int. (x == D + &19 * h) (mod (&2 pow 24))
      ==> tf_center (x * &7064091) = tf_center (D * &7064091 + h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tf_center] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC INT_CONG_ADD THEN REWRITE_TAC[INT_CONG_REFL] THEN
  MATCH_MP_TAC INT_CONG_TRANS THEN
  EXISTS_TAC `(D + &19*h) * &7064091:int` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INT_CONG_MUL THEN ASM_REWRITE_TAC[INT_CONG_REFL];
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[int_congruent] THEN
    EXISTS_TAC `&8 * h:int` THEN CONV_TAC INT_RING]);;

let TF_FOLD_CANCEL = prove
 (`!x:int. (x - &19 * tf_center (x * &7064091)) rem &2 pow 24 = &0`,
  GEN_TAC THEN REWRITE_TAC[tf_center] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[INT_REM_EQ_0; INT_REM_DIV; int_divides] THEN
  EXISTS_TAC `--(&8:int) * x +
    &19 * ((x * &7064091 + &8388608) div &16777216)` THEN
  CONV_TAC INT_RING);;

let TF_FOLD_EXACT = prove
 (`!x:int. &2 pow 24 * tf_fold x = x + &p_25519 * tf_center (x * &7064091)`,
  GEN_TAC THEN REWRITE_TAC[tf_fold] THEN
  MP_TAC(SPEC `x:int` TF_FOLD_CANCEL) THEN
  REWRITE_TAC[INT_REM_EQ_0; int_divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `q:int`) THEN
  SUBGOAL_THEN
   `x + &p_25519 * tf_center (x * &7064091) =
    (q + &2 pow 231 * tf_center (x * &7064091)) * &2 pow 24`
  SUBST1_TAC THENL
   [REWRITE_TAC[p_25519] THEN CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
    SIMP_TAC[INT_DIV_MUL; INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH] THEN
    CONV_TAC INT_RING]);;

let TF_FOLD_BOUND = prove
 (`!x:int. abs x < &2 pow 266 ==> abs(tf_fold x) < &p_25519`,
  GEN_TAC THEN MP_TAC(SPEC `x:int` TF_FOLD_EXACT) THEN
  MP_TAC(SPEC `x * &7064091:int` TF_CENTER_BOUND) THEN
  REWRITE_TAC[p_25519] THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let tf_h = new_definition
 `tf_h (a:int) b (l:int list) (r:int list) =
    (a * EL 8 l + b * EL 8 r) div &2 pow 15`;;

let tf_row = new_definition
 `tf_row (a:int) b l r =
    a * x24_radix30 l + b * x24_radix30 r - tf_h a b l r * &p_25519`;;

let TF_ROW_BOUND = prove
 (`!a b l r. abs a + abs b <= &2 pow 24 /\
       x24_radix30_normalized l /\ x24_radix30_normalized r
       ==> abs(tf_row a b l r) < &2 pow 266`,
  REWRITE_TAC[x24_radix30_normalized] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `abs((a:int) * EL 8 l + b * EL 8 r) <= &2 pow 55` ASSUME_TAC THENL
   [MATCH_MP_TAC X24_DOT_TOP_BOUND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(a * (x24_radix30 l - &2 pow 240 * EL 8 l) +
        b * (x24_radix30 r - &2 pow 240 * EL 8 r)) < &2 pow 24 * &2 pow 240`
  MP_TAC THENL
   [MATCH_MP_TAC X24_ABS_LINEAR_COMB_BOUND THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `l:int list` X24_RADIX30_LOW8_BOUNDS) THEN
    MP_TAC(SPEC `r:int list` X24_RADIX30_LOW8_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    MP_TAC(SPECL [`a * EL 8 l + b * EL 8 r:int`;`(&2:int) pow 15`]
      INT_DIVISION) THEN
    REWRITE_TAC[tf_row; tf_h; p_25519] THEN CONV_TAC INT_REDUCE_CONV THEN
    ASM_INT_ARITH_TAC]);;

let TF_ROW_LOW = prove
 (`!a b l r. LENGTH l = 9 /\ LENGTH r = 9 ==>
    tf_center (tf_row a b l r * &7064091) =
    tf_center ((a * EL 0 l + b * EL 0 r) * &7064091 + tf_h a b l r)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TF_CENTER_LOW THEN
  REWRITE_TAC[tf_row; INT_SUB; GSYM INT_MUL_RNEG; INT_ADD_ASSOC] THEN
  MATCH_MP_TAC INT_CONG_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC INT_CONG_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC INT_CONG_MUL THEN REWRITE_TAC[INT_CONG_REFL] THEN
    ASM_SIMP_TAC[GSYM INT_REM_EQ; X24_RADIX30_REM24_EL0];
    GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV) [INT_MUL_SYM] THEN
    MATCH_MP_TAC INT_CONG_MUL THEN REWRITE_TAC[INT_CONG_REFL] THEN
    REWRITE_TAC[GSYM INT_REM_EQ; p_25519] THEN CONV_TAC INT_REDUCE_CONV]);;
