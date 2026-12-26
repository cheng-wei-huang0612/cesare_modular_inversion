(* One representation for the first scaled matrix, 22 regular transitions
   and the closing transition. ITER 23 starts after the opening round. *)
needs "/work/arithmetic/pipeline.ml";;

let tf_seed = define
 `tf_seed n =
    let t = (&1,&p_25519,&(n MOD p_25519)) in
    let m = divstep_mat 12 t in
    (x24_num30_limbs p_25519,x24_num30_limbs (n MOD p_25519),
     x24_num30_limbs 0,x24_num30_limbs 1,
     &2 pow 12 * m$1$1,&2 pow 12 * m$2$1,
     &2 pow 12 * m$1$2,&2 pow 12 * m$2$2,divstep_d 12 t)`;;

let tf_round = define
 `tf_round (fl,gl,vl,sl,u,r,v,ss,d) =
    let fl' = x24_row_output u v (&0) fl gl in
    let gl' = x24_row_output r ss (&0) fl gl in
    let vl' = x24_row_output u v (x24_mont_digit u v vl sl) vl sl in
    let sl' = x24_row_output r ss (x24_mont_digit r ss vl sl) vl sl in
    let q = (d,--(x24_radix30 fl'),--(x24_radix30 gl')) in
    let m = x24_mat2 12 q in
    (fl',gl',vl',sl',m$1$1,m$2$1,m$1$2,m$2$2,x24_dvec2 12 q)`;;

let tf_resident = define
 `tf_resident n i (fl,gl,vl,sl,u,r,v,ss,d) <=>
    x24_regular_boundary n i fl gl vl sl u r v ss d`;;

let TF_OPENING = prove
 (`!n. tf_resident n 0 (tf_round (tf_seed n))`,
  GEN_TAC THEN
  REWRITE_TAC[tf_seed; LET_DEF; LET_END_DEF; tf_round; tf_resident] THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF]
    X24_FF_SCALED12_BOUNDARY_NEGATIVE_STEP) THEN
  REWRITE_TAC[x24_scaled12_boundary; LET_DEF; LET_END_DEF]);;

let TF_ADVANCE = prove
 (`!n i q. i < 23 /\ tf_resident n i q
           ==> tf_resident n (i + 1) (tf_round q)`,
  REWRITE_TAC[FORALL_PAIR_THM; tf_resident; tf_round; LET_DEF; LET_END_DEF] THEN
  MATCH_ACCEPT_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF]
    X24_FF_REGULAR_BOUNDARY_NEGATIVE_STEP));;

let tf_at = new_definition
 `tf_at n i = ITER i tf_round (tf_round (tf_seed n))`;;

let TF_AT_INVARIANT = prove
 (`!n i. i <= 23 ==> tf_resident n i (tf_at n i)`,
  GEN_TAC THEN REWRITE_TAC[tf_at] THEN INDUCT_TAC THENL
   [REWRITE_TAC[ITER; TF_OPENING];
    DISCH_TAC THEN REWRITE_TAC[ITER; ADD1] THEN
    MATCH_MP_TAC TF_ADVANCE THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;

let TF_BOUNDARY_FACTS = prove
 (`!n fl gl vl sl u r v ss d.
      x24_regular_boundary n 23 fl gl vl sl u r v ss d
      ==> x24_radix30_normalized vl /\ x24_radix30_normalized sl /\
          abs u + abs v <= &2 pow 24 /\
          x24_bezout n (x24_radix30 fl) (x24_radix30 gl)
                       (x24_radix30 vl) (x24_radix30 sl) /\
          (p_25519 divides n ==> u * x24_radix30 vl + v * x24_radix30 sl = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC((CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV) o REWRITE_RULE
   [x24_regular_boundary; LET_DEF; LET_END_DEF])
   (ASSUME `x24_regular_boundary n 23 fl gl vl sl u r v ss d`)) THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC
   `(divstep_d 564 (&1,&p_25519,&(n MOD p_25519)),
     divstep_f 564 (&1,&p_25519,&(n MOD p_25519)),
     divstep_g 564 (&1,&p_25519,&(n MOD p_25519)))`
   X24_DIVSTEP_MAT24_ROW_BOUNDS) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `564`] X24_DIVIDES_PREPARED_MAT24_V_ZERO) THEN
  ASM_SIMP_TAC[INT_MUL_RZERO; INT_MUL_LZERO; INT_ADD_LID]);;
