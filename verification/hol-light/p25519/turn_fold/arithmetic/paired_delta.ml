(* Signed delta representation used by the 588 decisions.
   The intermediate value y lives in X6 until the second selection. *)
needs "/work/arithmetic/divstep.ml";;

let tf_half = new_definition `tf_half (d:int) = d div &2`;;

let TF_HALF_ODD = prove
 (`!k:int. tf_half (&2 * k + &1) = k`,
  GEN_TAC THEN REWRITE_TAC[tf_half] THEN
  MATCH_MP_TAC INT_DIV_UNIQ THEN EXISTS_TAC `&1:int` THEN
  REWRITE_TAC[INT_ABS_NUM] THEN INT_ARITH_TAC);;

let TF_ODD_DELTA = prove
 (`!i f g. ?k:int. divstep_d i (&1,f,g) = &2*k + &1`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[CONJUNCT1 DIVSTEP_D] THEN EXISTS_TAC `&0:int` THEN INT_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL [`f:int`;`g:int`]) THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` ASSUME_TAC) THEN
    REWRITE_TAC[CONJUNCT2 DIVSTEP_D] THEN
    COND_CASES_TAC THENL [EXISTS_TAC `--k:int`; EXISTS_TAC `k + &1:int`] THEN
    ASM_INT_ARITH_TAC]);;

let tf_delta = new_definition
 `tf_delta (d:int) (b:bool) = if b then &2 - d else &2 + d`;;

let TF_DELTA_HALF = prove
 (`!d b. d = &2 * tf_half d + &1
     ==> tf_half (tf_delta d b) = (if b then --(tf_half d) else tf_half d + &1) /\
         tf_delta d b = &2 * tf_half (tf_delta d b) + &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `tf_delta d b = &2 * (if b then --(tf_half d) else tf_half d + &1) + &1`
   SUBST1_TAC THENL
   [REWRITE_TAC[tf_delta] THEN COND_CASES_TAC THEN ASM_INT_ARITH_TAC;
    REWRITE_TAC[TF_HALF_ODD]]);;

let TF_NOT_IWORD = prove
 (`!k:int. word_not(iword k:int64) = iword(--k - &1)`,
  GEN_TAC THEN REWRITE_TAC[IWORD_INT_SUB; IWORD_INT_NEG; GSYM WORD_IWORD] THEN
  CONV_TAC WORD_BLAST);;

let TF_PAIRED_DELTA = prove
 (`!d b c. d = &2 * tf_half d + &1
    ==> let y = if b then --(tf_half d) - &1 else tf_half d in
        ((d >= &0) <=> tf_half d >= &0) /\
        (if b then word_not(iword(tf_half d)) else iword(tf_half d):int64) =
          iword y /\
        tf_half (tf_delta d b) = y + &1 /\
        ((tf_delta d b >= &0) <=> y + &2 > &0) /\
        ((tf_delta d b >= &0) <=> y + &1 >= &0) /\
        (if ~c then word_add (iword y) (word 2)
         else word_not (iword y):int64) =
          iword(tf_half(tf_delta (tf_delta d b) c))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let t1 = MATCH_MP (SPECL [`d:int`; `b:bool`] TF_DELTA_HALF)
                     (ASSUME `d = &2 * tf_half d + &1`) in
  let t2 = MATCH_MP (SPECL [`tf_delta d b`; `c:bool`] TF_DELTA_HALF)
                    (CONJUNCT2 t1) in
  REWRITE_TAC[LET_DEF; LET_END_DEF; CONJUNCT1 t2; CONJUNCT1 t1] THEN
  REWRITE_TAC[tf_delta] THEN BOOL_CASES_TAC `b:bool` THEN
  BOOL_CASES_TAC `c:bool` THEN
  REWRITE_TAC[TF_NOT_IWORD; WORD_IWORD; GSYM IWORD_INT_ADD] THEN
  REPEAT CONJ_TAC THEN
  (ASM_INT_ARITH_TAC ORELSE (AP_TERM_TAC THEN ASM_INT_ARITH_TAC)));;
