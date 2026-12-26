(* Relate the GPR recurrence to each half of a 24-decision batch. *)
needs "/work/proof/pair.ml";;

let tf_encoded = new_definition
 `tf_encoded d f g = (iword(tf_half d):int64,iword f:int64,iword g:int64)`;;

let TF_ENCODED_STEP = prove
 (`!d f g. d = &2 * tf_half d + &1 /\ abs d < &2 pow 62 ==>
    let p = (d >= &0 /\ g rem &2 = &1) in
    tf_word_step (tf_encoded d f g) =
    (iword(tf_half (tf_delta d p)), (if p then iword g else iword f),
     word_ishr
      (word_add (iword g)
       (if ~p then if g rem &2 = &1 then iword f else word 0
        else word_neg(if g rem &2 = &1 then iword f else word 0))) 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ival(iword(tf_half d):int64) = tf_half d`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IVAL_IWORD THEN
    REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `tf_half d >= &0 <=> d >= &0` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  let th = CONJUNCT1(MATCH_MP
    (SPECL [`d:int`;`d:int >= &0 /\ g rem &2 = &1:int`] TF_DELTA_HALF)
    (ASSUME `d = &2 * tf_half d + &1`)) in
  REWRITE_TAC[tf_word_step; tf_encoded; tf_signed_f; LET_DEF; LET_END_DEF;
              th; BIT_LSB_IWORD] THEN
  REWRITE_TAC[ASSUME `ival(iword(tf_half d):int64) = tf_half d`;
              ASSUME `tf_half d >= &0 <=> d >= &0`; th] THEN
  ASM_CASES_TAC `d:int >= &0` THEN ASM_CASES_TAC `g rem &2 = &1:int` THEN
  REWRITE_TAC[IWORD_INT_ADD; IWORD_INT_NEG; GSYM WORD_IWORD] THEN
  POP_ASSUM_LIST(fun ths ->
     REWRITE_TAC(filter (fun th -> not(aconv (concl th)
       `d = &2 * tf_half d + &1`)) ths)) THEN
  REWRITE_TAC[IWORD_INT_ADD; IWORD_INT_NEG; GSYM WORD_IWORD]);;

let TF_ODD_NEXT = prove
 (`!d f g n. d = &2 * tf_half d + &1 ==>
       divstep_d n (d,f,g) = &2 * tf_half(divstep_d n (d,f,g)) + &1`,
  REPLICATE_TAC 3 GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[CONJUNCT1 DIVSTEP_D];
    DISCH_TAC THEN REWRITE_TAC[CONJUNCT2 DIVSTEP_D; GSYM tf_delta] THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `d = &2 * tf_half d + &1`)) THEN
    DISCH_THEN(fun th -> MATCH_ACCEPT_TAC (CONJUNCT2
     (MATCH_MP (SPECL [`divstep_d n (d,f,g)`;
       `divstep_d n (d,f,g) >= &0 /\ divstep_g n (d,f,g) rem &2 = &1`]
       TF_DELTA_HALF) th)))]);;

let tf_vec1 = new_definition
 `tf_vec1 n q = tf_encoded (x24_dvec1 n q) (x24_fvec1 n q) (x24_gvec1 n q)`;;

let TF_WORD_STEP1 = prove
 (`!n d f g. n <= 11 /\ d = &2 * tf_half d + &1 /\ abs d < &2 pow 60
     ==> tf_word_step (tf_vec1 n (d,f,g)) = tf_vec1 (SUC n) (d,f,g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x24_dvec1 n (d,f,g)`; `x24_fvec1 n (d,f,g)`;
                `x24_gvec1 n (d,f,g)`] TF_ENCODED_STEP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[x24_dvec1; x24_mid; x24_input] THEN
      REPEAT(MATCH_MP_TAC TF_ODD_NEXT) THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
      MP_TAC(SPECL [`n:num`;`d:int`;`f:int`;`g:int`] X24_DVEC1_BOUND) THEN
      MP_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LE] (ASSUME `n <= 11`)) THEN
      UNDISCH_TAC `abs (d:int) < &2 pow 60` THEN INT_ARITH_TAC]; ALL_TAC] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; tf_vec1] THEN
  DISCH_THEN SUBST1_TAC THEN
  let th = MATCH_MP (SPECL [`n:num`; `d:int`; `f:int`; `g:int`]
                     X24_TEST_WORD_STEP1) (ASSUME `n <= 11`) in
  let dth = MATCH_MP (SPECL [`n:num`; `(d:int,f:int,g:int)`]
                      (CONJUNCT2 X24_DVEC1))
                (MATCH_MP (ARITH_RULE `n <= 11 ==> n <= 24`)
                          (ASSUME `n <= 11`)) in
  REWRITE_TAC[th; tf_encoded; dth; tf_delta]);;

let TF_TWELVE_STEPS1 = prove
 (`!k d f g. k <= 12 /\ d = &2 * tf_half d + &1 /\ abs d < &2 pow 60
     ==> ITER k tf_word_step (tf_vec1 0 (d,f,g)) = tf_vec1 k (d,f,g)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[ITER]; ALL_TAC] THEN
  let ih = ASSUME `!d f g. k <= 12 /\ d = &2 * tf_half d + &1 /\ abs d < &2 pow 60
     ==> ITER k tf_word_step (tf_vec1 0 (d,f,g)) = tf_vec1 k (d,f,g)` in
  REWRITE_TAC[ITER] THEN
  MP_TAC(SPECL [`d:int`;`f:int`;`g:int`] ih) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE ASM_ARITH_TAC);
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC TF_WORD_STEP1 THEN
    REPEAT CONJ_TAC THEN (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE ASM_ARITH_TAC)]);;

let tf_vec2 = new_definition
 `tf_vec2 n q = tf_encoded (x24_dvec2 n q) (x24_fvec2 n q) (x24_gvec2 n q)`;;

let TF_WORD_STEP2 = prove
 (`!n d f g. n <= 11 /\ d = &2 * tf_half d + &1 /\ abs d < &2 pow 60
     ==> tf_word_step (tf_vec2 n (d,f,g)) = tf_vec2 (SUC n) (d,f,g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x24_dvec2 n (d,f,g)`; `x24_fvec2 n (d,f,g)`;
                `x24_gvec2 n (d,f,g)`] TF_ENCODED_STEP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[x24_dvec2; x24_mid; x24_input] THEN
      REPEAT(MATCH_MP_TAC TF_ODD_NEXT) THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
      MP_TAC(SPECL [`n:num`;`d:int`;`f:int`;`g:int`] X24_DVEC2_BOUND) THEN
      MP_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LE] (ASSUME `n <= 11`)) THEN
      UNDISCH_TAC `abs (d:int) < &2 pow 60` THEN INT_ARITH_TAC]; ALL_TAC] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; tf_vec2] THEN
  DISCH_THEN SUBST1_TAC THEN
  let th = MATCH_MP (SPECL [`n:num`; `d:int`; `f:int`; `g:int`]
                     X24_TEST_WORD_STEP2) (ASSUME `n <= 11`) in
  let dth = MATCH_MP (SPECL [`n:num`; `(d:int,f:int,g:int)`]
                      (CONJUNCT2 X24_DVEC2))
                (MATCH_MP (ARITH_RULE `n <= 11 ==> n <= 12`)
                          (ASSUME `n <= 11`)) in
  REWRITE_TAC[th; tf_encoded; dth; tf_delta]);;

let TF_TWELVE_STEPS2 = prove
 (`!k d f g. k <= 12 /\ d = &2 * tf_half d + &1 /\ abs d < &2 pow 60
     ==> ITER k tf_word_step (tf_vec2 0 (d,f,g)) = tf_vec2 k (d,f,g)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[ITER]; ALL_TAC] THEN
  let ih = ASSUME `!d f g. k <= 12 /\ d = &2 * tf_half d + &1 /\ abs d < &2 pow 60
     ==> ITER k tf_word_step (tf_vec2 0 (d,f,g)) = tf_vec2 k (d,f,g)` in
  REWRITE_TAC[ITER] THEN
  MP_TAC(SPECL [`d:int`;`f:int`;`g:int`] ih) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE ASM_ARITH_TAC);
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC TF_WORD_STEP2 THEN
    REPEAT CONJ_TAC THEN (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE ASM_ARITH_TAC)]);;
