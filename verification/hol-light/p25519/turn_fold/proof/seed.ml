(* The special low-36 prefix has its own coefficient offsets. *)
needs "/work/proof/packed.ml";;
needs "/work/arithmetic/prefix.ml";;

let TF12_TEST_WORD_STEP = prove
 (`!n d f g.
      n <= 11
      ==> word_add
           (if ~(tf12_dpack n (d,f,g) >= &0 /\
                 tf12_gpack n (d,f,g) rem &2 = &1)
            then iword(tf12_dpack n (d,f,g))
            else word_neg(iword(tf12_dpack n (d,f,g))))
           (word 2):int64 =
          iword(tf12_dpack (SUC n) (d,f,g)) /\
          (if tf12_dpack n (d,f,g) >= &0 /\
              tf12_gpack n (d,f,g) rem &2 = &1
           then iword(tf12_gpack n (d,f,g))
           else iword(tf12_fpack n (d,f,g))):int64 =
          iword(tf12_fpack (SUC n) (d,f,g)) /\
          (word_ishr
           (word_add (iword(tf12_gpack n (d,f,g)))
            (if ~(tf12_dpack n (d,f,g) >= &0 /\
                  tf12_gpack n (d,f,g) rem &2 = &1)
             then if tf12_gpack n (d,f,g) rem &2 = &1
                  then iword(tf12_fpack n (d,f,g))
                  else word 0
             else word_neg
                  (if tf12_gpack n (d,f,g) rem &2 = &1
                   then iword(tf12_fpack n (d,f,g))
                   else word 0))) 1:int64) =
          iword(tf12_gpack (SUC n) (d,f,g))`,
  let gproof =
    DISJ_CASES_THEN SUBST1_TAC
     (SPEC `tf12_gpack n (d,f,g)` INT_REM_2_CASES) THEN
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
      TF12_FPACK_BOUNDS) THEN
    MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`]
      TF12_GPACK_BOUNDS) THEN
    ASM_SIMP_TAC[ARITH_RULE `n <= 11 ==> n <= 12`] THEN
    INT_ARITH_TAC in
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 11 ==> n <= 12`;
               CONJUNCT2 TF12_DPACK; CONJUNCT2 TF12_FPACK;
               CONJUNCT2 TF12_GPACK] THEN
  (COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THENL
   [CONV_TAC WORD_RULE; CONV_TAC WORD_RULE; gproof; gproof]);;

let tf_vec12 = new_definition
 `tf_vec12 n q = tf_encoded (tf12_dpack n q) (tf12_fpack n q) (tf12_gpack n q)`;;

let TF12_WORD_STEP = prove
 (`!n d f g. n <= 11 /\ d = &2 * tf_half d + &1 /\ abs d < &2 pow 60
     ==> tf_word_step (tf_vec12 n (d,f,g)) = tf_vec12 (SUC n) (d,f,g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`tf12_dpack n (d,f,g)`; `tf12_fpack n (d,f,g)`;
                `tf12_gpack n (d,f,g)`] TF_ENCODED_STEP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[tf12_dpack] THEN
      REPEAT(MATCH_MP_TAC TF_ODD_NEXT) THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
      MP_TAC(SPECL [`n:num`;`d:int`;`f:int`;`g:int`] TF12_DPACK_BOUND) THEN
      MP_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LE] (ASSUME `n <= 11`)) THEN
      UNDISCH_TAC `abs (d:int) < &2 pow 60` THEN INT_ARITH_TAC]; ALL_TAC] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; tf_vec12] THEN
  DISCH_THEN SUBST1_TAC THEN
  let th = MATCH_MP (SPECL [`n:num`; `d:int`; `f:int`; `g:int`]
                     TF12_TEST_WORD_STEP) (ASSUME `n <= 11`) in
  let dth = MATCH_MP (SPECL [`n:num`; `(d:int,f:int,g:int)`]
                      (CONJUNCT2 TF12_DPACK))
                (MATCH_MP (ARITH_RULE `n <= 11 ==> n <= 12`)
                          (ASSUME `n <= 11`)) in
  REWRITE_TAC[th; tf_encoded; dth; tf_delta]);;

let TF12_TWELVE_STEPS = prove
 (`!k d f g. k <= 12 /\ d = &2 * tf_half d + &1 /\ abs d < &2 pow 60
     ==> ITER k tf_word_step (tf_vec12 0 (d,f,g)) = tf_vec12 k (d,f,g)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[ITER]; ALL_TAC] THEN
  let ih = ASSUME `!d f g. k <= 12 /\ d = &2 * tf_half d + &1 /\ abs d < &2 pow 60
     ==> ITER k tf_word_step (tf_vec12 0 (d,f,g)) = tf_vec12 k (d,f,g)` in
  REWRITE_TAC[ITER] THEN
  MP_TAC(SPECL [`d:int`;`f:int`;`g:int`] ih) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE ASM_ARITH_TAC);
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC TF12_WORD_STEP THEN
    REPEAT CONJ_TAC THEN (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE ASM_ARITH_TAC)]);;
