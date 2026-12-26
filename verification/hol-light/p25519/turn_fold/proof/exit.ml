(* Recombine the signed chunks and discharge the range premises of the packer. *)
needs "/work/proof/chunks.ml";;
needs "/work/proof/pack.ml";;
needs "/work/proof/merge.ml";;

let TF_ABS_NEGATE = prove
 (`!neg x. abs(tf_negate neg x) = abs x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tf_negate] THEN
  COND_CASES_TAC THEN REWRITE_TAC[INT_ABS_NEG]);;

let TF_EXIT_ARITH_N = prove
 (`!pc a b c d e f g h i neg.
     abs a < &2 pow 54 /\ abs b < &2 pow 54 /\ abs c < &2 pow 54 /\
     abs d < &2 pow 54 /\ abs e < &2 pow 54 /\ abs f < &2 pow 54 /\
     abs g < &2 pow 54 /\ abs h < &2 pow 54 /\ abs i <= &2 pow 55 /\
     abs(tf_signed_chunks a b c d e f g h i) < &p_25519 ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4432) /\
          tf_dots a b c d e f g h i neg s)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4604) /\
          bignum_of_wordlist [read X8 s;read X3 s;read X12 s;read X5 s] =
          tf_canonical (tf_negate neg (tf_signed_chunks a b c d e f g h i)))
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 43)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`;`i:int`] TF_A0_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  let ch = SPECL [`pc:num`;`a:int`;`b:int`;`c:int`;`d:int`;`e:int`;`f:int`;
                  `g:int`;`h:int`;`i:int`;`neg:bool`] TF_CHUNKS_N in
  TF_CUT_TAC 24 19 (tf_post (UNDISCH ch)) THENL
   [MATCH_MP_TAC ch THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  let eq = REWRITE_RULE[LET_DEF;LET_END_DEF;GSYM tf_a0;GSYM tf_i8]
    (SPEC_ALL tf_signed_chunks) in
  REWRITE_TAC[eq;GSYM TF_NEGATED_RADIX] THEN MATCH_MP_TAC TF_PACK_AND_CORRECT_N THEN
  ASM_REWRITE_TAC[TF_ABS_NEGATE;TF_NEGATED_RADIX;GSYM eq] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC TF_CHUNK_BOUNDS THEN
  ASM_SIMP_TAC[INT_ARITH `abs(x:int) < &2 pow 54 ==> abs x < &2 pow 56`]);;

let TF_COLUMNS_EXIT_N = prove
 (`!pc a b vl sl neg.
    abs a + abs b <= &2 pow 24 /\
    x24_radix30_normalized vl /\ x24_radix30_normalized sl ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4432) /\ tf_columns_state a b vl sl neg s)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4604) /\
          bignum_of_wordlist [read X8 s;read X3 s;read X12 s;read X5 s] =
          tf_canonical (tf_negate neg (tf_fold (tf_row a b vl sl))))
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 43)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(tf_fold (tf_row a b vl sl)) < &p_25519` ASSUME_TAC THENL
   [MATCH_MP_TAC TF_FOLD_BOUND THEN MATCH_MP_TAC TF_ROW_BOUND THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[x24_radix30_normalized]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
     check (is_conj o concl))) THEN
  SUBGOAL_THEN `tf_columns a b vl sl = tf_fold (tf_row a b vl sl)` ASSUME_TAC THENL
   [MATCH_MP_TAC TF_COLUMNS THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `tf_columns a b vl sl = tf_fold (tf_row a b vl sl)`)] THEN
  REWRITE_TAC[tf_columns_state;tf_columns;LET_DEF;LET_END_DEF] THEN
  MATCH_MP_TAC TF_EXIT_ARITH_N THEN
  REPEAT CONJ_TAC THENL
   (replicate (MATCH_MP_TAC X24_DOT_LOW_BOUND THEN ASM_SIMP_TAC[ARITH]) 8 @
    [MATCH_MP_TAC X24_DOT_TOP_BOUND THEN ASM_REWRITE_TAC[];
     MATCH_ACCEPT_TAC(REWRITE_RULE[tf_columns;LET_DEF;LET_END_DEF]
       (ONCE_REWRITE_RULE[GSYM(ASSUME `tf_columns a b vl sl = tf_fold (tf_row a b vl sl)`)]
        (ASSUME `abs(tf_fold (tf_row a b vl sl)) < &p_25519`)))]));;

let TF_DOT_EXIT_N = prove
 (`!pc d f g vl sl x y a b.
     a = --(x24_mat2 12 (d,f,g)$1$1) /\ b = --(x24_mat2 12 (d,f,g)$1$2) /\
     abs a + abs b <= &2 pow 24 /\
     x24_radix30_normalized vl /\ x24_radix30_normalized sl
     ==> ensures_n arm
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + 4296) /\
           read X4 s = word_add (iword(x24_fvec2 12 (d,f,g))) (word 4096) /\
           read X9 s = x /\ read X13 s = y /\ x24_vs_layout vl sl s /\
           read X17 s = word_zx(iword(EL 8 vl):int32) /\
           read X3 s = word_zx(iword(EL 8 sl):int32) /\
           read Q29 s = word 559674949893861557636250497685637659)
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + 4604) /\
           bignum_of_wordlist [read X8 s;read X3 s;read X12 s;read X5 s] =
           tf_canonical (tf_negate (tf_negative a b x y) (tf_fold (tf_row a b vl sl))))
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
      (\s. 77)`,
  REPEAT STRIP_TAC THEN
  let dot = SPECL [`pc:num`;`d:int`;`f:int`;`g:int`;`vl:int list`;`sl:int list`;
      `x:int64`;`y:int64`;`a:int`;`b:int`] TF_DOT_N in
  TF_CUT_TAC 34 43 (tf_post (UNDISCH dot)) THENL
   [MATCH_MP_TAC dot THEN
    MP_TAC(REWRITE_RULE[x24_i32] (MATCH_MP X24_COEFF_I32
      (ASSUME `abs(a:int) + abs b <= &2 pow 24`))) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[X24_NORMALIZED_I32];
    MATCH_MP_TAC TF_COLUMNS_EXIT_N THEN ASM_REWRITE_TAC[]]);;
