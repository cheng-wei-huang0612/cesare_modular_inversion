(* Repack the 12-step result. The seed matrix is scaled by 2^12. *)
needs "/work/arithmetic/seed_coefficients.ml";;
needs "/work/proof/seed_join.ml";;
needs "/work/proof/capture.ml";;

let tf_scaled_matrix = new_definition
 `tf_scaled_matrix (m:int^2^2) s <=>
   x24_matrix_layout (&2 pow 12 * m$1$1) (&2 pow 12 * m$2$1)
                     (&2 pow 12 * m$1$2) (&2 pow 12 * m$2$2) s`;;

let TF_SEED_TAIL_N = prove
 (`!pc f g. f rem &2 = &1 ==>
    ensures_n arm
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + 676) /\
           tf_prefix_lane 2 (tf_vec12 12 (&1,--f,--g)) s)
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + 760) /\
           tf_scaled_matrix (divstep_mat 12 (&1,f,g)) s /\
           tf_lane 0 (tf_vec1 0 (divstep_d 12 (&1,f,g),--divstep_f 12 (&1,f,g),
                                  --divstep_g 12 (&1,f,g))) s)
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
      (\s. 21)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tf_prefix_lane;tf_vec12;tf_encoded;ARITH] THEN
  ENSURES_INIT_TAC "s169" THEN ABBREV_TAC `gg = read X11 s169` THEN
  ARM_VSTEPS_TAC TURN_FOLD_EXEC (170--190) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[tf_scaled_matrix;tf_lane;tf_vec1;tf_encoded;
              x24_matrix_layout;x24_pack4;CONJUNCT1 X24_DVEC1;ARITH] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONJ_TAC THENL [ALL_TAC; MONOTONE_MAYCHANGE_TAC] THEN
  REWRITE_TAC[GSYM (REWRITE_RULE[ARITH] tf12_fword);
              WORD_RULE `word_add (word 68719476736) (x:int64) = word_add x (word 68719476736)`;
              GSYM (REWRITE_RULE[ARITH] tf12_gword); TF_CMP_AFTER_ADD; X12_INSERT64_JOIN] THEN
  CONV_TAC(DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  let odd = ASSUME `f rem &2 = &1:int` in
  let a = [`&1:int`;`f:int`;`g:int`] in
  let l = MATCH_MP (SPECL a TF_PREFIX_LOOKAHEAD) odd and
      neg = REWRITE_RULE[LET_DEF;LET_END_DEF]
        (MATCH_MP (SPECL a TF_NEGATIVE_36) odd) in
  let packs = SPECL [`divstep_d 12 (&1,f,g)`;
          `--divstep_f 12 (&1,f,g)`;`--divstep_g 12 (&1,f,g)`] X24_FF_PACK_SCALAR_INPUT in
  REWRITE_TAC[GSYM(INT_REDUCE_CONV `(&2:int) pow 49`);
              GSYM(INT_REDUCE_CONV `(&2:int) pow 50`);
              REWRITE_RULE[LET_DEF;LET_END_DEF] TF12_LOHI;
              CONJUNCT1 neg; CONJUNCT1(CONJUNCT2 neg);
              l;packs;tf_signed_f;COND_SWAP;X24_SUBWORD_IWORD_64_32;
              WORD_RULE `word_sub (word 0) (iword(--x):int32) = iword x`;
              WORD_SHL_IWORD; INT_ARITH `&64 * &2 pow 12 * (x:int) = &2 pow 18 * x`;
              WORD_AND_1_BITVAL;VAL_WORD_BITVAL; BITVAL_EQ_0]);;
