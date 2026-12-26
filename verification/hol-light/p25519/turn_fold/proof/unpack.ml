(* Extract the negative matrix from the two biased scalar words.
   The scalar rounding idiom and the SIMD sign-bit addition agree. *)
needs "/work/proof/packed.ml";;

let TF_LOW_COEFFICIENT = prove
 (`!x:int64.
    word_ishr (word_shl x 26) 39 =
    (word_sxfrom 24 (word_subword x (13,25)):int64)`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let TF_HIGH_COEFFICIENT = prove
 (`!x:int64.
    word_ishr (word_add (word_ishr x 37) (word 1)) 1 =
    word_add (word_ishr x 38)
     (word_ushr (word_sxfrom 24 (word_subword x (13,25)):int64) 63)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `word_ushr (word_sxfrom 24 (word_subword x (13,25)):int64) 63 =
     word_and (word_ishr (x:int64) 37) (word 1)`
  SUBST1_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  REWRITE_TAC[WORD_AND_1_BITVAL; GSYM(REWRITE_RULE[ARITH]
    (SPECL [`x:int64`;`37`;`1`] (INST_TYPE [`:64`,`:N`] WORD_ISHR_COMPOSE)))] THEN
  ABBREV_TAC `t = word_ishr (x:int64) 37` THEN
  SUBGOAL_THEN `ival(word_add t (word 1):int64) = ival t + &1`
  ASSUME_TAC THENL
   [REWRITE_TAC[IVAL_IWORD_GALOIS; DIMINDEX_64; ARITH; IWORD_INT_ADD;
                GSYM WORD_IWORD; IWORD_IVAL] THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[IVAL_WORD_ISHR] THEN
    MP_TAC(ISPEC `x:int64` IVAL_BOUND) THEN
    MP_TAC(SPECL [`ival(x:int64)`;`(&2:int) pow 37`] INT_DIVISION) THEN
    REWRITE_TAC[DIMINDEX_64; ARITH] THEN INT_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[word_ishr; WORD_IWORD; GSYM IWORD_INT_ADD;
                  INT_POW_1; GSYM IVAL_REM_2] THEN
  AP_TERM_TAC THEN
  MP_TAC(SPECL [`ival(t:int64)`; `&2:int`] INT_DIVISION) THEN
  MP_TAC(SPECL [`ival(t:int64) + &1`; `&2:int`] INT_DIVISION) THEN
  DISJ_CASES_THEN SUBST1_TAC (SPEC `ival(t:int64)` INT_REM_2_CASES) THEN
  INT_ARITH_TAC);;

let TF_INSERT_HALVES = prove
 (`!q:int128. !h:int64.
    word_insert q (64,64) h = (word_join h (word_subword q (0,64):int64):int128)`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST);;

let tf_unpack_input = new_definition
 `tf_unpack_input d f g (s:armstate) <=>
    read X4 s = word_add (iword(x24_fvec2 12 (d,f,g))) (word 4096) /\
    read X5 s = word_add (iword(x24_gvec2 12 (d,f,g))) (word 4096) /\
    word_subword (read Q21 s) (0,64) = read X4 s`;;

let tf_captured_products = new_definition
 `tf_captured_products d f g (a:int64) (b:int64) (s:armstate) <=>
   let m = x24_mat2 12 (d,f,g) in
   read Q18 s = x24_pack4 (--(m$1$1)) (--(m$2$1)) (--(m$1$2)) (--(m$2$2)) /\
   read X10 s = word_add (word_mul (iword(--(m$1$2))) b)
                         (word_mul (iword(--(m$1$1))) a) /\
   read X16 s = word_add (word_mul (iword(--(m$2$2))) b)
                         (word_mul (iword(--(m$2$1))) a)`;;

let tf_products_goal off =
 subst [mk_small_numeral (4*off),`start:num`;
        mk_small_numeral (4*(off+24)),`finish:num`]
 `!pc d f g a b. ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + start) /\
          tf_unpack_input d f g s /\ read X9 s = a /\ read X13 s = b)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + finish) /\ tf_captured_products d f g a b s)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 24)`;;

let TF_PRODUCTS_TAC off =
  REPEAT GEN_TAC THEN REWRITE_TAC[tf_unpack_input; tf_captured_products;
                                  LET_DEF; LET_END_DEF; x24_pack4] THEN
  ENSURES_INIT_TAC "sstart" THEN
  ARM_VSTEPS_TAC TURN_FOLD_EXEC ((off+1)--(off+24)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONJ_TAC THENL [ALL_TAC; MONOTONE_MAYCHANGE_TAC] THEN
  ASM_SIMP_TAC[TF_INSERT_HALVES; TF_HIGH_COEFFICIENT; X24_ROW_UNPACK] THEN
  CONV_TAC(X24_SIMD_SIMPLIFY_CONV []) THEN
  REWRITE_TAC[TF_LOW_COEFFICIENT; X24_ROW_UNPACK; X24_SUBWORD_IWORD_64_32] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE;;

let TF_BODY_PRODUCTS_N = prove(tf_products_goal 782,TF_PRODUCTS_TAC 782);;
let TF_OPEN_PRODUCTS_N = prove(tf_products_goal 457,TF_PRODUCTS_TAC 457);;
