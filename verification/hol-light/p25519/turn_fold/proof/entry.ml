(* Two projections of the same prefix, starting at the reduced integer. *)
needs "/work/proof/merge.ml";;
needs "/work/proof/seed_tail.ml";;
needs "/work/proof/radix.ml";;

let TF_SEED_BITS = prove
 (`!a b c d:int64.
   iword(tf12_gpack 0 (&1,--(&p_25519),-- &(bignum_of_wordlist [a;b;c;d]))) =
    word_or (word_and (word_neg a) (word 68719476735))
            (word 13835058055282163712)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJUNCT1 TF12_GPACK; IWORD_INT_SUB] THEN
  SUBGOAL_THEN
   `iword(-- &(bignum_of_wordlist [a;b;c;d]) rem &2 pow 36):int64 =
     word_and (word_neg a) (word 68719476735)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM (REWRITE_RULE[ARITH]
     (MATCH_MP (SPECL [`x:int`;`36`] X24_WORD_AND_IWORD_MASK)
               (ARITH_RULE `36 < 63`))); IWORD_INT_NEG; GSYM WORD_IWORD;
               bignum_of_wordlist] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [GSYM VAL_EQ] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_MULT_ADD] THEN
    MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[VAL_BOUND_64];
    REWRITE_TAC[INT_REDUCE_CONV `(&2:int) pow 62`; GSYM WORD_IWORD;
      WORD_RULE `word_sub x y = word_add x (word_neg y)`] THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
    MATCH_MP_TAC WORD_ADD_OR THEN BITBLAST_TAC]);;

let tf_reduced = new_definition
 `tf_reduced n (s:armstate) <=>
   bignum_of_wordlist [read X10 s; read X2 s; read X13 s;
                       word_and (read X14 s) (word 9223372036854775807)] = n MOD p_25519 /\
   read X4 s = word 18446181123756130323 /\
   read X5 s = word_or (word_and (word_neg (read X10 s)) (word 68719476735))
                       (word 13835058055282163712) /\
   read X7 s = word 68719476736 /\
   read Q27 s = word 340282366920938463463374607431768211455 /\
   read Q28 s = word 1329227916866238350086128051511361535 /\
   read Q31 s = word 1505335088121510551759420915731`;;

let TF_REDUCED_LANE = prove
 (`!n s. tf_reduced n s ==>
     tf_prefix_lane 0 (tf_vec12 0 (&1,--(&p_25519),-- &(n MOD p_25519))) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tf_reduced; TF_PREFIX_ZERO;tf_prefix_lane; ARITH] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[TF_SEED_BITS; CONJUNCT1 TF12_FPACK] THEN
  REWRITE_TAC[p_25519] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[IWORD_INT_NEG; GSYM WORD_IWORD] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV));;

let tf_seed_lane = new_definition
 `tf_seed_lane n s <=>
    let t = (&1,&p_25519,&(n MOD p_25519)) in
    tf_scaled_matrix (divstep_mat 12 t) s /\
    tf_lane 0 (tf_vec1 0 (divstep_d 12 t,--divstep_f 12 t,--divstep_g 12 t)) s`;;

let TF_REDUCED_SCALAR_N = prove
 (`!pc n. ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 108) /\ tf_reduced n s)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 760) /\ tf_seed_lane n s)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 163)`,
  REPEAT GEN_TAC THEN
  let odd = prove(`&p_25519 rem &2 = &1:int`,
    REWRITE_TAC[p_25519] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV) in
  let tail = MATCH_MP (SPECL [`pc:num`;`&p_25519:int`;
             `&(n MOD p_25519):int`] TF_SEED_TAIL_N) odd in
  let start = SPECL [`pc:num`;`--(&p_25519):int`;`-- &(n MOD p_25519):int`]
      TF_SEED_SCALAR_N in
  TF_CUT_TAC 142 21 (tf_pre tail) THENL
   [MATCH_MP_TAC ENSURES_N_PRECONDITION_THM THEN EXISTS_TAC(tf_pre start) THEN
    CONJ_TAC THENL [SIMP_TAC[TF_REDUCED_LANE]; MATCH_ACCEPT_TAC start];
    REWRITE_TAC[tf_seed_lane;LET_DEF;LET_END_DEF] THEN MATCH_ACCEPT_TAC tail]);;

let TF_REDUCED_RADIX_N = prove
 (`!pc n. ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 108) /\ tf_reduced n s)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 760) /\
          tf_fg_layout (x24_num30_limbs p_25519) (x24_num30_limbs (n MOD p_25519)) s /\
          tf_constants s /\ read X3 s = word 22)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 163)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures_n; tf_reduced] THEN
  X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN
  UNDISCH_TAC `bignum_of_wordlist [read X10 s; read X2 s; read X13 s;
                       word_and (read X14 s) (word 9223372036854775807)] = n MOD p_25519` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC (SPEC `s:armstate` (REWRITE_RULE[ensures_n]
    (SPECL [`pc:num`;`read X10 s`;`read X2 s`;`read X13 s`;`read X14 s`] TF_RADIX_N))) THEN
  ASM_REWRITE_TAC[]);;

let tf_ready = new_definition
 `tf_ready n s <=>
    tf_fg_layout (x24_num30_limbs p_25519) (x24_num30_limbs (n MOD p_25519)) s /\
    tf_constants s /\ tf_seed_lane n s`;;

let TF_ENTRY_N = prove
 (`!pc n x. n < 2 EXP 256 ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word pc /\ read X1 s = x /\ bignum_from_memory (x,4) s = n)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 760) /\ tf_ready n s)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 190)`,
  REPEAT STRIP_TAC THEN
  let rad = SPECL [`pc:num`;`n:num`] TF_REDUCED_RADIX_N and
      decs = SPECL [`pc:num`;`n:num`] TF_REDUCED_SCALAR_N in
  TF_CUT_TAC 27 163 (tf_pre rad) THENL
   [REWRITE_TAC[tf_reduced] THEN MATCH_MP_TAC TF_REDUCTION_SEED_N_CORRECT THEN
    ASM_REWRITE_TAC[];
    TF_MERGE_TAC rad decs [] (STRIP_TAC THEN ASM_REWRITE_TAC[tf_ready])]);;
