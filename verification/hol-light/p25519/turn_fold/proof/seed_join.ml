(* Connect the six decision pairs to the special seed recurrence. *)
needs "/work/proof/prefix_pairs.ml";;
needs "/work/proof/join.ml";;

let TF_PREFIX_DOUBLE = prove
 (`!n f g. n <= 10 ==>
    abs(ival(FST(tf_vec12 n (&1,f,g)))) < &2 pow 61 /\
    tf_word_step (tf_word_step (tf_vec12 n (&1,f,g))) =
      tf_vec12 (n + 2) (&1,f,g)`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[tf_vec12; tf_encoded; FST] THEN MATCH_MP_TAC TF_IVHALF THEN
    MP_TAC(SPECL [`n:num`;`&1:int`;`f:int`;`g:int`] TF12_DPACK_BOUND) THEN
    MP_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LE] (ASSUME `n <= 10`)) THEN
    INT_ARITH_TAC;
    SUBGOAL_THEN
     `tf_word_step (tf_vec12 n (&1,f,g)) = tf_vec12 (SUC n) (&1,f,g)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC TF12_WORD_STEP;
      REWRITE_TAC[ARITH_RULE `n + 2 = SUC(SUC n)`] THEN MATCH_MP_TAC TF12_WORD_STEP] THEN
    REWRITE_TAC[tf_half] THEN CONV_TAC INT_REDUCE_CONV THEN ASM_ARITH_TAC]);;

let TF_PREFIX_ZERO = prove
 (`!f g. tf_vec12 0 (&1,f,g) =
      (word 0:int64,iword(tf12_fpack 0 (&1,f,g)):int64,
                     iword(tf12_gpack 0 (&1,f,g)):int64)`,
  REWRITE_TAC[tf_vec12; tf_encoded; TF12_DPACK; tf_half] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[GSYM WORD_IWORD]);;

let TF_SEED_SCALAR_N =
 let indices = tf_prefix_indices in
 let vec j = subst[mk_small_numeral(2*j),`k:num`] `tf_vec12 k (&1,f,g)` in
 let boundary j =
   subst[mk_small_numeral (4 * List.nth indices j),`a:num`;
         mk_small_numeral(min j 2),`m:num`;vec j,`q:int64#int64#int64`]
     `\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + a) /\ tf_prefix_lane m q s` in
 let single j =
   let k = mk_small_numeral(2*j) in
   let th = MATCH_MP (SPECL [k;`f:int`;`g:int`] TF_PREFIX_DOUBLE)
             (ARITH_RULE(subst[k,`k:num`] `k <= 10`)) in
   if j = 0 then
     let step = SPECL [`pc:num`; `iword(tf12_fpack 0 (&1,f,g)):int64`;
                        `iword(tf12_gpack 0 (&1,f,g)):int64`] TF_PREFIX_PAIR0_N in
     MATCH_ACCEPT_TAC(REWRITE_RULE[GSYM TF_PREFIX_ZERO;CONJUNCT2 th;ARITH] step)
   else
     let step = MATCH_MP (SPECL [`pc:num`;vec j] (List.nth tf_prefix_pairs (j-1)))
                          (CONJUNCT1 th) in
     MATCH_ACCEPT_TAC(REWRITE_RULE[CONJUNCT2 th; ARITH] step) in
 let rec chain j =
   if j = 5 then single j else
   let left = List.nth indices (j+1) - List.nth indices j
   and right = 169 - List.nth indices (j+1) in
   let eq = SYM(NUM_REDUCE_CONV
     (subst [mk_small_numeral left,`a:num`;mk_small_numeral right,`b:num`] `a+b:num`)) in
   GEN_REWRITE_TAC (RAND_CONV o ABS_CONV) [eq] THEN
   MATCH_MP_TAC(REWRITE_RULE[CONJ_ASSOC] ENSURES_N_TRANS_SIMPLE) THEN
   EXISTS_TAC (boundary (j+1)) THEN
   CONJ_TAC THENL
    [CONJ_TAC THENL
      [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
       MAYCHANGE_IDEMPOT_TAC; single j];
     chain (j+1)] in
 prove
 (`!pc f g. ensures_n arm
       (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
            read PC s = word(pc + 108) /\ tf_prefix_lane 0 (tf_vec12 0 (&1,f,g)) s)
       (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
            read PC s = word(pc + 676) /\ tf_prefix_lane 2 (tf_vec12 12 (&1,f,g)) s)
       (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
       (\s. 142)`, REPEAT GEN_TAC THEN chain 0);;
