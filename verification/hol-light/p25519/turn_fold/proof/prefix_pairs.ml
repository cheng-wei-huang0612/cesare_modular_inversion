(* Special handling for the first two decisions. k starts at zero,
   and the second decision sees k equal to either zero or one. *)
needs "/work/proof/seed.ml";;
needs "/work/proof/scalar.ml";;

let tf_prefix_lane = define
 `tf_prefix_lane m (k:int64,f:int64,g:int64) (s:armstate) <=>
    read X7 s = word 68719476736 /\
    read X4 s = f /\ (m = 0 \/ read X6 s = k) /\
    (if m = 0 then read X5 s = g
     else if m = 1 then word_ishr (read X5 s) 1 = g
     else word_ishr (read X11 s) 1 = g)`;;

let TF_PREFIX_PAIR0_N = prove
 (`!pc f g. ensures_n arm
       (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
            read PC s = word(pc + 108) /\ tf_prefix_lane 0 (word 0,f,g) s)
       (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
            read PC s = word(pc + 248) /\
            tf_prefix_lane 1 (tf_word_step (tf_word_step (word 0,f,g))) s)
       (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
       (\s. 35)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tf_prefix_lane; ARITH] THEN
  ENSURES_INIT_TAC "s27" THEN
  ARM_QUICKSTEPS_TAC TURN_FOLD_EXEC
    (`read X14 (s:armstate) = (x:int64)` :: TF_PAIR_PATS) (28--62) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[WORD_SUB_0; X24_COND_SIMPLE; VAL_WORD_AND_2_ISHR;
        tf_word_step; LET_DEF; LET_END_DEF; tf_signed_f; tf_prefix_lane; ARITH] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONJ_TAC THENL [ALL_TAC; MONOTONE_MAYCHANGE_TAC] THEN
  REWRITE_TAC[WORD_AND_1; WORD_RULE `word_sub x y = word_add x (word_neg y)`] THEN
  BOOL_CASES_TAC `bit 0 (g:int64)` THEN
  REWRITE_TAC[WORD_ADD_0; WORD_NEG_0; WORD_NEG_NEG; IVAL_WORD_0; IVAL_WORD_1;
              DIMINDEX_64; VAL_WORD_0; VAL_WORD_1; ARITH; INT_ARITH `&0:int >= &0`;
              INT_ARITH `&1:int >= &0`; VAL_WORD_AND_2_ISHR] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[WORD_NEG_0; WORD_ADD_0] THEN
  CONV_TAC WORD_BLAST);;

let tf_prefix_pair i j m =
 let goal = subst [mk_small_numeral (4*i),`a:num`; mk_small_numeral (4*j),`b:num`;
         mk_small_numeral (j-i),`len:num`; mk_small_numeral m,`m:num`]
   `!pc q. abs (ival(FST q)) < &2 pow 61 ==>
      ensures_n arm
       (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
            read PC s = word(pc + a) /\ tf_prefix_lane m q s)
       (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
            read PC s = word(pc + b) /\
            tf_prefix_lane 2 (tf_word_step (tf_word_step q)) s)
       (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
       (\s. len)` in
 prove(goal,
  REWRITE_TAC[FORALL_PAIR_THM; FST; tf_prefix_lane; ARITH] THEN
  MAP_EVERY X_GEN_TAC [`pc:num`;`k:int64`;`f:int64`;`g:int64`] THEN
  DISCH_TAC THEN ENSURES_INIT_TAC "senter" THEN
  ABBREV_TAC (if m = 1 then `gg = read X5 senter` else `gg = read X11 senter`) THEN
  ARM_QUICKSTEPS_TAC TURN_FOLD_EXEC TF_PAIR_PATS ((i+1)--j) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[WORD_SUB_0; X24_COND_SIMPLE; VAL_WORD_AND_2_ISHR; TF_ADJUST;
                  tf_word_step; LET_DEF; LET_END_DEF; tf_prefix_lane; ARITH] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONJ_TAC THENL [ALL_TAC; MONOTONE_MAYCHANGE_TAC] THEN
  TF_PAIR_REDUCE_TAC);;

let tf_prefix_indices = [27;62;91;115;134;151;169];;

let tf_prefix_pairs = map (fun i ->
  tf_prefix_pair (List.nth tf_prefix_indices i) (List.nth tf_prefix_indices (i+1))
    (if i = 1 then 1 else 2)) (1--5);;
