(* Combine independent register projections at identical PCs and step counts.
   Each composition is justified by the deterministic ensures_n combinators. *)
needs "/work/proof/join.ml";;
needs "/work/proof/low.ml";;

let tf_pre th = List.nth (snd(strip_comb(concl th))) 1;;
let tf_post th = List.nth (snd(strip_comb(concl th))) 2;;

let TF_FROM_TAC th simp =
  MATCH_MP_TAC ENSURES_N_PRECONDITION_THM THEN EXISTS_TAC (tf_pre th) THEN
  CONJ_TAC THENL [GEN_TAC THEN BETA_TAC THEN REWRITE_TAC simp THEN
                  STRIP_TAC THEN ASM_REWRITE_TAC[]; MATCH_ACCEPT_TAC th];;

let TF_MERGE_TAC left right simp post =
  let s = `st:armstate` in
  let both = mk_abs(s,mk_conj(mk_comb(tf_post left,s),mk_comb(tf_post right,s))) in
  MATCH_MP_TAC ENSURES_N_POSTCONDITION_THM THEN EXISTS_TAC both THEN
  CONJ_TAC THENL
   [X_GEN_TAC s THEN BETA_TAC THEN post;
    MATCH_MP_TAC ENSURES_N_CONJ THEN CONJ_TAC THENL
     [TF_FROM_TAC left simp; TF_FROM_TAC right simp]];;

let TF_CUT_TAC m n pred =
  let eq = SYM(NUM_REDUCE_CONV
    (subst [mk_small_numeral m,`m:num`;mk_small_numeral n,`n:num`] `m+n:num`)) in
  GEN_REWRITE_TAC (RAND_CONV o ABS_CONV) [eq] THEN
  MATCH_MP_TAC(REWRITE_RULE[CONJ_ASSOC] ENSURES_N_TRANS_SIMPLE) THEN
  EXISTS_TAC pred THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
      MAYCHANGE_IDEMPOT_TAC; ALL_TAC]; ALL_TAC];;

let tf_emit_chain i j k scalar capture emit =
 let goal = subst [mk_small_numeral (4*i),`a:num`; mk_small_numeral (4*k),`b:num`;
        mk_small_numeral (k-i),`len:num`]
 `!pc d f g. tf_delta_range d ==>
       ensures_n arm
       (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
            read PC s = word(pc + a) /\ tf_lane 0 (tf_vec1 0 (d,f,g)) s /\
            read Q27 s = word 19807040610119340325750177791)
       (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
            read PC s = word(pc + b) /\ tf_emitted d f g s)
       (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
       (\s. len)` in
 let args = [`pc:num`;`d:int`;`f:int`;`g:int`] in
 let h = MATCH_MP (SPECL args scalar) (ASSUME `tf_delta_range d`)
 and cp = SPEC `pc:num` capture and last = SPECL args emit in
 prove(goal, REPEAT GEN_TAC THEN DISCH_TAC THEN
   TF_CUT_TAC (j-i) (k-j) (tf_pre last) THENL
    [TF_MERGE_TAC h cp [] (STRIP_TAC THEN ASM_REWRITE_TAC[]);
     MATCH_ACCEPT_TAC last]);;

let TF_BODY_CHAIN_N = tf_emit_chain 491 782 812
  TF_SCALAR_BODY_N TF_CAPTURE_BODY_N TF_EMIT_BODY_N;;
let TF_OPENING_CHAIN_N = tf_emit_chain 190 457 488
  TF_SCALAR_OPENING_N TF_CAPTURE_OPENING_N TF_EMIT_OPENING_N;;

let TF_SHIFT_ENTRY_N = prove
 (`!pc d f g.
    ensures_n arm
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + 1952) /\ tf_lane 0 (tf_vec1 0 (d,f,g)) s /\
           read Q27 s = word 19807040610119340325750177791)
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + 1964) /\ tf_lane 0 (tf_vec1 0 (d,f,g)) s /\
           read Q27 s = word 19807040610119340325750177791)
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
      (\s. 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tf_vec1;tf_encoded;tf_lane;ARITH] THEN
  ENSURES_INIT_TAC "s488" THEN ARM_STEPS_TAC TURN_FOLD_EXEC (489--491) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MONOTONE_MAYCHANGE_TAC);;

let TF_TURN_CHAIN_N = prove
 (`!pc d f g. tf_delta_range d ==>
    ensures_n arm
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + 1952) /\ tf_lane 0 (tf_vec1 0 (d,f,g)) s /\
           read Q27 s = word 19807040610119340325750177791)
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + 3248) /\ tf_emitted d f g s)
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
      (\s. 324)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let th = SPECL [`pc:num`;`d:int`;`f:int`;`g:int`] TF_SHIFT_ENTRY_N in
  TF_CUT_TAC 3 321 (tf_post th) THENL
   [MATCH_ACCEPT_TAC th; MATCH_MP_TAC TF_BODY_CHAIN_N THEN ASM_REWRITE_TAC[]]);;
