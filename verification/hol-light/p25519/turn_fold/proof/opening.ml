(* Join the first 190 instructions, the specialized first update and
   the 22 ordinary iterations. No final arithmetic is assumed here. *)
needs "/work/proof/entry.ml";;
needs "/work/proof/opening_update.ml";;
needs "/work/proof/loop.ml";;
needs "/work/proof/control.ml";;

let TF_SCALED_FG = prove
 (`!n fl gl vl sl u r v ss d.
    x24_scaled12_boundary n fl gl vl sl u r v ss d
    ==> x24_radix30 (x24_row_output u v (&0) fl gl) =
          divstep_f 12 (&1,&p_25519,&(n MOD p_25519)) /\
        x24_radix30 (x24_row_output r ss (&0) fl gl) =
          divstep_g 12 (&1,&p_25519,&(n MOD p_25519))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`;`fl:int list`;`gl:int list`;`vl:int list`;`sl:int list`;
      `u:int`;`r:int`;`v:int`;`ss:int`;`d:int`] X24_SCALED12_TO_REGULAR0) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; x24_regular_boundary; ARITH] THEN
  MESON_TAC[]);;

let TF_SCALED_SEED = prove
 (`!n. let t = (&1,&p_25519,&(n MOD p_25519)) in
        let m = divstep_mat 12 t in
    x24_scaled12_boundary n (x24_num30_limbs p_25519)
      (x24_num30_limbs (n MOD p_25519)) (x24_num30_limbs 0) (x24_num30_limbs 1)
      (&2 pow 12 * m$1$1) (&2 pow 12 * m$2$1)
      (&2 pow 12 * m$1$2) (&2 pow 12 * m$2$2) (divstep_d 12 t)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;x24_scaled12_boundary]);;

let TF_OPENING_N = prove
 (`!pc n. ensures_n arm
    (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
         read PC s = word(pc + 760) /\ tf_ready n s)
    (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
         read PC s = word(pc + 1952) /\ tf_active (tf_at n 0) s)
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
    (\s. 298)`,
  REPEAT GEN_TAC THEN
  let bd = REWRITE_RULE[LET_DEF;LET_END_DEF] (SPEC `n:num` TF_SCALED_SEED) in
  let args = butlast(tl(snd(strip_comb(concl bd)))) in
  let safe = MATCH_MP X24_SCALED12_MACHINE_SAFE bd in
  let update = MATCH_MP (SPECL (`pc:num`::args) TF_OPENING_UPDATE_N)
      (CONJ safe (CONJ (REFL `x24_num30_limbs 0`) (REFL `x24_num30_limbs 1`))) in
  let scal = MATCH_MP (SPECL [`pc:num`;`divstep_d 12 (&1,&p_25519,&(n MOD p_25519))`;
    `--divstep_f 12 (&1,&p_25519,&(n MOD p_25519))`;
    `--divstep_g 12 (&1,&p_25519,&(n MOD p_25519))`] TF_OPENING_CHAIN_N)
    (MATCH_MP (SPECL [`n:num`;`12`] TF_DELTA_RANGE) (ARITH_RULE `12 <= 588`)) in
  let next = REWRITE_RULE[LET_DEF;LET_END_DEF]
    (MATCH_MP X24_FF_SCALED12_BOUNDARY_NEGATIVE_STEP bd) in
  TF_MERGE_TAC update scal
    [tf_ready;tf_seed_lane;tf_scaled_matrix;tf_constants;LET_DEF;LET_END_DEF]
    (STRIP_TAC THEN
     ASM_REWRITE_TAC[tf_at;ITER;tf_round;tf_seed;LET_DEF;LET_END_DEF] THEN
     MATCH_MP_TAC TF_RESIDENT_LAYOUT THEN
     MAP_EVERY EXISTS_TAC [`n:num`;`0`] THEN
     CONJ_TAC THENL [MATCH_ACCEPT_TAC next;
       ASM_REWRITE_TAC[MATCH_MP TF_SCALED_FG bd; ARITH]]));;

let TF_TO_TARGET_N = prove
 (`!x n pc. n < 2 EXP 256 ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word pc /\ read X1 s = x /\ bignum_from_memory (x,4) s = n)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 1952) /\ tf_active (tf_at n 0) s)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 488)`,
  REPEAT STRIP_TAC THEN
  let first = SPECL [`pc:num`;`n:num`] TF_OPENING_N in
  TF_CUT_TAC 190 298 (tf_pre first) THENL
   [MATCH_MP_TAC TF_ENTRY_N THEN ASM_REWRITE_TAC[]; MATCH_ACCEPT_TAC first]);;

let TF_OPEN_COUNTER_N = prove
 (`!pc. ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\ read PC s = word pc)
     (\s. read X3 s = word 22)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 488)`,
  GEN_TAC THEN REWRITE_TAC[ensures_n] THEN X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN
  MP_TAC(SPEC `s:armstate` (REWRITE_RULE[ensures_n;tf_x0_counter_at]
    (SPECL [`pc:num`; `read X0 s`] TF_INITIALIZATION_X0_N_CORRECT))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EVENTUALLY_N_MONO THEN SIMP_TAC[]);;

let TF_INITIAL_N = prove
 (`!x n pc. n < 2 EXP 256 ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word pc /\ read X1 s = x /\ bignum_from_memory (x,4) s = n)
     (tf_loop_at pc n 0)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 488)`,
  REPEAT STRIP_TAC THEN
  TF_MERGE_TAC (MATCH_MP (SPECL [`x:int64`;`n:num`;`pc:num`] TF_TO_TARGET_N)
                         (ASSUME `n < 2 EXP 256`))
               (SPEC `pc:num` TF_OPEN_COUNTER_N) []
   (STRIP_TAC THEN ASM_REWRITE_TAC[tf_loop_at;ARITH]));;

let TF_TO_FINAL_N = prove
 (`!x n pc. n < 2 EXP 256 ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word pc /\ read X1 s = x /\ bignum_from_memory (x,4) s = n)
     (tf_loop_at pc n 22)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 7638)`,
  REPEAT STRIP_TAC THEN
  TF_CUT_TAC 488 7150 `tf_loop_at pc n 0` THENL
   [MATCH_MP_TAC TF_INITIAL_N THEN ASM_REWRITE_TAC[];
    MATCH_ACCEPT_TAC(SPECL [`pc:num`;`n:num`] TF_LOOP_N)]);;
