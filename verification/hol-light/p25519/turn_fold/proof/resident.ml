needs "/work/model/layout.ml";;
(* At the branch target a delayed matrix acts on the resident rows.
   Low inputs in the scalar registers already refer to the resulting F/G. *)
needs "/work/proof/merge.ml";;
needs "/work/arithmetic/rounds.ml";;

let tf_active = define
 `tf_active (fl,gl,vl,sl,u,r,v,ss,d) (st:armstate) <=>
    x24_register_layout fl gl vl sl st /\ tf_constants st /\
    tf_delayed_matrix u r v ss st /\
    tf_lane 0 (tf_vec1 0
      (d,--x24_radix30(x24_row_output u v (&0) fl gl),
         --x24_radix30(x24_row_output r ss (&0) fl gl))) st`;;

let TF_DELTA_RANGE = prove
 (`!n i. i <= 588 ==>
    tf_delta_range (divstep_d i (&1,&p_25519,&(n MOD p_25519)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tf_delta_range] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`i:num`;`&1:int`;`&p_25519:int`;`&(n MOD p_25519):int`]
                 DIVSTEP_D_BOUND) THEN
    MP_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LE] (ASSUME `i <= 588`)) THEN
    INT_ARITH_TAC;
    MATCH_MP_TAC TF_ODD_NEXT THEN REWRITE_TAC[tf_half] THEN
    CONV_TAC INT_REDUCE_CONV]);;

let TF_RESIDENT_DELTA = prove
 (`!n i fl gl vl sl u r v ss d. i <= 23 /\
      x24_regular_boundary n i fl gl vl sl u r v ss d
      ==> tf_delta_range d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x24_regular_boundary; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TF_DELTA_RANGE THEN
  ASM_ARITH_TAC);;

let TF_RESIDENT_LAYOUT = prove
 (`!n i fl gl vl sl u r v ss d st.
    x24_regular_boundary n i fl gl vl sl u r v ss d /\
    x24_register_layout fl gl vl sl st /\ tf_constants st /\
    tf_emitted (divstep_d (12 + 24 * i) (&1,&p_25519,&(n MOD p_25519)))
               (--x24_radix30 fl) (--x24_radix30 gl) st
    ==> tf_active (fl,gl,vl,sl,u,r,v,ss,d) st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tf_active] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[x24_regular_boundary;LET_DEF;LET_END_DEF]
    (ASSUME `x24_regular_boundary n i fl gl vl sl u r v ss d`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `x24_radix30 fl rem &2 = &1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[X24_GLOBAL_F_ODD]; ALL_TAC] THEN
  MP_TAC(SPECL [`divstep_d (12 + 24 * i) (&1,&p_25519,&(n MOD p_25519))`;
   `fl:int list`;`gl:int list`;`vl:int list`;`sl:int list`;`st:armstate`]
    TF_EMITTED_LANE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
     ASM_MESON_TAC[x24_radix30_normalized;ARITH_RULE `0 < 8`]);
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;REWRITE_RULE[LET_DEF;LET_END_DEF]
                         X24_FF_GLOBAL_NEGATIVE_BATCH]]);;

let TF_PREVIOUS_D = prove
 (`!n i fl gl vl sl u r v ss d.
    x24_regular_boundary n i fl gl vl sl u r v ss d ==>
    divstep_d (12 + 24 * (i + 1)) (&1,&p_25519,&(n MOD p_25519)) = d`,
  REWRITE_TAC[x24_regular_boundary;LET_DEF;LET_END_DEF;
              ARITH_RULE `12 + 24 * (i + 1) = 24 + (12 + 24 * i)`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let TF_ROUND_N = prove
 (`!pc n i q. i < 23 /\ tf_resident n i q ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 1952) /\ tf_active q s)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 3248) /\ tf_active (tf_round q) s)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 324)`,
  REWRITE_TAC[FORALL_PAIR_THM;tf_resident] THEN
  MAP_EVERY X_GEN_TAC [`pc:num`;`n:num`;`i:num`;`fl:int list`;`gl:int list`;
    `vl:int list`;`sl:int list`;`u:int`;`r:int`;`v:int`;`ss:int`;`d:int`] THEN
  STRIP_TAC THEN
  let bd = ASSUME `x24_regular_boundary n i fl gl vl sl u r v ss d` in
  let lt = ASSUME `i < 23` in
  let safe = MATCH_MP X24_REGULAR_BOUNDARY_MACHINE_SAFE bd
  and delta = MATCH_MP TF_RESIDENT_DELTA
     (CONJ (MATCH_MP (ARITH_RULE `i < 23 ==> i <= 23`) lt) bd) in
  let update = MATCH_MP (SPECL [`pc:num`;`fl:int list`;`gl:int list`;
    `vl:int list`;`sl:int list`;`u:int`;`r:int`;`v:int`;`ss:int`] TF_TURN_UPDATE_N) safe
  and scal = MATCH_MP (SPECL [`pc:num`;`d:int`;
    `--x24_radix30 (x24_row_output u v (&0) fl gl)`;
    `--x24_radix30 (x24_row_output r ss (&0) fl gl)`] TF_TURN_CHAIN_N) delta in
  let next = REWRITE_RULE[LET_DEF;LET_END_DEF]
    (MATCH_MP X24_FF_REGULAR_BOUNDARY_NEGATIVE_STEP (CONJ lt bd)) in
  TF_MERGE_TAC update scal [tf_active; tf_constants]
    (STRIP_TAC THEN ASM_REWRITE_TAC[tf_round;LET_DEF;LET_END_DEF] THEN
     MATCH_MP_TAC TF_RESIDENT_LAYOUT THEN
     MAP_EVERY EXISTS_TAC [`n:num`;`i + 1`] THEN
     ASM_REWRITE_TAC[next;MATCH_MP TF_PREVIOUS_D bd]));;
