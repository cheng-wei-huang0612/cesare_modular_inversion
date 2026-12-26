(* Control, write footprint, return and exact dynamic step count.
   The arithmetic value of the stored result is a separate obligation. *)
needs "/work/proof/stores.ml";;

let TF_STORE_AND_RET_N = prove
 (`!pc z ra. nonoverlapping (word pc,4616) (z,32) ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4604) /\ read X0 s = z /\ read X30 s = ra)
     (\s. read PC s = ra)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(z,32)])
     (\s. 3)`,
  REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s1151" THEN
  ARM_STEPS_TAC TURN_FOLD_EXEC (1152--1154) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MONOTONE_MAYCHANGE_TAC);;

let TF_BEFORE_STORE_N =
 let raw = prove
 (`!pc z. ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word pc /\ read X0 s = z)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4604) /\ read X0 s = z)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 7638 + 338)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[CONJ_ASSOC] ENSURES_N_TRANS_SIMPLE) THEN
  EXISTS_TAC `\s. tf_x0_counter_at pc 3252 z 0 s` THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
      MAYCHANGE_IDEMPOT_TAC;
      MATCH_ACCEPT_TAC(SPECL [`pc:num`;`z:int64`] TF_ENTRY_TO_FINAL_X0_N_CORRECT)];
    MATCH_MP_TAC ENSURES_N_PRECONDITION_THM THEN
    EXISTS_TAC `\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
                     read PC s = word(pc + 3252) /\ read X0 s = z` THEN
    CONJ_TAC THENL [SIMP_TAC[tf_x0_counter_at]; MATCH_ACCEPT_TAC
      (SPECL [`pc:num`;`z:int64`] TF_FINAL_FAST_PC_N_CORRECT)]]) in
  REWRITE_RULE[ARITH] raw;;

let TF_BEFORE_STORE_LR_N = prove
 (`!pc z ra. ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word pc /\ read X0 s = z /\ read X30 s = ra)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4604) /\ read X0 s = z /\ read X30 s = ra)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 7976)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ::
              !simulation_precanon_thms) THEN
  ENSURES_FORGET_COMPONENTS_TAC [`X30`] THEN
  MP_TAC(SPECL [`pc:num`;`z:int64`] TF_BEFORE_STORE_N) THEN
  REWRITE_TAC(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ::
              !simulation_precanon_thms));;

let TURN_FOLD_SUBROUTINE_STEPS =
 let raw = prove
 (`!pc z ra. nonoverlapping (word pc,4616) (z,32) ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word pc /\ read X0 s = z /\ read X30 s = ra)
     (\s. read PC s = ra)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(z,32)])
     (\s. 7976 + 3)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[CONJ_ASSOC] ENSURES_N_TRANS_SIMPLE) THEN
  EXISTS_TAC `\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
                   read PC s = word(pc + 4604) /\ read X0 s = z /\ read X30 s = ra` THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
      MAYCHANGE_IDEMPOT_TAC;
      MATCH_MP_TAC ENSURES_N_FRAME_SUBSUMED THEN
      EXISTS_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events]` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        SUBSUMED_MAYCHANGE_TAC;
        MATCH_ACCEPT_TAC(SPECL [`pc:num`;`z:int64`;`ra:int64`] TF_BEFORE_STORE_LR_N)]];
    MATCH_MP_TAC TF_STORE_AND_RET_N THEN ASM_REWRITE_TAC[]]) in
  REWRITE_RULE[ARITH] raw;;
