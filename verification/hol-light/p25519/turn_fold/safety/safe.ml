(* Public-event functions with the s2n-bignum safety postcondition. *)
needs "/work/safety/return.ml";;
needs "/work/safety/bounds.ml";;

let tf_safe_goal =
 `?f_events. !e z x pc.
    nonoverlapping (word pc,4616) (z,8 * 4) ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word pc /\ C_ARGUMENTS [z;x] s /\ read events s = e)
     (\s. read PC s = word(pc + 4612) /\
          ?e2. read events s = APPEND e2 e /\ e2 = f_events z x pc /\
               memaccess_inbounds e2 [(x,8 * 4)] [(z,8 * 4)])
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bignum(z,4)])`;;

let tf_subroutine_safe_goal =
 `?f_events. !e z x pc ra.
    nonoverlapping (word pc,4616) (z,8 * 4) ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word pc /\ read X30 s = ra /\
          C_ARGUMENTS [z;x] s /\ read events s = e)
     (\s. read PC s = ra /\
          ?e2. read events s = APPEND e2 e /\ e2 = f_events z x pc ra /\
               memaccess_inbounds e2 [(x,8 * 4)] [(z,8 * 4)])
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bignum(z,4)])`;;

let TF_SAFE_TAC trace steps bound witness =
  REWRITE_TAC[ARITH;C_ARGUMENTS] THEN REPEAT STRIP_TAC THEN
  let th = MATCH_MP trace (ASSUME `nonoverlapping (word pc:int64,4616) (z:int64,32)`) in
  let args = snd(strip_comb(concl th)) in
  MATCH_MP_TAC ENSURES_N_ENSURES THEN EXISTS_TAC steps THEN
  MATCH_MP_TAC ENSURES_N_POSTCONDITION_THM THEN EXISTS_TAC (List.nth args 2) THEN
  CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC witness THEN ASM_REWRITE_TAC[bound];
    MATCH_MP_TAC ENSURES_N_FRAME_SUBSUMED THEN EXISTS_TAC (List.nth args 3) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; bignum; ARITH] THEN
      SUBSUMED_MAYCHANGE_TAC;
      MATCH_MP_TAC ENSURES_N_PRECONDITION_THM THEN EXISTS_TAC (List.nth args 1) THEN
      CONJ_TAC THENL [GEN_TAC THEN MESON_TAC[]; MATCH_ACCEPT_TAC th]]];;

let TURN_FOLD_SAFE = prove
 (tf_safe_goal,
  EXISTS_TAC `\z x pc. tf_body_trace pc x z` THEN
  TF_SAFE_TAC (SPECL [`pc:num`;`x:int64`;`z:int64`;`e:uarch_event list`] TURN_FOLD_TRACE_N)
    `\s:armstate. 7978` TF_BODY_INBOUNDS `tf_body_trace pc x z`);;

let TURN_FOLD_SUBROUTINE_SAFE = prove
 (tf_subroutine_safe_goal,
  EXISTS_TAC `\z x pc ra. tf_trace pc x z ra` THEN
  TF_SAFE_TAC (SPECL [`pc:num`;`x:int64`;`z:int64`;`e:uarch_event list`;`ra:int64`]
    TURN_FOLD_SUBROUTINE_TRACE_N) `\s:armstate. 7979` TF_INBOUNDS `tf_trace pc x z ra`);;
