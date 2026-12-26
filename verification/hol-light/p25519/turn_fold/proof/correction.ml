(* The negative path subtracts 19 and toggles bit 255. *)
needs "/work/model/machine_code.ml";;
needs "/work/arithmetic/correction.ml";;
needs "/work/arithmetic/last.ml";;

let TF_CORRECTION_WORDS_N = prove
 (`!pc a b c d.
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4580) /\
          read X16 s = a /\ read X11 s = b /\ read X12 s = c /\
          read X14 s = d /\ read X10 s = word_ishr d 63 /\
          read X15 s = word 18446744073709551597)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4604) /\
          [read X8 s;read X3 s;read X12 s;read X5 s] =
          x24_ff_canonical4 [a;b;c;d])
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 6)`,
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s1145" THEN
  ARM_STEPS_TAC TURN_FOLD_EXEC (1146--1151) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[x24_ff_canonical4; x24_ff_add4; x24_ff_adc; x24_ff_adc_flag;
              LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[X24_FF_ISHR63] THEN
  BOOL_CASES_TAC `bit 63 (d:int64)` THEN REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
  REWRITE_TAC[WORD_XOR_0; WORD_ADD_0; ADD_CLAUSES; WORD_ADD_ASSOC; NOT_LT] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MONOTONE_MAYCHANGE_TAC);;

let TF_CORRECTION_N = prove
 (`!pc a b c d y.
    abs y < &p_25519 /\
    (&(bignum_of_wordlist [a;b;c;d]) == y) (mod (&2 pow 256))
    ==> ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4580) /\
          read X16 s = a /\ read X11 s = b /\ read X12 s = c /\
          read X14 s = d /\ read X10 s = word_ishr d 63 /\
          read X15 s = word 18446744073709551597)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4604) /\
          bignum_of_wordlist [read X8 s;read X3 s;read X12 s;read X5 s] =
          tf_canonical y)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 6)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_N_POSTCONDITION_THM THEN
  EXISTS_TAC `\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4604) /\
          [read X8 s;read X3 s;read X12 s;read X5 s] =
          x24_ff_canonical4 [a;b;c;d]` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`[a;b;c;d]:int64 list`;`y:int`] X24_FF_CANONICAL4_CORRECT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[LENGTH; ARITH] THEN ASM_INT_ARITH_TAC;
      REWRITE_TAC[tf_canonical; x24_ff_canonical] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[NUM_OF_INT_OF_NUM]];
    MATCH_ACCEPT_TAC(SPECL [`pc:num`;`a:int64`;`b:int64`;`c:int64`;`d:int64`]
     TF_CORRECTION_WORDS_N)]);;
