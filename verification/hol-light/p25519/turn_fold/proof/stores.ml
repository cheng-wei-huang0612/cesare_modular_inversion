needs "/work/proof/control.ml";;

let TF_FINAL_FAST_PC_N_CORRECT = prove
 (`!pc z.
      ensures_n arm
       (\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
             read PC st = word (pc + 3252) /\ read X0 st = z)
       (\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
             read PC st = word (pc + 4604) /\ read X0 st = z)
       (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
       (\st. 338)`,
  REPEAT GEN_TAC THEN
  ARM_QUICKSIM_TAC TURN_FOLD_EXEC [`read X0 s = z`] (814--1151) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MONOTONE_MAYCHANGE_TAC);;

let TF_FINAL_STORES_N_CORRECT = prove
 (`!pc z a b c d.
      nonoverlapping (word pc,4616) (z,32)
      ==> ensures_n arm
           (\st. aligned_bytes_loaded st (word pc)
                  turn_fold_mc /\
                 read PC st = word (pc + 4604) /\
                 read X0 st = z /\ read X8 st = a /\ read X3 st = b /\
                 read X12 st = c /\ read X5 st = d)
           (\st. aligned_bytes_loaded st (word pc)
                  turn_fold_mc /\
                 read PC st = word (pc + 4612) /\ read X0 st = z /\
                 bignum_from_memory (z,4) st =
                   bignum_of_wordlist [a;b;c;d])
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(z,32)])
           (\st. 2)`,
  REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s1151" THEN
  ARM_STEPS_TAC TURN_FOLD_EXEC [1152;1153] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV)) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    MONOTONE_MAYCHANGE_TAC]);;

let TF_FINAL_EXISTS_PRE = prove
 (`!(step:S->S->bool) (P:A->S->bool) (Q:S->bool)
      (C:S->S->bool) (fn:S->num).
      (!a:A. ensures_n step (P a) Q C fn)
      ==> ensures_n step (\s. ?a:A. P a s) Q C fn`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures_n] THEN DISCH_TAC THEN
  X_GEN_TAC `s:S` THEN DISCH_THEN(X_CHOOSE_TAC `a:A`) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`;`s:S`]) THEN ASM_REWRITE_TAC[]);;

let TF_FINAL_STORES_VALUE_N_CORRECT = prove
 (`!pc z m. nonoverlapping(word pc,4616)(z,32) ==>
    ensures_n arm
     (\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
           read PC st=word(pc+4604) /\ read X0 st=z /\
           bignum_of_wordlist [read X8 st;read X3 st;read X12 st;read X5 st]=m)
     (\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
           read PC st=word(pc+4612) /\ bignum_from_memory(z,4)st=m)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(z,32)])
     (\st.2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_N_PRECONDITION_THM THEN
  EXISTS_TAC
   `\st. ?a b c d.
      (aligned_bytes_loaded st (word pc) turn_fold_mc /\
       read PC st=word(pc+4604) /\ read X0 st=z /\
       read X8 st=a /\ read X3 st=b /\ read X12 st=c /\ read X5 st=d) /\
      bignum_of_wordlist [a;b;c;d]=m` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN MESON_TAC[];
    REPLICATE_TAC 4
     (MATCH_MP_TAC TF_FINAL_EXISTS_PRE THEN GEN_TAC THEN BETA_TAC) THEN
    ASM_CASES_TAC `bignum_of_wordlist [a:int64;b;c;d]=m` THEN
    ASM_REWRITE_TAC[ENSURES_N_TRIVIAL] THEN
    MATCH_MP_TAC ENSURES_N_POSTCONDITION_THM THEN
    EXISTS_TAC
     `\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
           read PC st=word(pc+4612) /\ read X0 st=z /\
           bignum_from_memory(z,4)st=bignum_of_wordlist [a;b;c;d]` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC TF_FINAL_STORES_N_CORRECT THEN ASM_REWRITE_TAC[]]]);;

let TF_RET_N_CORRECT = prove
 (`!pc z value returnaddress.
    ensures_n arm
     (\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
           read PC st = word(pc + 4612) /\
           bignum_from_memory (z,4) st = value /\
           read X30 st = returnaddress)
     (\st. read PC st = returnaddress /\
           bignum_from_memory (z,4) st = value)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(z,32)])
     (\st. 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC(!simulation_precanon_thms) THEN
  ENSURES_INIT_TAC "s1153ret" THEN
  ARM_STEPS_TAC TURN_FOLD_EXEC [1154] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MONOTONE_MAYCHANGE_TAC);;
