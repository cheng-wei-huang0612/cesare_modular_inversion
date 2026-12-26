needs "/work/model/layout.ml";;
(* First radix conversion and constants for the vector pipeline. *)
needs "/work/proof/reduction.ml";;

let tf_fg_layout = new_definition
 `tf_fg_layout
    (fl:int list) (gl:int list)
    (st:armstate) <=>
    LENGTH fl = 9 /\ LENGTH gl = 9 /\
    read Q0 st = x24_pack4 (EL 0 fl) (EL 1 fl) (EL 0 gl) (EL 1 gl) /\
    read Q1 st = x24_pack4 (EL 2 fl) (EL 3 fl) (EL 2 gl) (EL 3 gl) /\
    read Q2 st = x24_pack4 (EL 4 fl) (EL 5 fl) (EL 4 gl) (EL 5 gl) /\
    read Q3 st = x24_pack4 (EL 6 fl) (EL 7 fl) (EL 6 gl) (EL 7 gl) /\
    read Q4 st = x24_packtop (EL 8 fl) (EL 8 gl)`;;

let TF_RADIX_PATS =
 [`read X2 s = x`;
  `read X3 s = x`;
  `read X7 s = x`;
  `read X8 s = x`;
  `read X10 s = x`;
  `read X11 s = x`;
  `read X12 s = x`;
  `read X13 s = x`;
  `read X14 s = x`;
  `read X15 s = x`;
  `read Q0 s = x`;
  `read Q1 s = x`;
  `read Q2 s = x`;
  `read Q3 s = x`;
  `read Q4 s = x`;
  `read Q18 s = x`;
  `read Q19 s = x`;
  `read Q20 s = x`;
  `read Q21 s = x`;
  `read Q22 s = x`;
  `read Q23 s = x`;
  `read Q24 s = x`;
  `read Q25 s = x`;
  `read Q26 s = x`;
  `read Q27 s = x`;
  `read Q28 s = x`;
  `read Q29 s = x`;
  `read Q30 s = x`;
  `read Q31 s = x`];;

let TF_RADIX_N = prove
 (`!pc a b c d.
    ensures_n arm
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + 108) /\
           read X10 s = a /\ read X2 s = b /\ read X13 s = c /\ read X14 s = d /\
           read X7 s = word 68719476736 /\
           read Q27 s = word 340282366920938463463374607431768211455 /\
           read Q28 s = word 1329227916866238350086128051511361535 /\
           read Q31 s = word 1505335088121510551759420915731)
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + 760) /\
           tf_fg_layout (x24_num30_limbs p_25519)
             (x24_num30_limbs (bignum_of_wordlist
                 [a;b;c;word_and d (word 9223372036854775807)])) s /\
           tf_constants s /\ read X3 s = word 22)
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
      (\s. 163)`,
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s27" THEN
  MAP_EVERY ABBREV_TAC [`q0 = read Q0 s27`;`q1 = read Q1 s27`;
                        `q2 = read Q2 s27`;`q3 = read Q3 s27`] THEN
  ARM_QUICKSTEPS_TAC TURN_FOLD_EXEC TF_RADIX_PATS (28--190) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[X24_NUM30_P25519; tf_fg_layout; tf_constants;
                  x24_pack4; x24_packtop] THEN
  REWRITE_TAC[GSYM X24_WORD30_LIMBS_NUM; x24_word30_limbs_i] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN REWRITE_TAC[LENGTH] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    MONOTONE_MAYCHANGE_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM WORD_IWORD; WORD_VAL; x24_word256; GSYM word_zx] THEN
  CONV_TAC(DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;
