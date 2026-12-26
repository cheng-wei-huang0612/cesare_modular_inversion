(* The last carry chain, spanning instructions 1133 through 1145. *)
needs "/work/proof/correction.ml";;
needs "/work/arithmetic/pack.ml";;

let TF_PACK_SIGN = prove
 (`!d:int64. !e:int. --(&2 pow 15) <= e /\ e < &2 pow 15 ==>
   word_ishr (iword e) 63 =
   word_ishr (word_or (word_subword d (12,48)) (word_shl (iword e) 48):int64) 63`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[X24_FF_ISHR63;
    WORD_BLAST `!d t:int64. bit 63 (word_or (word_subword d (12,48)) (word_shl t 48):int64)
                    <=> bit 15 t`] THEN
  ASM_SIMP_TAC[TF_PACK_TOP]);;

let TF_PACK_N = prove
 (`!pc a b c d e.
    abs a < &2 pow 62 /\ abs b < &2 pow 62 /\ abs c < &2 pow 62 /\
    abs d < &2 pow 62 /\ abs e < &2 pow 62 /\
    abs(tf_radix60 a b c d e) < &p_25519 ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4528) /\
          read X16 s = iword a /\ read X11 s = iword b /\
          read X12 s = iword c /\ read X14 s = iword d /\
          read X10 s = iword e /\ read X15 s = word 18446744073709551597)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4580) /\
          read X10 s = word_ishr (read X14 s) 63 /\
          read X15 s = word 18446744073709551597 /\
          (&(bignum_of_wordlist [read X16 s; read X11 s; read X12 s; read X14 s]) ==
           tf_radix60 a b c d e) (mod (&2 pow 256)))
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 13)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(a:int) < &2 pow 63` ASSUME_TAC THENL
   [UNDISCH_TAC `abs(a:int) < &2 pow 62` THEN INT_ARITH_TAC; ALL_TAC] THEN
  let rec propagate x = function
   | [] -> ALL_TAC
   | y::ys ->
     let z = subst [x,`x:int`; y,`y:int`] `(y:int) + x div &2 pow 60` in
     let th = MATCH_MP (SPECL [x;y] TF_CARRY_STEP)
       (CONJ (ASSUME(subst[x,`x:int`] `abs(x:int) < &2 pow 63`))
             (ASSUME(subst[y,`y:int`] `abs(y:int) < &2 pow 62`))) in
     STRIP_ASSUME_TAC th THEN propagate z ys in
  propagate `a:int` [`b:int`;`c:int`;`d:int`;`e:int`] THEN
  ENSURES_INIT_TAC "s1132" THEN ARM_STEPS_TAC TURN_FOLD_EXEC (1133--1145) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONJ_TAC THENL [ALL_TAC; MONOTONE_MAYCHANGE_TAC] THEN
  REWRITE_TAC[GSYM(INT_REDUCE_CONV `(&2:int) pow 60`)] THEN ASM_REWRITE_TAC[] THEN
  let carry = REWRITE_RULE[LET_DEF; LET_END_DEF]
    (SPECL [`a:int`;`b:int`;`c:int`;`d:int`;`e:int`] TF_CARRY60) in
  CONJ_TAC THENL
   [MATCH_MP_TAC TF_PACK_SIGN THEN
    MATCH_ACCEPT_TAC(MATCH_MP TF_CARRY_TOP_BOUND
      (ONCE_REWRITE_RULE[GSYM carry] (ASSUME `abs(tf_radix60 a b c d e) < &p_25519`)));
    ONCE_REWRITE_TAC[GSYM carry] THEN MATCH_ACCEPT_TAC
      (REWRITE_RULE[tf_pack60] TF_PACK_CONGRUENCE)]);;

let TF_PACK_AND_CORRECT_N = prove
 (`!pc a b c d e.
    abs a < &2 pow 62 /\ abs b < &2 pow 62 /\ abs c < &2 pow 62 /\
    abs d < &2 pow 62 /\ abs e < &2 pow 62 /\
    abs(tf_radix60 a b c d e) < &p_25519 ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4528) /\
          read X16 s = iword a /\ read X11 s = iword b /\
          read X12 s = iword c /\ read X14 s = iword d /\
          read X10 s = iword e /\ read X15 s = word 18446744073709551597)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4604) /\
          bignum_of_wordlist [read X8 s;read X3 s;read X12 s;read X5 s] =
          tf_canonical (tf_radix60 a b c d e))
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 19)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o ABS_CONV) [ARITH_RULE `19 = 13 + 6`] THEN
  MATCH_MP_TAC(REWRITE_RULE[CONJ_ASSOC] ENSURES_N_TRANS_SIMPLE) THEN
  EXISTS_TAC `\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4580) /\
          read X10 s = word_ishr (read X14 s) 63 /\
          read X15 s = word 18446744073709551597 /\
          (&(bignum_of_wordlist [read X16 s; read X11 s; read X12 s; read X14 s]) ==
           tf_radix60 a b c d e) (mod (&2 pow 256))` THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
      MAYCHANGE_IDEMPOT_TAC;
      MATCH_MP_TAC TF_PACK_N THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[ensures_n] THEN X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN
    let th = MATCH_MP (SPECL [`pc:num`;`read X16 s`;`read X11 s`;`read X12 s`;
       `read X14 s`;`tf_radix60 a b c d e`] TF_CORRECTION_N)
       (CONJ (ASSUME `abs(tf_radix60 a b c d e) < &p_25519`)
         (ASSUME `(&(bignum_of_wordlist [read X16 s;read X11 s;read X12 s;read X14 s]) ==
           tf_radix60 a b c d e) (mod (&2 pow 256))`)) in
    MATCH_MP_TAC(SPEC `s:armstate` (REWRITE_RULE[ensures_n] th)) THEN
    ASM_REWRITE_TAC[]]);;
