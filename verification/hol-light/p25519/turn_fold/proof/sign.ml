(* Recover the sign of the final F from bits 24 through 47. On the
   noninvertible path the corrected value is zero for either sign. *)
needs "/work/proof/tail.ml";;
needs "/work/proof/exit.ml";;
needs "/work/arithmetic/result.ml";;

let TF_PROJECT_CONGRUENCE = prove
 (`!l w. x24_radix30_normalized l /\ tf_project48 l w ==>
      (ival w == x24_radix30 l) (mod (&2 pow 48))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x24_radix30_normalized;tf_project48] THEN
  STRIP_TAC THEN MATCH_MP_TAC TF_MASK48_TRANSPORT THEN
  EXISTS_TAC `ff_bfi30 (word_join (iword(EL 1 l):int32) (iword(EL 0 l):int32))` THEN
  ASM_REWRITE_TAC[ARITH] THEN MATCH_MP_TAC FF_BFI_RADIX30_CONGRUENCE THEN
  ASM_SIMP_TAC[ARITH]);;

let TF_NEGATIVE_UNIT = prove
 (`!a b f g x y z.
      (ival x == f) (mod (&2 pow 48)) /\
      (ival y == g) (mod (&2 pow 48)) /\
      a * f + b * g = &2 pow 24 * z /\ (z = &1 \/ z = --(&1))
      ==> (tf_negative (--a) (--b) x y <=> --a * f + --b * g < &0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tf_negative;INT_MUL_LNEG;GSYM INT_NEG_ADD;
    WORD_BLAST `!x:int64. bit 47 x <=> bit 23 (word_subword x (24,24):int64)`] THEN
  DISCH_THEN(fun th ->
    let p,r = CONJ_PAIR th in let q,r = CONJ_PAIR r in let eq,c = CONJ_PAIR r in
    let cap = MATCH_MP FF_NEGATIVE_LOOKAHEAD_CAPTURE (CONJ p (CONJ q eq)) in
    REWRITE_TAC[cap;eq] THEN DISJ_CASES_THEN SUBST1_TAC c) THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[GSYM WORD_IWORD] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let TF_SIGN_RESULT = prove
 (`!n fl gl vl sl u r v ss d x y.
     n < 2 EXP 256 /\ x24_regular_boundary n 23 fl gl vl sl u r v ss d /\
     tf_project48 fl x /\ tf_project48 gl y ==>
     tf_canonical (tf_negate (tf_negative (--u) (--v) x y)
                   (tf_fold (tf_row (--u) (--v) vl sl))) =
     tf_last (fl,gl,vl,sl,u,r,v,ss,d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tf_last;LET_DEF;LET_END_DEF;tf_negate] THEN
  let bd = ASSUME `x24_regular_boundary n 23 fl gl vl sl u r v ss d` in
  ASM_CASES_TAC `p_25519 divides n` THENL
   [MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] (MATCH_MP TF_LAST_SPEC bd)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[INT_NEG_0;COND_ID];
    MP_TAC(REWRITE_RULE[x24_regular_boundary;LET_DEF;LET_END_DEF] bd) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `tf_negative (--u) (--v) x y <=>
      --u * x24_radix30 fl + --v * x24_radix30 gl < &0`
    (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC TF_NEGATIVE_UNIT THEN
    EXISTS_TAC `divstep_f 588 (&1,&p_25519,&(n MOD p_25519))` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TF_PROJECT_CONGRUENCE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC TF_PROJECT_CONGRUENCE THEN ASM_REWRITE_TAC[];
      MATCH_ACCEPT_TAC(MATCH_MP X24_FINAL_ROW_F bd);
      MATCH_MP_TAC X24_FINAL_F_NONZERO_CASES THEN ASM_REWRITE_TAC[]]]);;
