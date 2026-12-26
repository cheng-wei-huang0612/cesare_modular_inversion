(* Canonical mathematical output of the signed fold. This theorem is about
   the pipeline function. It makes no assumption about executing ARM code. *)
needs "/work/arithmetic/rounds.ml";;
needs "/work/arithmetic/fold.ml";;
let X24_FINAL_ROW_F = prove
 (`!n fl gl vl sl u r v ss d.
      x24_regular_boundary n 23 fl gl vl sl u r v ss d
      ==> u * x24_radix30 fl + v * x24_radix30 gl =
          (&2:int) pow 24 *
          divstep_f 588 (&1,&p_25519,&(n MOD p_25519))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x24_regular_boundary; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL
   [`564`; `24`; `(&1,&p_25519,&(n MOD p_25519)):int#int#int`]
  X24_DIVSTEP_BATCH_ROWS) THEN
  ASM_REWRITE_TAC[X24_GLOBAL_F_ODD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  DISCH_THEN(fun th -> MATCH_ACCEPT_TAC(CONJUNCT1 th)));;

let tf_canonical = new_definition
 `tf_canonical (w:int) = num_of_int (if w < &0 then w + &p_25519 else w)`;;

let TF_CANONICAL = prove
 (`!w. abs w < &p_25519
       ==> tf_canonical w < p_25519 /\ (&(tf_canonical w) == w) (mod &p_25519)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tf_canonical] THEN
  GEN_REWRITE_TAC (LAND_CONV) [GSYM INT_OF_NUM_LT] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `&0 <= w + &p_25519:int` ASSUME_TAC THENL
     [ASM_INT_ARITH_TAC; ASM_SIMP_TAC[INT_OF_NUM_OF_INT]];
    SUBGOAL_THEN `&0 <= w:int` ASSUME_TAC THENL
     [ASM_INT_ARITH_TAC; ASM_SIMP_TAC[INT_OF_NUM_OF_INT]]] THEN
  REPEAT CONJ_TAC THEN (ASM_INT_ARITH_TAC ORELSE CONV_TAC INTEGER_RULE));;

let TF_LAST_CONGRUENCE = prove
 (`!u v l r.
    (&2 pow 24 * tf_fold (tf_row (--u) (--v) l r) ==
     --(u * x24_radix30 l + v * x24_radix30 r)) (mod &p_25519)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TF_FOLD_EXACT; tf_row] THEN
  CONV_TAC INTEGER_RULE);;

let TF_LAST_SPEC = prove
 (`!n fl gl vl sl u r v ss d.
      x24_regular_boundary n 23 fl gl vl sl u r v ss d
      ==> let w = tf_fold (tf_row (--u) (--v) vl sl) in
          abs w < &p_25519 /\
          (p_25519 divides n ==> w = &0) /\
          (&n * w == --(divstep_f 588 (&1,&p_25519,&(n MOD p_25519))))
          (mod &p_25519)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let bd = ASSUME `x24_regular_boundary n 23 fl gl vl sl u r v ss d` in
  MP_TAC(MATCH_MP (SPECL [`n:num`;`fl:int list`;`gl:int list`;
    `vl:int list`;`sl:int list`;`u:int`;`r:int`;`v:int`;`ss:int`;`d:int`]
    TF_BOUNDARY_FACTS) bd) THEN
  REWRITE_TAC[x24_bezout; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP (SPECL [`n:num`;`fl:int list`;`gl:int list`;
    `vl:int list`;`sl:int list`;`u:int`;`r:int`;`v:int`;`ss:int`;`d:int`]
    X24_FINAL_ROW_F) bd) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`u:int`;`v:int`;`vl:int list`;`sl:int list`]
      TF_LAST_CONGRUENCE) THEN DISCH_TAC THEN
  ABBREV_TAC `w = tf_fold (tf_row (--u) (--v) vl sl)` THEN
  SUBGOAL_THEN `abs(w:int) < &p_25519` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC TF_FOLD_BOUND THEN
    MATCH_MP_TAC TF_ROW_BOUND THEN ASM_REWRITE_TAC[INT_ABS_NEG];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN
    EXISTS_TAC `&p_25519:int` THEN ASM_REWRITE_TAC[INT_SUB_RZERO] THEN
    MATCH_MP_TAC INT_CONG_MUL_LCANCEL THEN EXISTS_TAC `(&2:int) pow 24` THEN
    REWRITE_TAC[X24_COPRIME_POW2_P25519; INT_MUL_RZERO] THEN
    UNDISCH_TAC `(&2 pow 24 * w ==
        --(u * x24_radix30 vl + v * x24_radix30 sl)) (mod &p_25519)` THEN
    ASM_SIMP_TAC[INT_NEG_0];
    MATCH_MP_TAC INT_CONG_MUL_LCANCEL THEN EXISTS_TAC `(&2:int) pow 24` THEN
    REWRITE_TAC[X24_COPRIME_POW2_P25519] THEN
    MATCH_MP_TAC(INST
     [`x24_radix30 fl:int`,`f:int`; `x24_radix30 gl:int`,`g:int`;
      `x24_radix30 vl:int`,`l:int`; `x24_radix30 sl:int`,`s:int`;
      `u:int`,`a:int`; `v:int`,`b:int`]
     (INTEGER_RULE
      `(f:int == nn * l) (mod p) /\ (g == nn * s) (mod p) /\
       a * f + b * g = e * z /\
       (e * w == --(a * l + b * s)) (mod p)
       ==> (e * (nn * w) == e * --z) (mod p)`)) THEN
    ASM_REWRITE_TAC[]]);;

let tf_last = define
 `tf_last (fl,gl,vl,sl,u,r,v,ss,d) =
   let w = tf_fold (tf_row (--u) (--v) vl sl) in
   tf_canonical (if --u * x24_radix30 fl + --v * x24_radix30 gl < &0
                 then --w else w)`;;

let TF_LAST_IF_UNIT = prove
 (`!n q. tf_resident n 23 q /\
         (~(p_25519 divides n)
          ==> divstep_f 588 (&1,&p_25519,&(n MOD p_25519)) = &1 \/
              divstep_f 588 (&1,&p_25519,&(n MOD p_25519)) = --(&1))
         ==> tf_last q = if p_25519 divides n then 0 else inverse_mod p_25519 n`,
  REWRITE_TAC[FORALL_PAIR_THM; tf_resident; tf_last; LET_DEF; LET_END_DEF] THEN
  MAP_EVERY X_GEN_TAC
   [`n:num`; `fl:int list`; `gl:int list`; `vl:int list`; `sl:int list`;
    `u:int`; `r:int`; `v:int`; `ss:int`; `d:int`] THEN STRIP_TAC THEN
  let args = [`n:num`;`fl:int list`;`gl:int list`;`vl:int list`;
              `sl:int list`;`u:int`;`r:int`;`v:int`;`ss:int`;`d:int`] in
  MP_TAC(SPECL args TF_LAST_SPEC) THEN MP_TAC(SPECL args X24_FINAL_ROW_F) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `w = tf_fold (tf_row (--u) (--v) vl sl)` THEN
  ASM_CASES_TAC `p_25519 divides n` THENL
   [SUBGOAL_THEN `w = &0:int` SUBST1_TAC THENL
     [ASM_MESON_TAC[];
      ASM_REWRITE_TAC[INT_NEG_0; COND_ID; tf_canonical; INT_LT_REFL;
                      NUM_OF_INT_OF_NUM]];
    ASM_REWRITE_TAC[]] THEN
  UNDISCH_TAC `~(p_25519 divides n)
          ==> divstep_f 588 (&1,&p_25519,&(n MOD p_25519)) = &1 \/
              divstep_f 588 (&1,&p_25519,&(n MOD p_25519)) = --(&1)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[INT_MUL_LNEG; GSYM INT_NEG_ADD] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  CONV_TAC INT_REDUCE_CONV THEN
  MATCH_MP_TAC X24_INVERSE_MOD_UNIQUE THENL
   [MP_TAC(SPEC `--w:int` TF_CANONICAL);
    MP_TAC(SPEC `w:int` TF_CANONICAL)] THEN
  ASM_REWRITE_TAC[INT_ABS_NEG] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `(&(tf_canonical (--w)) == --w) (mod &p_25519)`;
    UNDISCH_TAC `(&(tf_canonical w) == w) (mod &p_25519)`] THEN
  FIRST_X_ASSUM(MP_TAC o check (can (term_match [] `(&n * w:int == z) (mod &p_25519)`) o concl)) THEN
  CONV_TAC INTEGER_RULE);;
