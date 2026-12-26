(* Turn the actual low-48 SLI captures into the next signed inputs. *)
needs "/work/proof/handoff.ml";;
needs "/work/proof/turn.ml";;

let TF_MASK48_TRANSPORT = prove
 (`!x y:int64. !v:int.
     word_and x (word (2 EXP 48 - 1)) = word_and y (word (2 EXP 48 - 1)) /\
     (ival y == v) (mod (&2 pow 48)) ==>
     (ival x == v) (mod (&2 pow 48))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_CONG_TRANS THEN
  EXISTS_TAC `ival(y:int64)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FF_MASK48_IVAL_CONGRUENCE THEN ASM_REWRITE_TAC[IWORD_IVAL]);;

let TF_EMITTED_LANE = prove
 (`!d fl gl vl sl st.
    x24_register_layout fl gl vl sl st /\
    &0 <= EL 0 fl /\ EL 0 fl < &2 pow 30 /\
    &0 <= EL 0 gl /\ EL 0 gl < &2 pow 30 /\
    x24_radix30 fl rem &2 = &1 /\
    tf_emitted d (--x24_radix30 fl) (--x24_radix30 gl) st
    ==> let t = (d,--x24_radix30 fl,--x24_radix30 gl) in
        let m = x24_mat2 12 t in
        let f' = --x24_radix30 (x24_row_output (m$1$1) (m$1$2) (&0) fl gl) in
        let g' = --x24_radix30 (x24_row_output (m$2$1) (m$2$2) (&0) fl gl) in
        tf_delayed_matrix (m$1$1) (m$2$1) (m$1$2) (m$2$2) st /\
        tf_lane 0 (tf_vec1 0 (x24_dvec2 12 t,f',g')) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`fl:int list`;`gl:int list`;`vl:int list`;`sl:int list`;`st:armstate`]
    FF_LAYOUT_LOW48_CONGRUENCE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:int`;`fl:int list`;`gl:int list`]
    X24_FF_NEGATIVE_MATRIX_EXACT_ROWS) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[x24_register_layout];
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC] THEN
  UNDISCH_TAC `tf_emitted d (--x24_radix30 fl) (--x24_radix30 gl) st` THEN
  REWRITE_TAC[tf_emitted; LET_DEF; LET_END_DEF; tf_delayed_matrix] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SUBGOAL_THEN
    `(ival(read X9 st) == x24_radix30 fl) (mod (&2 pow 48)) /\
     (ival(read X13 st) == x24_radix30 gl) (mod (&2 pow 48))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC TF_MASK48_TRANSPORT THENL
     [EXISTS_TAC `ff_bfi30 (word_subword (read Q0 st) (0,64))`;
      EXISTS_TAC `ff_bfi30 (word_subword (read Q0 st) (64,64))`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[tf_vec1; tf_encoded; CONJUNCT1 X24_DVEC1] THEN
  MATCH_MP_TAC (TAUT `(a <=> b) ==> a ==> b`) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  REWRITE_TAC[GSYM (CONJUNCT1 (SPEC_ALL X24_FF_PACK_SCALAR_INPUT));
              GSYM (CONJUNCT2 (SPEC_ALL X24_FF_PACK_SCALAR_INPUT));
              X24_FF_PACK_F_REM;X24_FF_PACK_G_REM] THEN
  CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC FF_NEGATIVE_LOOKAHEAD_CAPTURE THEN
  MAP_EVERY EXISTS_TAC [`x24_radix30 fl`;`x24_radix30 gl`] THEN
  ASM_REWRITE_TAC[]);;
