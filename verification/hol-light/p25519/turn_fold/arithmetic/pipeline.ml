(* Negative lookahead inputs preserve the positive divstep matrix/delta. *)
needs "/work/arithmetic/support.ml";;
needs "/work/arithmetic/lookahead.ml";;

let X24_FF_PACK_SCALAR_INPUT = prove
 (`!d f g.
      ff_pack_f f = iword(x24_fvec1 0 (d,f,g)) /\
      ff_pack_g g = iword(x24_gvec1 0 (d,f,g))`,
  REWRITE_TAC[ff_pack_f; ff_pack_g;
    NUM_REDUCE_CONV `2 EXP 24 - 1`] THEN
  MATCH_ACCEPT_TAC X24_FGVEC1_PACK);;

let X24_FF_MAT2_NEG = prove
 (`!d f g:int.
      f rem &2 = &1
      ==> x24_mat2 12 (d,--f,--g) = divstep_mat 24 (d,f,g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[X24_MAT2_FINAL_EXPANDED;
    MATCH_MP DIVSTEP_MAT_MOD (ARITH_RULE `24 <= 24`)] THEN
  ASM_SIMP_TAC[DIVSTEP_MAT_NEG]);;

let X24_FF_DVEC2_NEG = prove
 (`!d f g:int.
      f rem &2 = &1
      ==> x24_dvec2 12 (d,--f,--g) = divstep_d 24 (d,f,g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[X24_DVEC2_FINAL; x24_input;
    MATCH_MP DIVSTEP_D_MOD (ARITH_RULE `24 <= 24`)] THEN
  ASM_SIMP_TAC[DIVSTEP_D_NEG]);;

let X24_FF_NEGATIVE_MATRIX_EXACT_ROWS = prove
 (`!d fl gl.
      LENGTH fl = 9 /\ LENGTH gl = 9 /\
      x24_radix30 fl rem &2 = &1
      ==> let M = x24_mat2 12
                    (d,--(x24_radix30 fl),--(x24_radix30 gl)) in
          M$1$1 * x24_radix30 fl + M$1$2 * x24_radix30 gl =
            &2 pow 24 * x24_radix30
              (x24_row_output (M$1$1) (M$1$2) (&0) fl gl) /\
          M$2$1 * x24_radix30 fl + M$2$2 * x24_radix30 gl =
            &2 pow 24 * x24_radix30
              (x24_row_output (M$2$1) (M$2$2) (&0) fl gl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ASM_SIMP_TAC[X24_FF_MAT2_NEG] THEN
  MP_TAC(SPECL
   [`d:int`; `x24_radix30 fl:int`; `x24_radix30 gl:int`; `24`]
   X24_DIVSTEP_MATRIX_ROWS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  CONJ_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC X24_EXACT_ROW_VALUE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC X24_EXACT_ROW_CANCELS THENL
   [EXISTS_TAC `divstep_f 24 (d,x24_radix30 fl,x24_radix30 gl)`;
    EXISTS_TAC `divstep_g 24 (d,x24_radix30 fl,x24_radix30 gl)`] THEN
  ASM_REWRITE_TAC[]);;

let X24_FF_GLOBAL_NEGATIVE_BATCH = prove
 (`!n t.
      let q = (divstep_d t (&1,&p_25519,&(n MOD p_25519)),
               --(divstep_f t (&1,&p_25519,&(n MOD p_25519))),
               --(divstep_g t (&1,&p_25519,&(n MOD p_25519)))) in
      x24_mat2 12 q =
       divstep_mat 24
        (divstep_d t (&1,&p_25519,&(n MOD p_25519)),
         divstep_f t (&1,&p_25519,&(n MOD p_25519)),
         divstep_g t (&1,&p_25519,&(n MOD p_25519))) /\
      x24_dvec2 12 q =
        divstep_d (24 + t) (&1,&p_25519,&(n MOD p_25519))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  SIMP_TAC[X24_FF_MAT2_NEG; X24_FF_DVEC2_NEG; X24_GLOBAL_F_ODD] THEN
  MESON_TAC[DIVSTEP_DFG_ADD]);;

let X24_FF_NEGATIVE_OUTPUT_BATCH = prove
 (`!d u r v ss fl gl.
      x24_radix30 (x24_row_output u v (&0) fl gl) rem &2 = &1
      ==> x24_mat2 12
           (d,--(x24_radix30 (x24_row_output u v (&0) fl gl)),
              --(x24_radix30 (x24_row_output r ss (&0) fl gl))) =
          x24_mat2 12
           (d,x24_row_digit u v (&0) fl gl 0,
              x24_row_digit r ss (&0) fl gl 0) /\
          x24_dvec2 12
           (d,--(x24_radix30 (x24_row_output u v (&0) fl gl)),
              --(x24_radix30 (x24_row_output r ss (&0) fl gl))) =
          x24_dvec2 12
           (d,x24_row_digit u v (&0) fl gl 0,
              x24_row_digit r ss (&0) fl gl 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[X24_FF_MAT2_NEG; X24_FF_DVEC2_NEG;
    X24_NEXT_MATRIX_FROM_OUTPUT; X24_NEXT_D_FROM_OUTPUT]);;

let X24_FF_REGULAR_OUTPUT_F_ODD = prove
 (`!n i fl gl vl sl u r v ss d.
      x24_regular_boundary n i fl gl vl sl u r v ss d
      ==> x24_radix30 (x24_row_output u v (&0) fl gl) rem &2 = &1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x24_regular_boundary; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `12 + 24 * i`; `fl:int list`; `gl:int list`]
   X24_GLOBAL_BATCH_FG) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[x24_radix30_normalized];
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    MESON_TAC[X24_GLOBAL_F_ODD]]);;

let X24_FF_REGULAR_BOUNDARY_NEGATIVE_STEP = prove
 (`!n i fl gl vl sl u r v ss d.
      i < 23 /\ x24_regular_boundary n i fl gl vl sl u r v ss d
      ==> let fl' = x24_row_output u v (&0) fl gl in
          let gl' = x24_row_output r ss (&0) fl gl in
          let vl' = x24_row_output u v (x24_mont_digit u v vl sl) vl sl in
          let sl' = x24_row_output r ss (x24_mont_digit r ss vl sl) vl sl in
          let q = (d,--(x24_radix30 fl'),--(x24_radix30 gl')) in
          let M' = x24_mat2 12 q in
          x24_regular_boundary n (i + 1) fl' gl' vl' sl'
           (M'$1$1) (M'$2$1) (M'$1$2) (M'$2$2) (x24_dvec2 12 q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `i:num`; `fl:int list`; `gl:int list`; `vl:int list`;
    `sl:int list`; `u:int`; `r:int`; `v:int`; `ss:int`; `d:int`]
   X24_FF_REGULAR_OUTPUT_F_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`d:int`; `u:int`; `r:int`; `v:int`; `ss:int`; `fl:int list`; `gl:int list`]
   X24_FF_NEGATIVE_OUTPUT_BATCH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `i:num`; `fl:int list`; `gl:int list`; `vl:int list`;
    `sl:int list`; `u:int`; `r:int`; `v:int`; `ss:int`; `d:int`]
   X24_REGULAR_BOUNDARY_STEP) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF]);;

let X24_FF_SCALED12_BOUNDARY_NEGATIVE_STEP = prove
 (`!n fl gl vl sl u r v ss d.
      x24_scaled12_boundary n fl gl vl sl u r v ss d
      ==> let fl' = x24_row_output u v (&0) fl gl in
          let gl' = x24_row_output r ss (&0) fl gl in
          let vl' = x24_row_output u v (x24_mont_digit u v vl sl) vl sl in
          let sl' = x24_row_output r ss (x24_mont_digit r ss vl sl) vl sl in
          let q = (d,--(x24_radix30 fl'),--(x24_radix30 gl')) in
          let M' = x24_mat2 12 q in
          x24_regular_boundary n 0 fl' gl' vl' sl'
           (M'$1$1) (M'$2$1) (M'$1$2) (M'$2$2) (x24_dvec2 12 q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `x24_radix30 (x24_row_output u v (&0) fl gl) rem &2 = &1`
   ASSUME_TAC THENL
   [MP_TAC(SPECL
     [`n:num`; `fl:int list`; `gl:int list`; `vl:int list`;
      `sl:int list`; `u:int`; `r:int`; `v:int`; `ss:int`; `d:int`]
     X24_SCALED12_TO_REGULAR0) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; x24_regular_boundary] THEN
    MESON_TAC[X24_GLOBAL_F_ODD];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`d:int`; `u:int`; `r:int`; `v:int`; `ss:int`; `fl:int list`; `gl:int list`]
   X24_FF_NEGATIVE_OUTPUT_BATCH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `fl:int list`; `gl:int list`; `vl:int list`;
    `sl:int list`; `u:int`; `r:int`; `v:int`; `ss:int`; `d:int`]
   X24_SCALED12_TO_REGULAR0) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF]);;
