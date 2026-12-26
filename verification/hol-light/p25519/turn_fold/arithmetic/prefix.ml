(* The low 36 bits supply decisions 1..12 and lookahead for 13..36. *)
needs "/work/arithmetic/divstep.ml";;

let TF_NEGATIVE_36 = prove
 (`!d f g. f rem &2 = &1 ==>
    let t = (d,--f rem &2 pow 36,--g rem &2 pow 36) in
    tf12_dpack 12 (d,--f,--g) = divstep_d 12 (d,f,g) /\
    divstep_mat 12 t = divstep_mat 12 (d,f,g) /\
    (divstep_f 12 t == --(divstep_f 12 (d,f,g))) (mod (&2 pow 24)) /\
    (divstep_g 12 t == --(divstep_g 12 (d,f,g))) (mod (&2 pow 24))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; tf12_dpack] THEN
  MP_TAC(SPECL
    [`36`; `d:int`; `--f rem (&2:int) pow 36`; `--g rem (&2:int) pow 36`;
     `--f:int`; `--g:int`; `12`] DIVSTEP_CONGRUENCE) THEN
  ASM_SIMP_TAC[INT_CONG_LREM; INT_CONG_REFL; DIVSTEP_D_NEG; DIVSTEP_MAT_NEG;
               DIVSTEP_F_NEG; DIVSTEP_G_NEG; ARITH]);;

let TF_LOW24_AFTER_BIAS = prove
 (`!x a b t:int. (x == t) (mod (&2 pow 24)) ==>
    word_and (iword ((x + &2 pow 36) - &2 pow 37 * a - &2 pow 50 * b):int64)
             (word 16777215) = iword (t rem &2 pow 24)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 24 - 1`); X24_FF_MASK24_IWORD] THEN
  AP_TERM_TAC THEN REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `x:int` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[int_congruent] THEN
  EXISTS_TAC `&4096 - &8192 * a - &67108864 * b:int` THEN
  CONV_TAC INT_RING);;

let TF_PREFIX_LOOKAHEAD = prove
 (`!d f g. f rem &2 = &1 ==>
    word_or (word_and (tf12_fword d (--f) (--g)) (word 16777215))
            (word 0xffffffe000000000) =
      ff_pack_f (--(divstep_f 12 (d,f,g))) /\
    word_or (word_and (tf12_gword d (--f) (--g)) (word 16777215))
            (word 0xc000000000000000) =
      ff_pack_g (--(divstep_g 12 (d,f,g)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`d:int`;`f:int`;`g:int`] TF_NEGATIVE_36) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  REWRITE_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] TF12_PACKED_WORDS;
              X24_FF_PACK_F_REM; X24_FF_PACK_G_REM] THEN
  CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC TF_LOW24_AFTER_BIAS THEN ASM_REWRITE_TAC[]);;
