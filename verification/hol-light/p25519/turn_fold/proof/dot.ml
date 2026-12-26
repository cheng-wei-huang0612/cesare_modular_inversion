(* First row of the last matrix. Column 8 uses SMULL and SMADDL,
   while columns 0 through 7 use indexed SIMD multiplies. *)
needs "/work/proof/handoff.ml";;
needs "/work/proof/closing_update.ml";;

let tf_dots = new_definition
 `tf_dots a b c d e f g h i neg (s:armstate) <=>
    read X2 s = iword b /\ read X8 s = iword c /\ read X14 s = iword d /\
    read X5 s = iword e /\ read X3 s = iword f /\ read X4 s = iword g /\
    read X11 s = iword h /\ read X17 s = iword i /\ read X16 s = word 19 /\
    read X7 s = word_add (iword a) (word_mul (word_ishr (iword i) 15) (word 19)) /\
    read X12 s = word_add (word_mul (iword a) (word 30340039828032027)) (word_ishr (iword i) 15) /\
    read X10 s = word_and (iword i) (word 32767) /\
    (read ZF s <=> ~neg)`;;

let tf_negative = new_definition
 `tf_negative a b (x:int64) (y:int64) <=>
    bit 47 (word_add (word_mul (iword a) x) (word_mul (iword b) y))`;;

let tf_columns_state = new_definition
 `tf_columns_state a b vl sl neg s <=>
   let c = \i. a * EL i vl + b * EL i sl in
   tf_dots (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) neg s`;;

let TF_TST47 = prove
 (`!x:int64. val(word_and x (word 140737488355328)) = 0 <=> ~bit 47 x`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0] THEN BITBLAST_TAC);;

let TF_DOT_N = prove
 (`!pc d f g vl sl x y a b.
     a = --(x24_mat2 12 (d,f,g)$1$1) /\ b = --(x24_mat2 12 (d,f,g)$1$2) /\
     --(&2 pow 31) <= a /\ a < &2 pow 31 /\
     --(&2 pow 31) <= b /\ b < &2 pow 31 /\
     (!j. j < 9 ==> --(&2 pow 31) <= EL j vl /\ EL j vl < &2 pow 31) /\
     (!j. j < 9 ==> --(&2 pow 31) <= EL j sl /\ EL j sl < &2 pow 31)
     ==> ensures_n arm
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + 4296) /\
           read X4 s = word_add (iword(x24_fvec2 12 (d,f,g))) (word 4096) /\
           read X9 s = x /\ read X13 s = y /\ x24_vs_layout vl sl s /\
           read X17 s = word_zx(iword(EL 8 vl):int32) /\
           read X3 s = word_zx(iword(EL 8 sl):int32) /\
           read Q29 s = word 559674949893861557636250497685637659)
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + 4432) /\
           tf_columns_state a b vl sl (tf_negative a b x y) s)
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
      (\s. 34)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let a,rest = CONJ_PAIR th in let b,h = CONJ_PAIR rest in
    SUBST1_TAC a THEN SUBST1_TAC b THEN STRIP_ASSUME_TAC(REWRITE_RULE[a;b] h)) THEN
  REWRITE_TAC[x24_vs_layout;x24_pack4;x24_packtop] THEN
  ENSURES_INIT_TAC "s1074" THEN ARM_VSTEPS_TAC TURN_FOLD_EXEC (1075--1108) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[tf_columns_state;tf_dots;tf_negative;LET_DEF;LET_END_DEF] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONJ_TAC THENL [ALL_TAC; MONOTONE_MAYCHANGE_TAC] THEN
  REWRITE_TAC[TF_HIGH_COEFFICIENT;X24_ROW_UNPACK] THEN
  CONV_TAC(X24_SIMD_SIMPLIFY_CONV []) THEN
  REWRITE_TAC[X24_SUBWORD_IWORD_64_32;TF_TST47] THEN
  ASM_SIMP_TAC[X12_WORD_ZX_IWORD_64_32;X24_SUBWORD_IWORD_64_32;
               WORD_ZX_ZX;DIMINDEX_32;DIMINDEX_64;X24_WORD_SX_IWORD_32;ARITH] THEN
  REWRITE_TAC[TF_DOT_WORD; GSYM IWORD_INT_MUL; GSYM IWORD_INT_ADD;
              INT_RING `EL i sl * b + EL i vl * a:int = a * EL i vl + b * EL i sl`;
              INT_RING `b * EL i sl + a * EL i vl:int = a * EL i vl + b * EL i sl`] THEN
  REWRITE_TAC[ADD_CLAUSES;GSYM WORD_MUL;WORD_VAL] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE);;
