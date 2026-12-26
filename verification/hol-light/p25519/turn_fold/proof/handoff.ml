(* Reconstruct the four signed coefficients and prepare both low words
   and flags for the next 24-decision pass. *)
needs "/work/proof/scalar.ml";;
needs "/work/proof/unpack.ml";;
needs "/work/proof/capture.ml";;

let tf_emitted = new_definition
 `tf_emitted d f g (s:armstate) <=>
    let m = x24_mat2 12 (d,f,g) in
    let x = read X9 s in
    let y = read X13 s in
    let a = word_add (word_mul (iword(--(m$1$1))) x)
                     (word_mul (iword(--(m$1$2))) y) in
    let b = word_add (word_mul (iword(--(m$2$1))) x)
                     (word_mul (iword(--(m$2$2))) y) in
    word_and x (word (2 EXP 48 - 1)) =
    word_and (ff_bfi30 (word_subword (read Q0 s) (0,64))) (word (2 EXP 48 - 1)) /\
    word_and y (word (2 EXP 48 - 1)) =
    word_and (ff_bfi30 (word_subword (read Q0 s) (64,64))) (word (2 EXP 48 - 1)) /\
    read Q18 s = x24_pack4 (--(m$1$1)) (--(m$2$1)) (--(m$1$2)) (--(m$2$2)) /\
    tf_lane 0 (iword(tf_half(x24_dvec2 12 (d,f,g))),
           word_or (word_subword a (24,24)) (word 0xffffffe000000000),
           word_or (word_subword b (24,24)) (word 0xc000000000000000)) s`;;

let tf_emit_goal i j =
 subst [mk_small_numeral (4*i),`a:num`; mk_small_numeral (4*j),`b:num`;
        mk_small_numeral (j-i),`len:num`]
 `!pc d f g. ensures_n arm
       (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
            read PC s = word(pc + a) /\
            tf_lane 4 (tf_vec2 12 (d,f,g)) s /\ tf_capture s)
       (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
            read PC s = word(pc + b) /\ tf_emitted d f g s)
       (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
       (\s. len)`;;

let TF_TST24 = prove
 (`!x:int64. val(word_and x (word 16777216)) = 0 <=>
    ~bit 0 (word_or (word_subword x (24,24)) (word 0xc000000000000000):int64)`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0] THEN BITBLAST_TAC);;

let TF_DOT_WORD = prove
 (`!a b x y:int64.
     word (val(word(0 + val a * val x):int64) + val b * val y):int64 =
     word_add (word_mul a x) (word_mul b y)`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_RULE);;

let TF_EMIT_TAC i j =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tf_vec2;tf_encoded;tf_lane;ARITH;tf_capture;
    WORD_RULE `word_add (word 4096) (x:int64) = word_add x (word 4096)`] THEN
  ENSURES_INIT_TAC "sstart" THEN
  MAP_EVERY ABBREV_TAC [`x = read X9 sstart`; `y = read X13 sstart`;
                        `q = read Q0 sstart`] THEN
  ARM_VSTEPS_TAC TURN_FOLD_EXEC ((i+1)--j) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[tf_emitted; tf_lane; ARITH; LET_DEF; LET_END_DEF; x24_pack4] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONJ_TAC THENL [ALL_TAC; MONOTONE_MAYCHANGE_TAC] THEN
  ASM_SIMP_TAC[TF_INSERT_HALVES; TF_HIGH_COEFFICIENT; X24_ROW_UNPACK] THEN
  CONV_TAC(X24_SIMD_SIMPLIFY_CONV []) THEN
  REWRITE_TAC[TF_LOW_COEFFICIENT; X24_ROW_UNPACK; X24_SUBWORD_IWORD_64_32;
              TF_DOT_WORD; TF_TST24; tf_signed_f; COND_SWAP];;

let TF_EMIT_BODY_N = prove (tf_emit_goal 782 812, TF_EMIT_TAC 782 812);;
let TF_EMIT_OPENING_N = prove (tf_emit_goal 457 488, TF_EMIT_TAC 457 488);;
