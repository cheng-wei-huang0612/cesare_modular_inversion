(* On the first update V = 0, S = 1. The carry is already a sign
   extension after its first shift, so the middle lanes coincide. *)
needs "/work/arithmetic/fold.ml";;

let tf_init_m = new_definition
 `tf_init_m b = tf_center (b * &7064091)`;;
let tf_init_c = new_definition
 `tf_init_c b = (b - &19 * tf_init_m b) div &2 pow 24`;;
let tf_init_s = new_definition
 `tf_init_s b = tf_init_c b div &2 pow 30`;;
let tf_init_top = new_definition
 `tf_init_top b = tf_init_s b + &2097152 * tf_init_m b`;;

let TF_INIT_BOUNDS = prove
 (`!b:int. --(&2 pow 31) <= b /\ b < &2 pow 31 ==>
    --(&2 pow 31) <= tf_init_m b /\ tf_init_m b < &2 pow 31 /\
    --(&2 pow 63) <= b - &19 * tf_init_m b /\ b - &19 * tf_init_m b < &2 pow 63 /\
    --(&2 pow 63) <= tf_init_c b /\ tf_init_c b < &2 pow 63 /\
    --(&1) <= tf_init_s b /\ tf_init_s b <= &0 /\
    --(&2 pow 63) <= tf_init_top b /\ tf_init_top b < &2 pow 63`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[GSYM tf_init_m]
         (SPEC `(b:int) * &7064091` TF_CENTER_BOUND)) THEN
  MP_TAC(SPECL [`(b:int) - &19 * tf_init_m b`; `(&2:int) pow 24`] INT_DIVISION) THEN
  MP_TAC(SPECL [`tf_init_c b`; `(&2:int) pow 30`] INT_DIVISION) THEN
  REWRITE_TAC[tf_init_top;tf_init_s;tf_init_c] THEN
  CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let TF_INIT_S_FIXED = prove
 (`!b:int. --(&2 pow 31) <= b /\ b < &2 pow 31 ==>
    tf_init_s b div &2 pow 30 = tf_init_s b`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP TF_INIT_BOUNDS) THEN
  MP_TAC(SPECL [`tf_init_s b`; `(&2:int) pow 30`] INT_DIVISION) THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let TF_INITIAL_VS = prove
 (`!a b:int. --(&2 pow 31) <= b /\ b < &2 pow 31 ==>
    let l = x24_num30_limbs 0 in let r = x24_num30_limbs 1 in
    let c = tf_init_c b rem &2 pow 30 in
    let d = tf_init_s b rem &2 pow 30 in
    x24_row_output a b (x24_mont_digit a b l r) l r =
    [c;d;d;d;d;d;d;tf_init_top b rem &2 pow 30;tf_init_top b div &2 pow 30]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;x24_row_output;x24_row_digit] THEN
  let cs = map (fun i -> REWRITE_RULE[ARITH]
    (INST [mk_small_numeral i,`i:num`]
      (CONJUNCT2 x24_row_carry))) (0--7) in
  REWRITE_TAC(cs @ [CONJUNCT1 x24_row_carry; x24_row_stage; x24_mont_digit;
                    X24_NUM30_ZERO; X24_NUM30_ONE; ARITH]) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[INT_MUL_RZERO;INT_MUL_RID;INT_ADD_LID;INT_ADD_RID;
    GSYM tf_center;GSYM tf_init_m;GSYM tf_init_c;GSYM tf_init_s;
    MATCH_MP TF_INIT_S_FIXED (ASSUME `--(&2 pow 31) <= (b:int) /\ b < &2 pow 31`);
    INT_REDUCE_CONV `(&2:int) pow 21`;GSYM tf_init_top; ARITH]);;

let TF_INITIAL_SHIFTS = prove
 (`!b:int. --(&2 pow 31) <= b /\ b < &2 pow 31 ==>
    word_ishr (iword (b - &19 * tf_init_m b):int64) 24 = iword (tf_init_c b) /\
    word_ishr (iword (tf_init_c b):int64) 30 = iword (tf_init_s b) /\
    word_ishr (iword (tf_init_s b):int64) 30 = iword (tf_init_s b) /\
    word_ishr (iword (tf_init_top b):int64) 30 = iword (tf_init_top b div &2 pow 30) /\
    word_sx(iword(tf_init_m b):int32) = (iword(tf_init_m b):int64)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `b:int` TF_INIT_BOUNDS) THEN
  MP_TAC(SPEC `b:int` TF_INIT_S_FIXED) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THENL
   [GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [tf_init_c];
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [tf_init_s];
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
     [SYM (ASSUME `tf_init_s b div &2 pow 30 = tf_init_s b`)];
    ALL_TAC; MATCH_MP_TAC X24_WORD_SX_IWORD_32 THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC X24_WORD_ISHR_IWORD_64 THEN ASM_INT_ARITH_TAC);;
