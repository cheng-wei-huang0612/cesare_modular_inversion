(* Four-word conditional correction, shared with the FF proofs. *)
needs "/work/arithmetic/support.ml";;

let X24_INT_P25519 = prove
 (`(&p_25519:int) = (&2:int) pow 255 - &19`,
  REWRITE_TAC[p_25519] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC INT_REDUCE_CONV);;

let x24_ff_canonical = new_definition
 `x24_ff_canonical (Y:int) = if Y < &0 then Y + &p_25519 else Y`;;

let X24_FF_CANONICAL_CORRECT = prove
 (`!Y:int.
      --(&p_25519) < Y /\ Y < &p_25519
      ==> &0 <= x24_ff_canonical Y /\
          x24_ff_canonical Y < &p_25519 /\
          (x24_ff_canonical Y == Y) (mod &p_25519)`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[x24_ff_canonical] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY ASM_INT_ARITH_TAC THEN
  CONV_TAC INTEGER_RULE);;

let x24_ff_adc = new_definition
 `x24_ff_adc (x:int64) (y:int64) c =
    word_add (word_add x y) (word(bitval c))`;;

let x24_ff_adc_flag = new_definition
 `x24_ff_adc_flag (x:int64) (y:int64) c <=>
    2 EXP 64 <= val x + val y + bitval c`;;

let x24_ff_add4 = new_definition
 `x24_ff_add4 (a:int64) b c d k e =
    let c0 = 2 EXP 64 <= val a + val k in
    let c1 = x24_ff_adc_flag b e c0 in
    let c2 = x24_ff_adc_flag c e c1 in
    [word_add a k; x24_ff_adc b e c0; x24_ff_adc c e c1;
     x24_ff_adc d e c2]`;;

let x24_ff_canonical4 = new_definition
 `x24_ff_canonical4 (l:int64 list) =
    let m = word_ishr (EL 3 l) 63 in
    let k = word_add (word_add m (word_shl m 1)) (word_shl m 4) in
    let out = x24_ff_add4 (EL 0 l) (EL 1 l) (EL 2 l) (EL 3 l) k m in
    [EL 0 out; EL 1 out; EL 2 out; word_xor (EL 3 out) (word_shl m 63)]`;;

let x24_ff_add4_carry = new_definition
 `x24_ff_add4_carry (a:int64) b c d (k:int64) e <=>
    x24_ff_adc_flag d e
     (x24_ff_adc_flag c e
       (x24_ff_adc_flag b e (2 EXP 64 <= val a + val k)))`;;

let X24_FF_ADD4_RAW = prove
 (`!a b c d k e:int64.
      bignum_of_wordlist[a;b;c;d] + val k +
      (2 EXP 64 + 2 EXP 128 + 2 EXP 192) * val e =
      2 EXP 256 * bitval(x24_ff_add4_carry a b c d k e) +
      bignum_of_wordlist(x24_ff_add4 a b c d k e)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`a:int64`;`k:int64`] ACCUMULATE_ADD) THEN
  MP_TAC(SPECL [`2 EXP 64 <= val(a:int64) + val(k:int64)`;
                `b:int64`;`e:int64`] ACCUMULATE_ADC) THEN
  MP_TAC(SPECL [`x24_ff_adc_flag b e (2 EXP 64 <= val(a:int64) + val(k:int64))`;
                `c:int64`;`e:int64`] ACCUMULATE_ADC) THEN
  MP_TAC(SPECL [`x24_ff_adc_flag c e (x24_ff_adc_flag b e
                 (2 EXP 64 <= val(a:int64) + val(k:int64)))`;
                `d:int64`;`e:int64`] ACCUMULATE_ADC) THEN
  REWRITE_TAC[x24_ff_add4; x24_ff_add4_carry; x24_ff_adc; x24_ff_adc_flag;
              LET_DEF; LET_END_DEF; bignum_of_wordlist;
              VAL_WORD_BITVAL; DIMINDEX_64] THEN ARITH_TAC);;

let X24_FF_ADD4_LENGTH = prove
 (`!a b c d k e:int64. LENGTH(x24_ff_add4 a b c d k e) = 4`,
  REWRITE_TAC[x24_ff_add4; LET_DEF; LET_END_DEF; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let X24_FF_ADD4_BOUND = prove
 (`!a b c d k e:int64.
      bignum_of_wordlist(x24_ff_add4 a b c d k e) < 2 EXP 256`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `x24_ff_add4 a b c d k e` BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
  REWRITE_TAC[X24_FF_ADD4_LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let X24_FF_ADD4_CONGRUENT = prove
 (`!a b c d k e:int64.
     (&(bignum_of_wordlist(x24_ff_add4 a b c d k e)) ==
      &(bignum_of_wordlist[a;b;c;d]) + &(val k) +
      (&2 pow 64 + &2 pow 128 + &2 pow 192) * &(val e))
     (mod ((&2:int) pow 256))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`a:int64`;`b:int64`;`c:int64`;`d:int64`;`k:int64`;`e:int64`]
          X24_FF_ADD4_RAW) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
  DISCH_TAC THEN REWRITE_TAC[int_congruent] THEN
  EXISTS_TAC `(-- &(bitval(x24_ff_add4_carry a b c d (k:int64) e)):int)` THEN
  ASM_INT_ARITH_TAC);;

let X24_FF_ISHR63 = prove
 (`!k:int64. word_ishr k 63 =
     if bit 63 k then word_not(word 0) else word 0`,
  GEN_TAC THEN MP_TAC(ISPEC `k:int64` WORD_ISHR_MSB) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  BOOL_CASES_TAC `bit 63 (k:int64)` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN SIMP_TAC[]);;

let X24_FF_LIST4 = prove
 (`!l:A list. LENGTH l = 4 ==> l = [EL 0 l;EL 1 l;EL 2 l;EL 3 l]`,
  GEN_TAC THEN CONV_TAC(LAND_CONV(TOP_DEPTH_CONV num_CONV)) THEN
  REWRITE_TAC[LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[CONS_11] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[]);;

let X24_FF_BIGNUM4_EL = prove
 (`!l:int64 list. LENGTH l = 4 ==>
    bignum_of_wordlist[EL 0 l;EL 1 l;EL 2 l;EL 3 l] = bignum_of_wordlist l`,
  GEN_TAC THEN DISCH_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC X24_FF_LIST4 THEN ASM_REWRITE_TAC[]);;

let X24_FF_WORD_XOR_TOP = prove
 (`!x:int64. word_xor x (word 9223372036854775808) =
             word_add x (word 9223372036854775808)`,
  CONV_TAC WORD_BLAST);;

let X24_FF_TOGGLE4_CONGRUENT = prove
 (`!l:int64 list. LENGTH l = 4 ==>
     (&(bignum_of_wordlist
        [EL 0 l;EL 1 l;EL 2 l;word_xor (EL 3 l) (word 9223372036854775808)])
       == &(bignum_of_wordlist l) + &2 pow 255) (mod ((&2:int) pow 256))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`EL 3 (l:int64 list)`;`word 9223372036854775808:int64`]
           ACCUMULATE_ADD) THEN
  REWRITE_TAC[DIMINDEX_64] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN DISCH_TAC THEN
  (let lth = MATCH_MP (ISPEC `l:int64 list` X24_FF_LIST4)
      (ASSUME `LENGTH(l:int64 list) = 4`) in SUBST1_TAC lth) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[int_congruent; bignum_of_wordlist; X24_FF_WORD_XOR_TOP;
              GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
  EXISTS_TAC `(-- &(bitval(2 EXP 64 <= val(EL 3 (l:int64 list)) +
                                      9223372036854775808)):int)` THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN ASM_INT_ARITH_TAC);;

let X24_FF_CANONICAL4_LENGTH = prove
 (`!l. LENGTH(x24_ff_canonical4 l) = 4`,
  REWRITE_TAC[x24_ff_canonical4; LET_DEF; LET_END_DEF; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X24_FF_CANONICAL4_CONGRUENT = prove
 (`!l:int64 list. LENGTH l = 4 ==>
    (&(bignum_of_wordlist(x24_ff_canonical4 l)) ==
      &(bignum_of_wordlist l) + (if bit 63 (EL 3 l) then &p_25519 else &0))
     (mod ((&2:int) pow 256))`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[x24_ff_canonical4; LET_DEF; LET_END_DEF; X24_FF_ISHR63] THEN
  BOOL_CASES_TAC `bit 63 (EL 3 (l:int64 list))` THEN REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THENL
   [MP_TAC(SPEC `x24_ff_add4 (EL 0 l) (EL 1 l) (EL 2 l) (EL 3 l)
                 (word 18446744073709551597) (word 18446744073709551615)`
                  X24_FF_TOGGLE4_CONGRUENT) THEN
    REWRITE_TAC[X24_FF_ADD4_LENGTH] THEN
    MP_TAC(SPECL [`EL 0 (l:int64 list)`;`EL 1 (l:int64 list)`;
                 `EL 2 (l:int64 list)`;`EL 3 (l:int64 list)`;
                 `word 18446744073709551597:int64`;
                 `word 18446744073709551615:int64`] X24_FF_ADD4_CONGRUENT) THEN
    ASM_SIMP_TAC[X24_FF_BIGNUM4_EL] THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
    REWRITE_TAC[X24_INT_P25519] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
    REWRITE_TAC[int_congruent] THEN
    DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN DISCH_THEN(X_CHOOSE_TAC `e:int`) THEN
    EXISTS_TAC `d + e + &1:int` THEN ASM_INT_ARITH_TAC;
    REWRITE_TAC[WORD_XOR_0] THEN
    ASM_SIMP_TAC[X24_FF_BIGNUM4_EL; X24_FF_ADD4_LENGTH] THEN
    MP_TAC(SPECL [`EL 0 (l:int64 list)`;`EL 1 (l:int64 list)`;
                 `EL 2 (l:int64 list)`;`EL 3 (l:int64 list)`;
                 `word 0:int64`;`word 0:int64`] X24_FF_ADD4_CONGRUENT) THEN
    ASM_SIMP_TAC[X24_FF_BIGNUM4_EL] THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN SIMP_TAC[]]);;

let X24_FF_BIGNUM4_BOUND = prove
 (`!l:int64 list. LENGTH l = 4 ==> bignum_of_wordlist l < 2 EXP 256`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `l:int64 list` BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let X24_FF_BIGNUM4_TOPBIT = prove
 (`!l:int64 list. LENGTH l = 4 ==>
      (bit 63 (EL 3 l) <=> 2 EXP 255 <= bignum_of_wordlist l)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `EL 3 (l:int64 list)` MSB_VAL) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  DISCH_THEN SUBST1_TAC THEN
  (let lth = MATCH_MP (ISPEC `l:int64 list` X24_FF_LIST4)
      (ASSUME `LENGTH(l:int64 list) = 4`) in SUBST1_TAC lth) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  MAP_EVERY (fun t -> MP_TAC(ISPEC t VAL_BOUND))
   [`EL 0 (l:int64 list)`;`EL 1 (l:int64 list)`;`EL 2 (l:int64 list)`] THEN
  REWRITE_TAC[bignum_of_wordlist; DIMINDEX_64] THEN ARITH_TAC);;

let X24_FF_SIGNED_REPRESENTATIVE = prove
 (`!a y:int.
    &0 <= a /\ a < &2 pow 256 /\
    --(&2 pow 255) < y /\ y < &2 pow 255 /\
    (a == y) (mod (&2 pow 256)) ==>
    a = if y < &0 then &2 pow 256 + y else y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THEN
  MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `(&2:int) pow 256` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[INT_ABS_BOUNDS] THEN ASM_INT_ARITH_TAC;
    UNDISCH_TAC `(a:int == y) (mod (&2 pow 256))` THEN
    REWRITE_TAC[int_congruent] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
    EXISTS_TAC `d - &1:int` THEN ASM_INT_ARITH_TAC;
    REWRITE_TAC[INT_ABS_BOUNDS] THEN ASM_INT_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

let X24_FF_CANONICAL4_CORRECT = prove
 (`!l:int64 list y:int.
    LENGTH l = 4 /\ --(&p_25519) < y /\ y < &p_25519 /\
    (&(bignum_of_wordlist l) == y) (mod (&2 pow 256)) ==>
    &(bignum_of_wordlist(x24_ff_canonical4 l)) = x24_ff_canonical y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `l:int64 list` X24_FF_BIGNUM4_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(&(bignum_of_wordlist l):int) =
       if y < &0 then &2 pow 256 + y else y` ASSUME_TAC THENL
   [MATCH_MP_TAC X24_FF_SIGNED_REPRESENTATIVE THEN
    ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT; INT_OF_NUM_POW] THEN
    UNDISCH_TAC `--(&p_25519) < (y:int)` THEN UNDISCH_TAC `(y:int) < &p_25519` THEN
    REWRITE_TAC[X24_INT_P25519; GSYM INT_OF_NUM_POW] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `bit 63 (EL 3 (l:int64 list)) <=> (y:int) < &0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[X24_FF_BIGNUM4_TOPBIT] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_POW] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `--(&p_25519) < (y:int)` THEN UNDISCH_TAC `(y:int) < &p_25519` THEN
    REWRITE_TAC[X24_INT_P25519; GSYM INT_OF_NUM_POW] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `l:int64 list` X24_FF_CANONICAL4_CONGRUENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `y:int` X24_FF_CANONICAL_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `x24_ff_canonical4 l` X24_FF_BIGNUM4_BOUND) THEN
  REWRITE_TAC[X24_FF_CANONICAL4_LENGTH] THEN DISCH_TAC THEN
  MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `(&2:int) pow 256` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[INT_ABS_BOUNDS] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_POW; GSYM INT_OF_NUM_LT] THEN
    UNDISCH_TAC `bignum_of_wordlist(x24_ff_canonical4 l) < 2 EXP 256` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_POW] THEN
    UNDISCH_TAC `x24_ff_canonical y < &p_25519` THEN
    REWRITE_TAC[X24_INT_P25519; GSYM INT_OF_NUM_POW] THEN ASM_INT_ARITH_TAC;
    UNDISCH_TAC
     `(&(bignum_of_wordlist(x24_ff_canonical4 l)) ==
       (if y < &0 then &2 pow 256 + y else y) +
       (if y < &0 then &p_25519 else &0)) (mod ((&2:int) pow 256))` THEN
    REWRITE_TAC[x24_ff_canonical] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[INT_ADD_RID] THEN
    REWRITE_TAC[int_congruent] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
    FIRST [EXISTS_TAC `d + &1:int` THEN ASM_INT_ARITH_TAC;
           EXISTS_TAC `d:int` THEN ASM_REWRITE_TAC[]]]);;
