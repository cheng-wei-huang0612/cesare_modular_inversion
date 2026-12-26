(* Carry-propagated radix-60 values to little-endian 64-bit words. *)
needs "/work/arithmetic/columns.ml";;

let tf_pack60 = new_definition
 `tf_pack60 (a:int64) (b:int64) (c:int64) (d:int64) (e:int64) =
    [word_or (word_subword a (0,60)) (word_shl b 60);
     word_or (word_subword b (4,56)) (word_shl c 56);
     word_or (word_subword c (8,52)) (word_shl d 52);
     word_or (word_subword d (12,48)) (word_shl e 48)]:int64 list`;;

let TF_PACK_BITS = prove
 (`!a b c d e:int64.
    let l = tf_pack60 a b c d e in
    (word_join (word_join (EL 3 l) (EL 2 l):int128)
               (word_join (EL 1 l) (EL 0 l):int128):int256) =
    word_join (word_subword e (0,16):int16)
     (word_join (word_subword d (0,60):60 word)
      (word_join (word_subword c (0,60):60 word)
       (word_join (word_subword b (0,60):60 word)
                  (word_subword a (0,60):60 word):120 word):180 word):240 word)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tf_pack60; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC WORD_BLAST);;

let TF_PACK_VALUE = prove
 (`!a b c d e:int64.
    bignum_of_wordlist (tf_pack60 a b c d e) =
    val a MOD 2 EXP 60 + 2 EXP 60 *
     (val b MOD 2 EXP 60 + 2 EXP 60 *
      (val c MOD 2 EXP 60 + 2 EXP 60 *
       (val d MOD 2 EXP 60 + 2 EXP 60 * val e MOD 2 EXP 16)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(AP_TERM `val:int256->num`
    (REWRITE_RULE[LET_DEF; LET_END_DEF]
     (SPECL [`a:int64`;`b:int64`;`c:int64`;`d:int64`;`e:int64`] TF_PACK_BITS))) THEN
  REWRITE_TAC[tf_pack60; bignum_of_wordlist] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  let dims = map DIMINDEX_CONV [`dimindex(:60)`; `dimindex(:120)`;
                   `dimindex(:180)`; `dimindex(:240)`] in
  SIMP_TAC(dims @ [VAL_WORD_JOIN_SIMPLE; DIMINDEX_256; DIMINDEX_128;
          DIMINDEX_64; DIMINDEX_16; VAL_WORD_SUBWORD; ARITH; DIV_1]) THEN
  ARITH_TAC);;

let TF_SUBRADIX = prove
 (`!x:int k. k <= 64 ==>
         &(val(iword x:int64) MOD 2 EXP k) = x rem &2 pow k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[GSYM INT_REM_EQ; DIMINDEX_64]
     (ISPEC `x:int` (INST_TYPE [`:64`,`:N`] VAL_IWORD_CONG))) THEN
  DISCH_THEN(MP_TAC o AP_TERM `\z:int. z rem &2 pow k`) THEN
  BETA_TAC THEN
  ASM_REWRITE_TAC[INT_REM_REM_POW_MIN; GSYM INT_OF_NUM_REM;
                  GSYM INT_OF_NUM_POW; ARITH_RULE `k <= 64 ==> MIN 64 k = k`] THEN
  ASM_SIMP_TAC[ARITH_RULE `k <= 64 ==> MIN 64 k = k`]);;

let TF_PACK_CONGRUENCE = prove
 (`!a b c d e:int.
    (&(bignum_of_wordlist (tf_pack60 (iword a) (iword b) (iword c)
                                     (iword d) (iword e))) ==
     tf_radix60 (a rem &2 pow 60) (b rem &2 pow 60)
                (c rem &2 pow 60) (d rem &2 pow 60) e)
      (mod (&2 pow 256))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TF_PACK_VALUE; GSYM INT_OF_NUM_ADD;
                                  GSYM INT_OF_NUM_MUL] THEN
  REWRITE_TAC[MATCH_MP (SPEC `60` (SPEC `x:int` TF_SUBRADIX)) (ARITH_RULE `60 <= 64`);
              MATCH_MP (SPEC `16` (SPEC `x:int` TF_SUBRADIX)) (ARITH_RULE `16 <= 64`);
              tf_radix60; int_congruent] THEN
  EXISTS_TAC `--(e div &2 pow 16):int` THEN
  REWRITE_TAC[INT_REM_DIV; GSYM INT_OF_NUM_POW] THEN CONV_TAC INT_RING);;

let TF_PACK_TOP = prove
 (`!e:int. --(&2 pow 15) <= e /\ e < &2 pow 15 ==>
     (bit 15 (iword e:int64) <=> bit 63 (iword e:int64))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `bit 15 (iword e:int64) <=> bit 15 (iword e:int16)`
  SUBST1_TAC THENL
   [REWRITE_TAC[BIT_IWORD; DIMINDEX_16; DIMINDEX_64; ARITH]; ALL_TAC] THEN
  REWRITE_TAC[REWRITE_RULE[DIMINDEX_16; ARITH] (ISPEC `iword e:int16` MSB_IVAL);
              REWRITE_RULE[DIMINDEX_64; ARITH] (ISPEC `iword e:int64` MSB_IVAL)] THEN
  IMP_REWRITE_TAC[IVAL_IWORD] THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_64; ARITH] THEN ASM_INT_ARITH_TAC);;

let TF_CARRY_STEP = prove
 (`!x y:int. abs x < &2 pow 63 /\ abs y < &2 pow 62 ==>
    abs(y + x div &2 pow 60) < &2 pow 63 /\
    word_add (iword y) (word_ishr (iword x) 60) = (iword(y + x div &2 pow 60):int64)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`x:int`;`(&2:int) pow 60`] INT_DIVISION) THEN ASM_INT_ARITH_TAC;
    REWRITE_TAC[IWORD_INT_ADD] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC X24_WORD_ISHR_IWORD_64 THEN ASM_INT_ARITH_TAC]);;

let TF_CARRY_TOP_BOUND = prove
 (`!a b c d e:int.
    abs(tf_radix60 (a rem &2 pow 60) (b rem &2 pow 60)
                   (c rem &2 pow 60) (d rem &2 pow 60) e) < &p_25519 ==>
    --(&2 pow 15) <= e /\ e < &2 pow 15`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun v -> MP_TAC(SPECL [v;`(&2:int) pow 60`] INT_DIVISION))
    [`a:int`;`b:int`;`c:int`;`d:int`] THEN
  REWRITE_TAC[tf_radix60; p_25519] THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;
