(* x5 tracks the negative of the reduced low word modulo 2^36. *)
needs "/work/arithmetic/support.ml";;
needs "/work/model/machine_code.ml";;

let TF_SUB_OF_ACCUM = prove
 (`!x y z:int64. !c:bool.
      --(&2 pow 64) * &(bitval c) + &(val z) = &(val x) - &(val y)
      ==> z = word_sub x y`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_64] THEN
  MP_TAC(SPEC `x:int64` VAL_BOUND_64) THEN
  MP_TAC(SPEC `y:int64` VAL_BOUND_64) THEN
  MP_TAC(SPEC `z:int64` VAL_BOUND_64) THEN
  BOOL_CASES_TAC `c:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  REWRITE_TAC[REAL_ARITH `--a * b + x = y - z <=> x + z = y + a * b`;
              REAL_OF_NUM_CLAUSES] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let TF_REDUCTION_SEED_N_CORRECT = prove
 (`!x n pc.
      n < 2 EXP 256
      ==> ensures_n arm
           (\s. aligned_bytes_loaded s (word pc)
                  turn_fold_mc /\
                read PC s = word pc /\
                read X1 s = x /\
                bignum_from_memory (x,4) s = n)
           (\s. aligned_bytes_loaded s (word pc)
                  turn_fold_mc /\
                read PC s = word (pc + 108) /\
                bignum_of_wordlist
                 [read X10 s;
                  read X2 s; read X13 s;
                  word_and (read X14 s)
                           (word 9223372036854775807)] =
                n MOD p_25519 /\
                read X4 s = word 18446181123756130323 /\
                read X5 s =
                  word_or
                   (word_and (word_neg (read X10 s))
                             (word 68719476735))
                   (word 13835058055282163712) /\
                read X7 s = word 68719476736 /\
                read Q27 s = word 340282366920938463463374607431768211455 /\
                read Q28 s = word 1329227916866238350086128051511361535 /\
                read Q31 s = word 1505335088121510551759420915731)
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [events])
           (\s. 27)`,
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `bignum_from_memory (x,4) s0` THEN
  ABBREV_TAC `b <=> bit 63 (n_3:int64)` THEN
  SUBGOAL_THEN
   `val(n_3:int64) DIV 2 EXP 63 = bitval b /\
    n DIV 2 EXP 255 = bitval b`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    EXPAND_TAC "b" THEN REWRITE_TAC[BIT_VAL] THEN
    SUBGOAL_THEN `val(n_3:int64) DIV 2 EXP 63 < 2` MP_TAC THENL
     [MP_TAC(SPEC `n_3:int64` VAL_BOUND_64) THEN ARITH_TAC;
      SPEC_TAC(`val(n_3:int64) DIV 2 EXP 63`,`bb:num`)] THEN
    CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[ARITH; BITVAL_CLAUSES];
    ALL_TAC] THEN
  ARM_ACCSTEPS_TAC TURN_FOLD_EXEC
   [12;15;18;19;22;23;25;27] (1--27) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONJ_TAC THENL [ALL_TAC; MONOTONE_MAYCHANGE_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `sum_s22:int64 = word_sub sum_s12
        (if ~carry_s19 then word 19 else word 0)` SUBST1_TAC THENL
     [MATCH_MP_TAC TF_SUB_OF_ACCUM THEN EXISTS_TAC `carry_s22:bool` THEN
      FIRST_ASSUM MATCH_ACCEPT_TAC;
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      BOOL_CASES_TAC `carry_s19:bool` THEN REWRITE_TAC[] THEN CONV_TAC WORD_RULE]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_0]) THEN
  SUBGOAL_THEN
   `(if ival(n_3:int64) < &0 then word 38 else word 19):int64 =
    (if b then word 38 else word 19)`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "b" THEN REWRITE_TAC[X24_MSB_IVAL64]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&(val(if b then word 38 else word 19:int64)):real =
    &19 * (&1 + &(bitval b))`
  SUBST_ALL_TAC THENL
   [BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&(val(word_or n_3 (word 9223372036854775808):int64)):real =
    &(val n_3) + &2 pow 63 * (&1 - &(bitval b))`
  SUBST_ALL_TAC THENL
   [ONCE_REWRITE_TAC[WORD_BITWISE_RULE
     `word_or x m = word_or (word_and x (word_not m)) m`] THEN
    SIMP_TAC[VAL_WORD_OR_DISJOINT; WORD_BITWISE_RULE
     `word_and (word_and x (word_not m)) m = word 0`] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 63 - 1`)] THEN
    REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_MOD; GSYM REAL_OF_NUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC[VAL_WORD_AND_MASK_WORD; ADD_CLAUSES; MULT_CLAUSES] THEN
  REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 63 - 1`);
              VAL_WORD_AND_MASK_WORD] THEN
  DISCARD_STATE_TAC "s27" THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`255`;
    `if n < (bitval b + 1) * p_25519
     then &n - &(bitval b) * &p_25519
     else &n - (&(bitval b) + &1) * &p_25519:real`] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
    REWRITE_TAC[p_25519] THEN ARITH_TAC;
    REWRITE_TAC[p_25519] THEN ARITH_TAC;
    SUBGOAL_THEN
     `n < (bitval b + 1) * p_25519 <=> ~carry_s19`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN
      EXISTS_TAC `256` THEN EXPAND_TAC "n" THEN
      REWRITE_TAC[p_25519; bignum_of_wordlist] THEN
      REWRITE_TAC[REAL_BITVAL_NOT; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      REWRITE_TAC[REAL_BITVAL_NOT] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      EXPAND_TAC "n" THEN REWRITE_TAC[COND_SWAP; bignum_of_wordlist] THEN
      REWRITE_TAC[p_25519; GSYM REAL_OF_NUM_CLAUSES] THEN
      REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 63 - 1`)] THEN
      REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN
      REWRITE_TAC[REAL_OF_NUM_MOD; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_CASES_TAC `carry_s19:bool` THEN
      ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC WORD_REDUCE_CONV THEN REAL_INTEGER_TAC];
    ASM_SIMP_TAC[REAL_OF_NUM_MOD] THEN
    SUBGOAL_THEN `n < 2 EXP (64 * 4)` ASSUME_TAC THENL
     [UNDISCH_TAC `n < 2 EXP 256` THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `n DIV p_25519 =
      if n < (bitval b + 1) * p_25519
      then bitval b else bitval b + 1`
    SUBST1_TAC THENL
     [MP_TAC(MATCH_MP
       (EQT_ELIM
         ((REWRITE_CONV[p_25519] THENC (EQT_INTRO o ARITH_RULE))
          `n < 2 EXP (64 * 4)
           ==> n DIV p_25519 =
               if n < (n DIV 2 EXP 255 + 1) * p_25519
               then n DIV 2 EXP 255 else n DIV 2 EXP 255 + 1`))
       (ASSUME `n < 2 EXP (64 * 4)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_OF_NUM_ADD]]);;
