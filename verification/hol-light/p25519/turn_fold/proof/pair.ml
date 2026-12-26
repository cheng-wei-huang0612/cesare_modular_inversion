(* The first two packed decisions of a regular pass. Delta is represented
   by k = (d-1)/2. The register holding the first intermediate is k'-1. *)
needs "/work/model/machine_code.ml";;
needs "/work/arithmetic/paired_delta.ml";;

let tf_signed_f = new_definition
 `tf_signed_f (k:int64) (f:int64) = if ival k >= &0 then word_neg f else f`;;

let tf_word_step = define
 `tf_word_step (k:int64,f:int64,g:int64) =
    let odd = bit 0 g in
    let swap = (ival k >= &0 /\ odd) in
    ((if swap then word_neg k else word_add k (word 1)),
    (if swap then g else f),
    word_ishr (word_add g (if odd then tf_signed_f k f else word 0)) 1)`;;

let tf_after_pair = define
 `tf_after_pair (k:int64,f:int64,g:int64) (s:armstate) <=>
    read X6 s = k /\ read X4 s = f /\ read X5 s = g /\
    (read ZF s <=> ~bit 0 g)`;;

let TF_PAIR_PATS = X24_QPATS_SCALAR @
 [`read X8 (s:armstate) = (x:int64)`; `abs(x:int) < y`];;

let TF_FIRST_PAIR_N = prove
 (`!pc k f g. abs (ival k) < &2 pow 61 ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 1964) /\ read X6 s = k /\
          read X4 s = f /\ read X5 s = g /\
          read X8 s = tf_signed_f k f /\ (read ZF s <=> ~bit 0 g))
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 2080) /\
          tf_after_pair (tf_word_step (tf_word_step (k,f,g))) s)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 29)`,
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s491" THEN
  ARM_QUICKSTEPS_TAC TURN_FOLD_EXEC TF_PAIR_PATS (492--520) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[WORD_SUB_0; X24_COND_SIMPLE; VAL_WORD_AND_2_ISHR;
                  tf_word_step; LET_DEF; LET_END_DEF; tf_after_pair] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONJ_TAC THENL [ALL_TAC; MONOTONE_MAYCHANGE_TAC] THEN
  ABBREV_TAC `y:int64 = if ~(ival k >= &0 /\ bit 0 (g:int64))
                         then k else word_not k` THEN
  SUBGOAL_THEN
    `(if ival k >= &0 /\ bit 0 (g:int64) then word_neg k
      else word_add k (word 1)):int64 = word_add y (word 1)`
  SUBST1_TAC THENL
   [EXPAND_TAC "y" THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST; ALL_TAC] THEN
  ABBREV_TAC `h = word_ishr
    (word_add g (if bit 0 g then tf_signed_f k f else word 0)) 1` THEN
  SUBGOAL_THEN `abs(ival(y:int64)) < &2 pow 62` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN COND_CASES_TAC THEN REWRITE_TAC[IVAL_WORD_NOT] THEN
    UNDISCH_TAC `abs(ival(k:int64)) < &2 pow 61` THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ival (word_add y (word 1):int64) = ival y + &1 /\
    ival (word_add y (word 2):int64) = ival y + &2` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IVAL_IWORD_GALOIS; DIMINDEX_64; ARITH_RULE `64 - 1 = 63`; IWORD_INT_ADD;
                GSYM WORD_IWORD; IWORD_IVAL] THEN
    UNDISCH_TAC `abs(ival(y:int64)) < &2 pow 62` THEN INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[tf_signed_f; VAL_EQ_0; GSYM IVAL_EQ_0] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_ARITH `~(x + &2:int = &0) /\ ~(x + &2 < &0) <=> x + &1 >= &0`;
              TAUT `(if p then q else F) <=> p /\ q`;
              TAUT `(if p then q else T) <=> p ==> q`;
              TAUT `~(p ==> q) <=> ~q /\ p`;
              INT_ARITH `~(x:int < &0) <=> x >= &0`; COND_SWAP] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;
