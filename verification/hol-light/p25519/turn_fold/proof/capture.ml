(* SLI at 30 rather than 32 captures the low 48 bits before the final
   two limbs of F/G have been joined into Q0. *)
needs "/work/model/machine_code.ml";;
needs "/work/arithmetic/body_math.ml";;

let tf_capture = new_definition
 `tf_capture (s:armstate) <=>
    word_and (read X9 s) (word (2 EXP 48 - 1)) =
    word_and (ff_bfi30 (word_subword (read Q0 s) (0,64))) (word (2 EXP 48 - 1)) /\
    word_and (read X13 s) (word (2 EXP 48 - 1)) =
    word_and (ff_bfi30 (word_subword (read Q0 s) (64,64))) (word (2 EXP 48 - 1)) /\
    word_subword (read Q21 s) (0,64) = read X4 s /\
    (~read ZF s /\ (read NF s <=> read VF s) <=> ival(read X6 s) >= &0)`;;

let tf_capture_goal i j =
 subst [mk_small_numeral (4*i),`a:num`; mk_small_numeral (4*j),`b:num`;
        mk_small_numeral (j-i),`len:num`]
 `!pc. ensures_n arm
       (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
            read PC s = word(pc + a) /\
            read Q27 s = word 19807040610119340325750177791)
       (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
            read PC s = word(pc + b) /\ tf_capture s)
       (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
       (\s. len)`;;

let TF_CAPTURE_SIM_TAC i j low high =
 let bind at t = ABBREV_TAC
   (subst [mk_var("s"^string_of_int at,`:armstate`),`s:armstate`] t) in
 let q27 = [`read Q27 s = x`] in
 let bot = [`read Q0 s = x`; `read Q22 s = x`] @ q27 in
 let pair = [`read Q23 s = x`; `read Q18 s = x`;
             `read X9 s = x`; `read X13 s = x`] @ bot in
 GEN_TAC THEN ENSURES_INIT_TAC "sstart" THEN
 ARM_QUICKSTEPS_TAC TURN_FOLD_EXEC q27 ((i+1)--low) THEN
 bind low `lo = read Q22 s` THEN
 ARM_QUICKSTEPS_TAC TURN_FOLD_EXEC bot ((low+1)--high) THEN
 bind high `hi = read Q23 s` THEN
 ARM_QUICKSTEPS_TAC TURN_FOLD_EXEC pair ((high+1)--(j-3)) THEN
 bind (j-3) `q = read Q21 s` THEN
 bind (j-3) `k = read X6 s` THEN bind (j-3) `f = read X4 s` THEN
 ARM_STEPS_TAC TURN_FOLD_EXEC ((j-2)--j) THEN
 ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[tf_capture; ff_bfi30] THEN
 REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
 CONJ_TAC THENL [ALL_TAC; MONOTONE_MAYCHANGE_TAC];;

let TF_CMP_AFTER_ADD = prove
 (`!k:int64. (~(val (word_add k (word 1)) = 0) /\
  (ival (word_add k (word 1)) < &0 <=>
   ~(ival k + &1 = ival (word_add k (word 1)))) <=> ival k >= &0)`,
  GEN_TAC THEN
  ASM_CASES_TAC `val (k:int64) = 18446744073709551615` THENL
   [ASM_REWRITE_TAC[ival; VAL_WORD_ADD_CASES; DIMINDEX_64; VAL_WORD_1] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `val(k:int64) + 1 < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ival; VAL_WORD_ADD_CASES; DIMINDEX_64; VAL_WORD_1] THEN
  POP_ASSUM_LIST (fun ths -> MAP_EVERY MP_TAC ths) THEN
  MP_TAC(SPEC `val(k:int64)` INT_POS) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC);;

let TF_CAPTURE_TAC i j low high =
  TF_CAPTURE_SIM_TAC i j low high THEN
  REWRITE_TAC[TF_CMP_AFTER_ADD] THEN
  CONV_TAC(DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REPEAT CONJ_TAC THEN BITBLAST_TAC;;

let TF_CAPTURE_BODY_N = prove
 (tf_capture_goal 491 782, TF_CAPTURE_TAC 491 782 515 547);;
let TF_CAPTURE_OPENING_N = prove
 (tf_capture_goal 190 457, TF_CAPTURE_TAC 190 457 232 258);;
