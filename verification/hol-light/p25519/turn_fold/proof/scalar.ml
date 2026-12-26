(* Modes 0 and 1 read X5 directly. Mode 0 also uses the signed X8
   prepared by the previous pass. Mode 2 reads the deferred shift of X11.
   Modes 3 and 4 are the two biased endpoints. Mode 5 needs only F. *)
needs "/work/proof/packed.ml";;

let tf_lane = define
 `tf_lane m (k:int64,f:int64,g:int64) (s:armstate) <=>
    read X1 s = word 4096 /\ read X7 s = word 16777216 /\
    (m = 0 ==> read X8 s = tf_signed_f k f) /\
    (m < 4 ==> (read ZF s <=> ~bit 0 g)) /\
    (m < 5 ==> read X6 s = k) /\
    read X4 s = (if m = 3 then
                   word_and (word_add f (word 16777216)) (word 18446744073676001279)
                 else if 4 <= m then word_add f (word 4096) else f) /\
    (if m = 2 then word_ishr (read X11 s) 1 = g
     else if m = 3 then read X5 s =
            word_and (word_add (word 16777216) g) (word 18446744073676001279)
     else if m = 4 then read X5 s = word_add (word 4096) g
     else if m = 5 then T else read X5 s = g)`;;

let TF_ADJUST = prove
 (`!g:int64. !k:int64. !f:int64.
    (if ~(ival k >= &0 /\ bit 0 g) then (if bit 0 g then f else word 0)
     else word_neg (if bit 0 g then f else word 0)) =
    (if bit 0 g then tf_signed_f k f else word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tf_signed_f] THEN
  BOOL_CASES_TAC `bit 0 (g:int64)` THEN BOOL_CASES_TAC `ival(k:int64) >= &0` THEN
  REWRITE_TAC[]);;

let tf_pair_goal i j m n =
  subst [mk_small_numeral (4*i),`a:num`; mk_small_numeral (4*j),`b:num`;
         mk_small_numeral (j-i),`len:num`;
         mk_small_numeral m,`m:num`; mk_small_numeral n,`n:num`]
   `!pc q. abs (ival(FST q)) < &2 pow 61 ==>
      ensures_n arm
       (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
            read PC s = word(pc + a) /\ tf_lane m q s)
       (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
            read PC s = word(pc + b) /\ tf_lane n (tf_word_step (tf_word_step q)) s)
       (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
       (\s. len)`;;

let TF_PAIR_SIM_TAC i j m =
  REWRITE_TAC[FORALL_PAIR_THM; FST; tf_lane; ARITH] THEN
  MAP_EVERY X_GEN_TAC [`pc:num`;`k:int64`;`f:int64`;`g:int64`] THEN
  DISCH_TAC THEN ENSURES_INIT_TAC "senter" THEN
  (if m = 2 then ABBREV_TAC `gg = read X11 senter` else ALL_TAC) THEN
  ARM_QUICKSTEPS_TAC TURN_FOLD_EXEC (`read X1 (s:armstate) = (x:int64)` :: TF_PAIR_PATS)
    ((i+1)--j) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[WORD_SUB_0; X24_COND_SIMPLE; VAL_WORD_AND_2_ISHR; TF_ADJUST;
                  tf_word_step; LET_DEF; LET_END_DEF; tf_lane; ARITH] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONJ_TAC THENL [ALL_TAC; MONOTONE_MAYCHANGE_TAC];;

let TF_PAIR_REDUCE_TAC =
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
  TRY (COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

let tf_prove_pair (i,j,m,n) =
  prove(tf_pair_goal i j m n, TF_PAIR_SIM_TAC i j m THEN TF_PAIR_REDUCE_TAC);;

(* Instruction numbers are counts of words already executed in the static
   listing. They include all interleaved SIMD instructions. *)
let tf_regular_indices = [491;519;536;568;585;615;649;665;695;712;742;759;782];;
let tf_open_indices = [190;213;238;255;280;305;334;358;383;403;420;437;457];;
let tf_close_indices = [815;846;863;880;913;930;951;983;1000;1017;1045;1062;1074];;

let tf_pair_modes j last =
 (if j = 0 then 0 else if j = 6 then 1 else 2),
 (if j = 5 then 3 else if j = 11 then last else 2);;

let tf_check_pairs indices last =
 List.mapi (fun j i ->
    let m,n = tf_pair_modes j last in
    let k = List.nth indices (j+1) in
    Printf.printf "TF_PAIR %d..%d\n%!" (i+1) k;
    tf_prove_pair (i,k,m,n)) (butlast indices);;
