(* Compose each set of twelve two-decision intervals. *)
needs "/work/proof/windows.ml";;

let tf_delta_range = new_definition
 `tf_delta_range d <=> abs d < &2 pow 60 /\ d = &2 * tf_half d + &1`;;

let TF_IVHALF = prove
 (`!a:int. abs a < &2 pow 61 ==> abs(ival(iword(tf_half a):int64)) < &2 pow 61`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs(tf_half a) < &2 pow 61` ASSUME_TAC THENL
   [REWRITE_TAC[tf_half] THEN MP_TAC(SPECL [`a:int`;`&2:int`] INT_DIVISION) THEN
    ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ival(iword(tf_half a):int64) = tf_half a` SUBST1_TAC THENL
   [MATCH_MP_TAC IVAL_IWORD THEN
    REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`] THEN ASM_INT_ARITH_TAC;
    FIRST_ASSUM MATCH_ACCEPT_TAC]);;

let TF_CANON_LANE = prove
 (`!d f g s. tf_lane 3 (tf_vec1 12 (d,f,g)) s <=>
              tf_lane 1 (tf_vec2 0 (d,f,g)) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tf_lane; tf_vec1; tf_vec2; tf_encoded; ARITH;
              X24_D_CANON_STAGE1; X24_CANON_STAGE1;
              BIT_LSB_IWORD; X24_CANON_G_PARITY;
              WORD_RULE `word_add (word 16777216) (x:int64) =
                         word_add x (word 16777216)`]);;

let TF_DOUBLE1 = prove
 (`!n d f g. n <= 10 /\ tf_delta_range d ==>
    abs(ival(FST(tf_vec1 n (d,f,g)))) < &2 pow 61 /\
    tf_word_step (tf_word_step (tf_vec1 n (d,f,g))) = tf_vec1 (n + 2) (d,f,g)`,
  REWRITE_TAC[tf_delta_range] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tf_vec1; tf_encoded; FST] THEN MATCH_MP_TAC TF_IVHALF THEN
    MP_TAC(SPECL [`n:num`;`d:int`;`f:int`;`g:int`] X24_DVEC1_BOUND) THEN
    MP_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LE] (ASSUME `n <= 10`)) THEN
    UNDISCH_TAC `abs(d:int) < &2 pow 60` THEN INT_ARITH_TAC;
    SUBGOAL_THEN
     `tf_word_step (tf_vec1 n (d,f,g)) = tf_vec1 (SUC n) (d,f,g)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC TF_WORD_STEP1;
      REWRITE_TAC[ARITH_RULE `n + 2 = SUC(SUC n)`] THEN MATCH_MP_TAC TF_WORD_STEP1] THEN
    REPEAT CONJ_TAC THEN (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE ASM_ARITH_TAC)]);;

let TF_DOUBLE2 = prove
 (`!n d f g. n <= 10 /\ tf_delta_range d ==>
    abs(ival(FST(tf_vec2 n (d,f,g)))) < &2 pow 61 /\
    tf_word_step (tf_word_step (tf_vec2 n (d,f,g))) = tf_vec2 (n + 2) (d,f,g)`,
  REWRITE_TAC[tf_delta_range] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tf_vec2; tf_encoded; FST] THEN MATCH_MP_TAC TF_IVHALF THEN
    MP_TAC(SPECL [`n:num`;`d:int`;`f:int`;`g:int`] X24_DVEC2_BOUND) THEN
    MP_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LE] (ASSUME `n <= 10`)) THEN
    UNDISCH_TAC `abs(d:int) < &2 pow 60` THEN INT_ARITH_TAC;
    SUBGOAL_THEN
     `tf_word_step (tf_vec2 n (d,f,g)) = tf_vec2 (SUC n) (d,f,g)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC TF_WORD_STEP2;
      REWRITE_TAC[ARITH_RULE `n + 2 = SUC(SUC n)`] THEN MATCH_MP_TAC TF_WORD_STEP2] THEN
    REPEAT CONJ_TAC THEN (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE ASM_ARITH_TAC)]);;

let tf_input_vector j =
 let k = mk_small_numeral (2*(j mod 6)) in
 subst [k,`i:num`] (if j < 6 then `tf_vec1 i (d,f,g)`
                    else `tf_vec2 i (d,f,g)`);;

let tf_boundary indices j =
 let m = fst(tf_pair_modes j 4) in
 subst [mk_small_numeral (4*List.nth indices j),`a:num`;
        mk_small_numeral m,`m:num`; tf_input_vector j,`q:int64#int64#int64`]
  `\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
       read PC s = word(pc + a) /\ tf_lane m q s`;;

let tf_window_goal indices last =
 subst [mk_small_numeral (4 * hd indices),`a:num`;
        mk_small_numeral (4 * List.nth indices 12),`b:num`;
        mk_small_numeral (List.nth indices 12 - hd indices),`len:num`;
        mk_small_numeral last,`m:num`]
 `!pc d f g. tf_delta_range d ==>
     ensures_n arm
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + a) /\ tf_lane 0 (tf_vec1 0 (d,f,g)) s)
      (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
           read PC s = word(pc + b) /\ tf_lane m (tf_vec2 12 (d,f,g)) s)
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
      (\s. len)`;;

let tf_chain_pairs indices pairs last =
 let single j =
  let k = mk_small_numeral (2*(j mod 6)) in
  let dbl = SPECL [k; `d:int`; `f:int`; `g:int`]
                  (if j < 6 then TF_DOUBLE1 else TF_DOUBLE2) in
  let h = ASSUME `tf_delta_range d` in
  let dbl' = MATCH_MP dbl (CONJ (ARITH_RULE(subst [k,`i:num`] `i <= 10`)) h) in
  let step = MATCH_MP (SPECL [`pc:num`;tf_input_vector j] (List.nth pairs j))
                     (CONJUNCT1 dbl') in
  MATCH_ACCEPT_TAC(REWRITE_RULE[CONJUNCT2 dbl'; ARITH; TF_CANON_LANE] step) in
 let rec chain j =
   if j = 11 then single j else
   let left = List.nth indices (j+1) - List.nth indices j
   and right = List.nth indices 12 - List.nth indices (j+1) in
   let eq = SYM(NUM_REDUCE_CONV
     (subst [mk_small_numeral left,`a:num`;mk_small_numeral right,`b:num`] `a+b:num`)) in
   GEN_REWRITE_TAC (RAND_CONV o ABS_CONV) [eq] THEN
   MATCH_MP_TAC(REWRITE_RULE[CONJ_ASSOC] ENSURES_N_TRANS_SIMPLE) THEN
   EXISTS_TAC (tf_boundary indices (j+1)) THEN
   CONJ_TAC THENL
    [CONJ_TAC THENL
      [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
       MAYCHANGE_IDEMPOT_TAC; single j];
     chain (j+1)] in
 prove(tf_window_goal indices last, REPEAT GEN_TAC THEN DISCH_TAC THEN chain 0);;

let TF_SCALAR_BODY_N = tf_chain_pairs tf_regular_indices tf_regular_pairs 4;;
let TF_SCALAR_OPENING_N = tf_chain_pairs tf_open_indices tf_open_pairs 4;;
let TF_SCALAR_CLOSING_N = tf_chain_pairs tf_close_indices tf_close_pairs 5;;
