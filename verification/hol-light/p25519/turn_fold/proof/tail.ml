(* Join the last full V/S update with the separately scheduled scalar pairs.
   Only one biased packed word is live on the scalar side at this cut. *)
needs "/work/proof/opening.ml";;
needs "/work/proof/closing_update.ml";;

let tf_tail_state = define
 `tf_tail_state pc (fl,gl,vl,sl,u,r:int,v,ss:int,d:int) (st:armstate) <=>
    aligned_bytes_loaded st (word pc) turn_fold_mc /\
    read PC st = word(pc + 4296) /\ tf_last_rows fl gl vl sl st /\
    (?k. let t = (k,--x24_radix30 fl,--x24_radix30 gl) in
         u = x24_mat2 12 t$1$1 /\ v = x24_mat2 12 t$1$2 /\
         read X4 st = word_add (iword (x24_fvec2 12 t)) (word 4096))`;;

let TF_ENTER_TAIL_N = prove
 (`!pc fl gl vl sl u r v ss d.
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 3252) /\ tf_active (fl,gl,vl,sl,u,r,v,ss,d) s)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 3260) /\
          x24_register_layout fl gl vl sl s /\ tf_constants s /\
          x24_matrix_layout u r v ss s /\
          tf_lane 0 (tf_vec1 0
            (d,--x24_radix30 (x24_row_output u v (&0) fl gl),
               --x24_radix30 (x24_row_output r ss (&0) fl gl))) s)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 2)`,
  REWRITE_TAC[tf_active;tf_lane;tf_vec1;tf_encoded;ARITH] THEN
  TF_MATRIX_ENTRY_TAC 814);;

let TF_TAIL_N = prove
 (`!pc n q. tf_resident n 22 q ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 3252) /\ tf_active q s)
     (tf_tail_state pc (tf_round q))
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 261)`,
  REWRITE_TAC[FORALL_PAIR_THM;tf_resident] THEN
  MAP_EVERY X_GEN_TAC [`pc:num`;`n:num`;`fl:int list`;`gl:int list`;
    `vl:int list`;`sl:int list`;`u:int`;`r:int`;`v:int`;`ss:int`;`d:int`] THEN
  DISCH_TAC THEN
  let bd = ASSUME `x24_regular_boundary n 22 fl gl vl sl u r v ss d` in
  let safe = MATCH_MP X24_REGULAR_BOUNDARY_MACHINE_SAFE bd
  and delta = MATCH_MP TF_RESIDENT_DELTA (CONJ (ARITH_RULE `22 <= 23`) bd) in
  let args = [`pc:num`;`fl:int list`;`gl:int list`;
    `vl:int list`;`sl:int list`;`u:int`;`r:int`;`v:int`;`ss:int`] in
  let enter = SPECL (args @ [`d:int`]) TF_ENTER_TAIL_N
  and update = MATCH_MP (SPECL args TF_CLOSING_UPDATE_N) safe
  and scal = MATCH_MP (SPECL [`pc:num`;`d:int`;
    `--x24_radix30 (x24_row_output u v (&0) fl gl)`;
    `--x24_radix30 (x24_row_output r ss (&0) fl gl)`] TF_SCALAR_CLOSING_N) delta in
  TF_CUT_TAC 2 259 (tf_post enter) THENL [MATCH_ACCEPT_TAC enter; ALL_TAC] THEN
  TF_MERGE_TAC update scal []
    (REWRITE_TAC[tf_round;tf_tail_state;LET_DEF;LET_END_DEF;tf_lane;
                 tf_vec2;tf_encoded;ARITH] THEN
     STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `d:int` THEN ASM_REWRITE_TAC[]));;
