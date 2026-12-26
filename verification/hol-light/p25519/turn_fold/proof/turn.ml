needs "/work/model/layout.ml";;
(* Unlike the FF schedule, both destinations of the back edge prepare
   the signed matrix before consuming it. Include the full resident layout. *)
needs "/work/proof/update.ml";;

let tf_delayed_matrix = new_definition
 `tf_delayed_matrix u r v ss (st:armstate) <=>
    read Q18 st = x24_pack4 (--u) (--r) (--v) (--ss)`;;

let TF_MATRIX_ENTRY_TAC first =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tf_delayed_matrix; x24_matrix_layout; x24_register_layout;
              tf_constants; x24_pack4] THEN
  ENSURES_INIT_TAC "sentry" THEN
  ARM_STEPS_TAC TURN_FOLD_EXEC [first; first + 1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[WORD_RULE `word_sub (word 0) (iword(--x):int32) = iword x`;
              X24_SHL6_IWORD_32] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MONOTONE_MAYCHANGE_TAC;;

let TF_LOOP_MATRIX_ENTRY_N = prove
 (`!pc fl gl vl sl u r v ss.
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 1952) /\
          x24_register_layout fl gl vl sl s /\
          tf_delayed_matrix u r v ss s /\ tf_constants s)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 1960) /\
          x24_register_layout fl gl vl sl s /\
          x24_matrix_layout u r v ss s /\ tf_constants s)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 2)`,
  TF_MATRIX_ENTRY_TAC 489);;

let TF_EXIT_MATRIX_ENTRY_N = prove
 (`!pc fl gl vl sl u r v ss.
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 3252) /\
          x24_register_layout fl gl vl sl s /\
          tf_delayed_matrix u r v ss s /\ tf_constants s)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 3260) /\
          x24_register_layout fl gl vl sl s /\
          x24_matrix_layout u r v ss s /\ tf_constants s)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 2)`,
  TF_MATRIX_ENTRY_TAC 814);;

let TF_TURN_UPDATE_N =
 let raw = prove
 (`!pc fl gl vl sl u r v ss.
      x24_update_machine_safe u r v ss fl gl vl sl
      ==> ensures_n arm
           (\st. aligned_bytes_loaded st (word pc)
                  turn_fold_mc /\
                read PC st = word(pc + 1952) /\
                x24_register_layout fl gl vl sl st /\
                tf_delayed_matrix u r v ss st /\
                tf_constants st)
           (\st. aligned_bytes_loaded st (word pc)
                  turn_fold_mc /\
                read PC st = word(pc + 3248) /\
                x24_register_layout
                  (x24_row_output u v (&0) fl gl)
                  (x24_row_output r ss (&0) fl gl)
                  (x24_row_output u v
                    (x24_mont_digit u v vl sl) vl sl)
                  (x24_row_output r ss
                    (x24_mont_digit r ss vl sl) vl sl) st /\
                tf_constants st)
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [events])
           (\st. 2 + 322)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[CONJ_ASSOC] ENSURES_N_TRANS_SIMPLE) THEN
  EXISTS_TAC `\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
                   read PC st = word(pc + 1960) /\
                   x24_register_layout fl gl vl sl st /\
                   x24_matrix_layout u r v ss st /\ tf_constants st` THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
      MAYCHANGE_IDEMPOT_TAC;
      MATCH_ACCEPT_TAC(SPECL [`pc:num`;`fl:int list`;`gl:int list`;`vl:int list`;
        `sl:int list`;`u:int`;`r:int`;`v:int`;`ss:int`] TF_LOOP_MATRIX_ENTRY_N)];
    MATCH_MP_TAC TF_BODY_UPDATE_N_CORRECT THEN ASM_REWRITE_TAC[]]) in
  REWRITE_RULE[ARITH] raw;;
