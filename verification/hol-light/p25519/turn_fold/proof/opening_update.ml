needs "/work/proof/update.ml";;
needs "/work/proof/radix.ml";;
needs "/work/arithmetic/initial_vs.ml";;

let TF_OPENING_UPDATE_N = prove
 (`!pc fl gl vl sl u r v ss.
      x24_update_machine_safe u r v ss fl gl vl sl /\
      vl = x24_num30_limbs 0 /\ sl = x24_num30_limbs 1
      ==> ensures_n arm
           (\st. aligned_bytes_loaded st (word pc)
                  turn_fold_mc /\
                read PC st = word(pc + 760) /\
                tf_fg_layout fl gl st /\
                x24_matrix_layout u r v ss st /\
                tf_constants st)
           (\st. aligned_bytes_loaded st (word pc)
                  turn_fold_mc /\
                read PC st = word(pc + 1952) /\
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
           (\st. 298)`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[x24_update_machine_safe]
       (ASSUME X24_UPDATE_SAFE_TM)) THEN
  STRIP_TAC THEN
  MAP_EVERY
   (fun row ->
     MP_TAC(ASSUME(X24_ROW_SAFE_TM row)) THEN
     REWRITE_TAC[x24_row_machine_safe; x24_i32; x24_i64] THEN
     STRIP_TAC)
   X24_MACHINE_ROWS THEN
  REPEAT
   (FIRST_X_ASSUM
     (fun th ->
        if is_forall(concl th) then
          MAP_EVERY
           (fun i ->
              MP_TAC(SPEC (mk_small_numeral i) th) THEN
              REWRITE_TAC[ARITH] THEN TRY STRIP_TAC)
           (0--8)
        else failwith "not forall")) THEN
  REWRITE_TAC[tf_fg_layout; x24_register_layout; x24_matrix_layout; tf_constants] THEN
  ENSURES_INIT_TAC "s190" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[x24_pack4; x24_packtop]) THEN
  MAP_EVERY TF_QUICK_UPDATE_STEP_TAC (191--488) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[X24_ROW_OUTPUT_LENGTH] THEN
  ASM_SIMP_TAC[REWRITE_RULE[LET_DEF;LET_END_DEF] TF_INITIAL_VS] THEN
  REWRITE_TAC[x24_row_output; x24_pack4; x24_packtop] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  MAP_EVERY X24_ASSUME_MATCHED_IMP_TAC
   (filter (fun th -> vfree_in `fl:int list` (concl th))
    (X24_ROW_WORD_CARRY0_THMS' @
    X24_ROW_WORD_CARRY_NORM_THMS @
    X24_ROW_WORD_CARRY_TOP_THMS @
    X24_ROW_WORD_CARRY_TOP_ZERO_THMS)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[X24_ADD_SUB_ASSOC]) THEN
  REWRITE_TAC[X24_WORD_19_IWORD; X24_WORD_2097152_IWORD] THEN
  IMP_REWRITE_TAC[X24_WORD_SX_IWORD_32] THEN
  REWRITE_TAC[GSYM IWORD_INT_MUL; GSYM IWORD_INT_ADD] THEN
  REWRITE_TAC[X24_SUBWORD_IWORD_64_32;
              X24_CENTER_LANE0; X24_CENTER_LANE32;
              X24_CENTER_LANE64; X24_CENTER_LANE96;
              X24_MONT_WORD32'; X24_MONT_RAW_SWAP;GSYM tf_center;GSYM tf_init_m] THEN
  ASM_SIMP_TAC[TF_INITIAL_SHIFTS] THEN
  REWRITE_TAC[GSYM IWORD_INT_MUL; GSYM IWORD_INT_SUB; X24_MUL_19] THEN
  REWRITE_TAC[X24_ROW_BOTTOM_ALT_INT; X24_ADD_BOTTOM_ALT_INT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_MUL_RZERO; INT_SUB_RZERO]) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[TF_INITIAL_SHIFTS] THEN
  REWRITE_TAC[GSYM IWORD_INT_ADD;INT_ARITH `(m:int) * &2097152 + c = c + &2097152 * m`;
              GSYM tf_init_top] THEN
  ASM_SIMP_TAC[TF_INITIAL_SHIFTS] THEN
  REWRITE_TAC[X24_WORD_AND_IWORD_MASK30_LEFT; X24_MASK32_REM30;
    X24_PACK2_REM30_CORE] THEN
  IMP_REWRITE_TAC[X24_WORD_SX_IWORD_32] THEN
  REWRITE_TAC[GSYM IWORD_INT_MUL; GSYM IWORD_INT_ADD; INT_REM_REM] THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM IWORD_INT_ADD]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[X24_WORD_AND_IWORD_MASK30_LEFT;X24_PACK2_REM30_CORE;
              x24_row_digit; x24_row_stage; ARITH; INT_MUL_RZERO; INT_ADD_RID;
              INT_RING `(&64 * b) * y + (&64 * a) * x + c:int =
                         c + &64 * a * x + &64 * b * y`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MONOTONE_MAYCHANGE_TAC);;
