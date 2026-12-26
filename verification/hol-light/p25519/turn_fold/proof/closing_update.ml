(* The closing pass keeps the low 48 bits of F/G and the entire V/S.
   The top two signed limbs are also copied out to W17 and W3. *)
needs "/work/proof/update.ml";;
needs "/work/arithmetic/body_math.ml";;

let tf_project48 = new_definition
 `tf_project48 l (w:int64) <=>
    word_and w (word 281474976710655) =
    word_and (ff_bfi30 (word_join (iword(EL 1 l):int32)
                                 (iword(EL 0 l):int32):int64))
             (word 281474976710655)`;;

let tf_last_rows = new_definition
 `tf_last_rows fl gl vl sl (s:armstate) <=>
    tf_project48 fl (read X9 s) /\ tf_project48 gl (read X13 s) /\
    x24_vs_layout vl sl s /\
    read X17 s = word_zx(iword(EL 8 vl):int32) /\
    read X3 s = word_zx(iword(EL 8 sl):int32) /\
    read Q29 s = word 559674949893861557636250497685637659`;;

let TF_CLOSING_KEEP = [`read X9 s = x`; `read X13 s = x`;
    `read X17 s = x`; `read X3 s = x`] @ X24_QPATS_UPDATE;;

let TF_CLOSING_STEP_TAC n =
 ARM_QUICKSTEP_TAC TURN_FOLD_EXEC TF_CLOSING_KEEP
  ("s" ^ string_of_int n) THEN TRY(X24_SIMD_SIMPLIFY_TAC []);;

let TF_PROJECT_WORD = prove
 (`!x y:int64.
    word_and (word_or (word_shl y 30) (word_and x (word 1073741823)))
             (word 281474976710655) =
    word_and (ff_bfi30 (word_join
      (word_subword (word_and y (word 1073741823)) (0,32):int32)
      (word_subword (word_and x (word 1073741823)) (0,32):int32)))
      (word 281474976710655)`,
  REWRITE_TAC[ff_bfi30] THEN BITBLAST_TAC);;

let TF_PROJECT_TAC =
  REWRITE_TAC[TF_PROJECT_WORD;GSYM IWORD_INT_ADD;X24_WORD_AND_IWORD_MASK30;
    X24_SUBWORD_IWORD_64_32; x24_row_digit;x24_row_stage;INT_MUL_RZERO;
    INT_ADD_RID;INT_RING `(&64 * b) * y + (&64 * a) * x + c:int =
       c + &64 * a * x + &64 * b * y`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[INT_ADD_RID];;

let TF_CLOSING_UPDATE_N = prove
 (`!pc fl gl vl sl u r v ss.
      x24_update_machine_safe u r v ss fl gl vl sl
      ==> ensures_n arm
           (\st. aligned_bytes_loaded st (word pc)
                  turn_fold_mc /\
                read PC st = word(pc + 3260) /\
                x24_register_layout fl gl vl sl st /\
                x24_matrix_layout u r v ss st /\
                tf_constants st)
           (\st. aligned_bytes_loaded st (word pc)
                  turn_fold_mc /\
                read PC st = word(pc + 4296) /\
                tf_last_rows
                  (x24_row_output u v (&0) fl gl)
                  (x24_row_output r ss (&0) fl gl)
                  (x24_row_output u v
                    (x24_mont_digit u v vl sl) vl sl)
                  (x24_row_output r ss
                    (x24_mont_digit r ss vl sl) vl sl) st)
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [events])
           (\st. 259)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "updatesafe") THEN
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
  REWRITE_TAC[tf_last_rows;tf_project48;x24_vs_layout;x24_register_layout; x24_matrix_layout; tf_constants] THEN
  ENSURES_INIT_TAC "s815" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[x24_pack4; x24_packtop]) THEN
  MAP_EVERY TF_CLOSING_STEP_TAC (816--1074) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[X24_ROW_OUTPUT_LENGTH] THEN
  REWRITE_TAC[x24_row_output; x24_pack4; x24_packtop] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  MAP_EVERY X24_ASSUME_MATCHED_IMP_TAC
   (X24_ROW_WORD_CARRY0_THMS' @
    X24_ROW_WORD_CARRY_NORM_THMS @
    X24_ROW_WORD_CARRY_TOP_THMS @
    X24_ROW_WORD_CARRY_TOP_ZERO_THMS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[X24_ADD_SUB_ASSOC]) THEN
  REWRITE_TAC[X24_WORD_19_IWORD; X24_WORD_2097152_IWORD] THEN
  IMP_REWRITE_TAC[X24_WORD_SX_IWORD_32] THEN
  REWRITE_TAC[GSYM IWORD_INT_MUL; GSYM IWORD_INT_ADD] THEN
  REWRITE_TAC[X24_SUBWORD_IWORD_64_32;
              X24_CENTER_LANE0; X24_CENTER_LANE32;
              X24_CENTER_LANE64; X24_CENTER_LANE96;
              X24_MONT_WORD32'; X24_MONT_RAW_SWAP] THEN
  IMP_REWRITE_TAC[X24_WORD_SX_IWORD_32] THEN
  REWRITE_TAC[GSYM IWORD_INT_MUL; GSYM IWORD_INT_SUB; X24_MUL_19] THEN
  REWRITE_TAC[X24_ROW_BOTTOM_ALT_INT; X24_ADD_BOTTOM_ALT_INT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_MUL_RZERO; INT_SUB_RZERO]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_BLAST `!x y:int64. (word_subword (word_join x y:int128) (0,64):int64) = y`;
    WORD_BLAST `!x y:int64. (word_subword (word_join x y:int128) (64,64):int64) = x`;
    WORD_BLAST `!x y:int64. (word_subword (word_join x y:int128) (0,32):int32) = word_subword y (0,32)`;
    WORD_BLAST `!x y:int64. (word_subword (word_join x y:int128) (64,32):int32) = word_subword x (0,32)`;X24_SUBWORD_IWORD_64_32] THEN
  REPEAT CONJ_TAC THENL
   [TF_PROJECT_TAC;
    TF_PROJECT_TAC;
    X24_MONT_PAIR_TAC;
    X24_MONT_PAIR_TAC;
    X24_MONT_PAIR_TAC;
    X24_MONT_TOPPAIR_TAC;
    X24_MONT_TOP_TAC;
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    MONOTONE_MAYCHANGE_TAC]);;
