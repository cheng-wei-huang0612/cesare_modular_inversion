(* A conditional composition theorem. The antecedent is deliberately
   explicit and contains all remaining register-value refinements. *)
needs "/work/proof/steps.ml";;
needs "/work/arithmetic/result.ml";;

let tf_register_goal =
 `!x n pc. n < 2 EXP 256 ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word pc /\ read X1 s = x /\
          bignum_from_memory (x,4) s = n)
     (\s. bignum_of_wordlist [read X8 s; read X3 s; read X12 s; read X5 s] =
          tf_last (tf_at n 23))
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 7976)`;;

let tf_before_stores_goal =
 `!z x n pc. n < 2 EXP 256 ==>
    ensures_n arm
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word pc /\ read X0 s = z /\ read X1 s = x /\
          bignum_from_memory (x,4) s = n)
     (\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4604) /\ read X0 s = z /\
          bignum_of_wordlist [read X8 s; read X3 s; read X12 s; read X5 s] =
            if p_25519 divides n then 0 else inverse_mod p_25519 n)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events])
     (\s. 7976)`;;

let TF_MERGE_IF_REGISTERS = prove
 (mk_imp(tf_register_goal,tf_before_stores_goal),
  DISCH_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_N_POSTCONDITION_THM THEN
  EXISTS_TAC
   `\s. (aligned_bytes_loaded s (word pc) turn_fold_mc /\
         read PC s = word(pc + 4604) /\ read X0 s = z) /\
        bignum_of_wordlist [read X8 s; read X3 s; read X12 s; read X5 s] =
        tf_last (tf_at n 23)` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[TF_PIPELINE_INVERSE] THEN MESON_TAC[];
    MATCH_MP_TAC ENSURES_N_CONJ THEN CONJ_TAC THEN
    MATCH_MP_TAC ENSURES_N_PRECONDITION_THM THENL
     [EXISTS_TAC
       `\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
            read PC s = word pc /\ read X0 s = z` THEN
      CONJ_TAC THENL [SIMP_TAC[]; MATCH_ACCEPT_TAC
        (SPECL [`pc:num`;`z:int64`] TF_BEFORE_STORE_N)];
      EXISTS_TAC
       `\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
            read PC s = word pc /\ read X1 s = x /\
            bignum_from_memory (x,4) s = n` THEN
      CONJ_TAC THENL [SIMP_TAC[]; MATCH_MP_TAC (ASSUME tf_register_goal) THEN
        ASM_REWRITE_TAC[]]]]);;

let tf_core_bounded_goal =
 `!z x n pc.
      n < 2 EXP 256 /\ nonoverlapping (word pc,4616) (z,32)
      ==> ensures_n arm
       (\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
             read PC st = word pc /\ read X0 st = z /\ read X1 st = x /\
             bignum_from_memory (x,4) st = n)
       (\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
             read PC st = word(pc + 4612) /\
             bignum_from_memory (z,4) st =
               if p_25519 divides n then 0 else inverse_mod p_25519 n)
       (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes(z,32)])
       (\st. 7978)`;;

let TF_LIFT_STORES = prove
 (mk_imp(tf_before_stores_goal,tf_core_bounded_goal),
  DISCH_TAC THEN
    REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC (RAND_CONV o ABS_CONV) [ARITH_RULE `7978 = 7976 + 2`] THEN
    MATCH_MP_TAC(REWRITE_RULE[CONJ_ASSOC] ENSURES_N_TRANS_SIMPLE) THEN
    EXISTS_TAC
     `\s. aligned_bytes_loaded s (word pc) turn_fold_mc /\
          read PC s = word(pc + 4604) /\ read X0 s = z /\
          bignum_of_wordlist [read X8 s;read X3 s;read X12 s;read X5 s] =
          if p_25519 divides n then 0 else inverse_mod p_25519 n` THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        MAYCHANGE_IDEMPOT_TAC;
        MATCH_MP_TAC ENSURES_N_FRAME_SUBSUMED THEN
        EXISTS_TAC
         `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events]` THEN
        CONJ_TAC THENL
         [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
          SUBSUMED_MAYCHANGE_TAC;
          MATCH_MP_TAC (ASSUME tf_before_stores_goal) THEN ASM_REWRITE_TAC[]]];
      MATCH_MP_TAC TF_FINAL_STORES_VALUE_N_CORRECT THEN ASM_REWRITE_TAC[]]);;

let tf_core_goal =
 `!z x n pc.
    nonoverlapping (word pc,4616) (z,32)
    ==> ensures_n arm
     (\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
           read PC st = word pc /\ read X0 st = z /\ read X1 st = x /\
           bignum_from_memory (x,4) st = n)
     (\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
           read PC st = word(pc + 4612) /\
           bignum_from_memory (z,4) st =
             if p_25519 divides n then 0 else inverse_mod p_25519 n)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(z,32)])
     (\st. 7978)`;;

let TF_LIFT_BOUND = prove
 (mk_imp(tf_core_bounded_goal,tf_core_goal),
  DISCH_TAC THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n < 2 EXP 256` THENL
   [MATCH_MP_TAC (ASSUME tf_core_bounded_goal) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `n < 2 EXP 256` THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC ENSURES_N_PRECONDITION_THM THEN
    EXISTS_TAC `\st:armstate. F` THEN CONJ_TAC THENL
     [X_GEN_TAC `st:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
      MP_TAC(SPECL [`4`; `x:int64`; `st:armstate`]
        BIGNUM_FROM_MEMORY_BOUND) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
      UNDISCH_TAC `~(n < 2 EXP 256)` THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[ENSURES_N_TRIVIAL]]]);;

let TF_INVERSE_OR_ZERO_CANONICAL = prove
 (`!n. (if p_25519 divides n then 0 else inverse_mod p_25519 n) < p_25519`,
  GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[INVERSE_MOD_BOUND; p_25519] THEN ARITH_TAC);;

let tf_lr_goal =
 `!z x n pc returnaddress.
    nonoverlapping (word pc,4616) (z,32)
    ==> ensures_n arm
     (\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
           read PC st = word pc /\ read X0 st = z /\ read X1 st = x /\
           bignum_from_memory (x,4) st = n /\ read X30 st = returnaddress)
     (\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
           read PC st = word(pc + 4612) /\
           bignum_from_memory (z,4) st =
             (if p_25519 divides n then 0 else inverse_mod p_25519 n) /\
           read X30 st = returnaddress)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(z,32)])
     (\st. 7978)`;;

let TF_LIFT_LR = prove
 (mk_imp(tf_core_goal,tf_lr_goal),
  DISCH_TAC THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ::
              !simulation_precanon_thms) THEN
  ENSURES_FORGET_COMPONENTS_TAC [`X30`] THEN
  MATCH_ACCEPT_TAC(REWRITE_RULE(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ::
                  !simulation_precanon_thms)
    (MATCH_MP (SPECL [`z:int64`; `x:int64`; `n:num`; `pc:num`] (ASSUME tf_core_goal))
      (ASSUME `nonoverlapping (word pc:int64,4616) (z:int64,32)`))));;

let tf_raw_return_goal =
 `!z x n pc returnaddress.
      nonoverlapping (word pc,4616) (z,32)
      ==> ensures_n arm
       (\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
             read PC st = word pc /\ read X0 st = z /\ read X1 st = x /\
             bignum_from_memory (x,4) st = n /\ read X30 st = returnaddress)
       (\st. read PC st = returnaddress /\
             bignum_from_memory (z,4) st =
               if p_25519 divides n then 0 else inverse_mod p_25519 n)
       (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes(z,32)])
       (\st. 7979)`;;

let TF_LIFT_RET = prove
 (mk_imp(tf_lr_goal,tf_raw_return_goal),
  DISCH_TAC THEN
    REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC (RAND_CONV o ABS_CONV) [ARITH_RULE `7979 = 7978 + 1`] THEN
    MATCH_MP_TAC(REWRITE_RULE[CONJ_ASSOC] ENSURES_N_TRANS_SIMPLE) THEN
    EXISTS_TAC
     `\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
           read PC st = word(pc + 4612) /\
           bignum_from_memory (z,4) st =
             (if p_25519 divides n then 0 else inverse_mod p_25519 n) /\
           read X30 st = returnaddress` THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        MAYCHANGE_IDEMPOT_TAC;
        MATCH_MP_TAC (ASSUME tf_lr_goal) THEN ASM_REWRITE_TAC[]];
      MATCH_ACCEPT_TAC(SPECL
       [`pc:num`; `z:int64`;
        `if p_25519 divides n then 0 else inverse_mod p_25519 n`;
        `returnaddress:int64`] TF_RET_N_CORRECT)]);;

let tf_abi_n_goal =
 `!z x n pc returnaddress.
    nonoverlapping (word pc,4616) (z,8 * 4)
    ==> ensures_n arm
     (\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
           read PC st = word pc /\ read X30 st = returnaddress /\
           C_ARGUMENTS [z;x] st /\ bignum_from_memory (x,4) st = n)
     (\st. read PC st = returnaddress /\
           bignum_from_memory (z,4) st =
             (if p_25519 divides n then 0 else inverse_mod p_25519 n) /\
           bignum_from_memory (z,4) st < p_25519)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bignum(z,4)])
     (\st. 7979)`;;

let TF_LIFT_ABI = prove
 (mk_imp(tf_raw_return_goal,tf_abi_n_goal),
  DISCH_TAC THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_N_POSTCONDITION_THM THEN
  EXISTS_TAC
   `\st. read PC st = returnaddress /\
         bignum_from_memory (z,4) st =
           if p_25519 divides n then 0 else inverse_mod p_25519 n` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN SIMP_TAC[TF_INVERSE_OR_ZERO_CANONICAL];
    MATCH_MP_TAC ENSURES_N_FRAME_SUBSUMED THEN
    EXISTS_TAC
     `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(z,32)]` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; bignum; ARITH] THEN
      SUBSUMED_MAYCHANGE_TAC;
      MATCH_MP_TAC ENSURES_N_PRECONDITION_THM THEN
      EXISTS_TAC
       `\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
             read PC st = word pc /\ read X0 st = z /\ read X1 st = x /\
             bignum_from_memory (x,4) st = n /\ read X30 st = returnaddress` THEN
      CONJ_TAC THENL
       [GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN MESON_TAC[];
        MATCH_MP_TAC (ASSUME tf_raw_return_goal) THEN
        ASM_REWRITE_TAC[ARITH_RULE `32 = 8 * 4`]]]]);;

let tf_abi_goal =
 `!z x n pc returnaddress.
    nonoverlapping (word pc,4616) (z,8 * 4)
    ==> ensures arm
     (\st. aligned_bytes_loaded st (word pc) turn_fold_mc /\
           read PC st = word pc /\ read X30 st = returnaddress /\
           C_ARGUMENTS [z;x] st /\ bignum_from_memory (x,4) st = n)
     (\st. read PC st = returnaddress /\
           bignum_from_memory (z,4) st =
             (if p_25519 divides n then 0 else inverse_mod p_25519 n) /\
           bignum_from_memory (z,4) st < p_25519)
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bignum(z,4)])`;;

let TF_FORGET_STEPS = prove
 (mk_imp(tf_abi_n_goal,tf_abi_goal),
  DISCH_TAC THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_N_ENSURES THEN
  EXISTS_TAC `\st:armstate. 7979` THEN
  MATCH_MP_TAC (ASSUME tf_abi_n_goal) THEN
  ASM_REWRITE_TAC[]);;

(* The following implications retain tf_register_goal as an antecedent. *)
let TF_CORE_IF_REGISTERS =
  IMP_TRANS (IMP_TRANS TF_MERGE_IF_REGISTERS TF_LIFT_STORES) TF_LIFT_BOUND;;
let TF_ABI_N_IF_REGISTERS =
  itlist IMP_TRANS [TF_CORE_IF_REGISTERS; TF_LIFT_LR; TF_LIFT_RET] TF_LIFT_ABI;;
let TF_ABI_IF_REGISTERS =
  IMP_TRANS TF_ABI_N_IF_REGISTERS TF_FORGET_STEPS;;
