needs "/work/arithmetic/support.ml";;

(* Source: x24_invert25519.ml:8374-8425; termination_and_prime. *)
needs "Divstep/divstep_bounds.ml";;

(* ========================================================================= *)
(* End-to-end Bernstein--Yang termination fact for 588 divsteps.             *)
(* ========================================================================= *)


let X24_DIVSTEPS_588_END = prove
 (`!n. n < 2 EXP 256
       ==> divstep_g 588 (&1,&p_25519,&(n MOD p_25519)) = &0 /\
           abs(divstep_f 588 (&1,&p_25519,&(n MOD p_25519))) =
           gcd(&p_25519,&(n MOD p_25519))`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC
   (SPECL [`&p_25519:int`; `&(n MOD p_25519):int`; `255`; `588`]
          IDIVSTEP_ENDTOEND_BITS_SIMPLE) THEN
  REWRITE_TAC[p_25519; INT_OF_NUM_LE; INT_OF_NUM_POW; INT_OF_NUM_REM] THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    MP_TAC(SPECL
     [`n:num`;
      `57896044618658097711785492504343953926634992332820282019728792003956564819949`]
     MOD_LT_EQ) THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* Inlined from invert25519_x24/proof/x24_prime.ml. *)
(* ------------------------------------------------------------------------- *)
(* ========================================================================= *)
(* Primality certificate for the final inversion theorem.                    *)
(*                                                                           *)
(* PRIME_RULE is intentionally isolated from x24_math.ml: the certificate is *)
(* expensive in a completely fresh HOL process, while the instruction-level  *)
(* block proofs do not need primality during development.                    *)
(* ========================================================================= *)


let PRIME_P25519 = prove
 (`prime p_25519`,
  REWRITE_TAC[p_25519] THEN (CONV_TAC o PRIME_RULE)
   ["2"; "3"; "5"; "7"; "11"; "13"; "17"; "19"; "23"; "29"; "31";
    "37"; "41"; "43"; "47"; "53"; "59"; "83"; "97"; "103"; "107";
    "127"; "131"; "173"; "223"; "239"; "353"; "419"; "479"; "487";
    "991"; "1723"; "2437"; "3727"; "4153"; "9463"; "32573";
    "37853"; "57467"; "65147"; "75707"; "132049"; "430751";
    "569003"; "1923133"; "8574133"; "2773320623"; "72106336199";
    "1919519569386763"; "31757755568855353";
    "75445702479781427272750846543864801";
    "74058212732561358302231226437062788676166966415465897661863160754340907";
    "57896044618658097711785492504343953926634992332820282019728792003956564819949"]);;

(* Source: x24_invert25519.ml:11348-11536; final_f_arithmetic. *)
let X24_DIVSTEP_F_G_ZERO = prove
 (`!k d f. divstep_f k (d,f,&0) = f`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[DIVSTEP_F];
    REWRITE_TAC[DIVSTEP_F] THEN
    SUBGOAL_THEN `divstep_g k (d,f,&0) = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC DIVSTEP_G_ZERO THEN REFL_TAC;
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV]]);;

let X24_FINAL_F_NONZERO_CASES = prove
 (`!n.
      n < 2 EXP 256 /\ ~(p_25519 divides n)
      ==> divstep_f 588 (&1,&p_25519,&(n MOD p_25519)) = &1 \/
          divstep_f 588 (&1,&p_25519,&(n MOD p_25519)) = --(&1)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(p_25519,n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P25519];
    ALL_TAC] THEN
  SUBGOAL_THEN `gcd(&p_25519,&(n MOD p_25519)) = &1` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_COPRIME_GCD;
                INT_COPRIME_RREM] THEN
    ASM_SIMP_TAC[GSYM num_coprime];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` X24_DIVSTEPS_588_END) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let X24_FINAL_F_DEGENERATE = prove
 (`!n.
      p_25519 divides n
      ==> divstep_f 588 (&1,&p_25519,&(n MOD p_25519)) = &p_25519`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `n MOD p_25519 = 0` SUBST1_TAC THENL
   [FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC[DIVIDES_MOD];
    REWRITE_TAC[INT_OF_NUM_CLAUSES; X24_DIVSTEP_F_G_ZERO]]);;
