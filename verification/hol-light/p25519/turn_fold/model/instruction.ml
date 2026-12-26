(* ========================================================================= *)
(* Local instruction semantics needed by turn_fold. *)
(*                                                                           *)
(* This file is loaded after the upstream instruction.ml and before arm.ml.  *)
(* ========================================================================= *)

(* XTN2 Vd.4S,Vn.2D narrows the two 64-bit source lanes into the upper half
   of Vd while preserving the lower half of Vd. *)

let x24_arm_XTN2_4S = define
 `x24_arm_XTN2_4S Rd Rn =
    \s. let d:(128)word = read Rd (s:armstate) in
        let n:(128)word = read Rn s in
        let narrowed:(64)word =
          usimd2 (\x. word_subword x (0,32):(32)word) n in
        let oldlow:(64)word = word_subword d (0,64) in
        (Rd := (word_join narrowed oldlow:(128)word)) s`;;

let x24_arm_XTN2_4S_ALT = EXPAND_SIMD_RULE x24_arm_XTN2_4S;;

(* Signed widening multiply-add. SMULL is the XZR accumulator alias. *)
let tf_SMADDL = define
 `tf_SMADDL Rd Rn Rm Ra =
    \s. let n:int32 = read Rn (s:armstate)
         and m:int32 = read Rm s
         and a:int64 = read Ra s in
        (Rd := word_add (word_mul (word_sx n) (word_sx m):int64) a) s`;;

(* SSHLL2 #0, also called SXTL2. *)
let tf_SXTL2 = define
 `tf_SXTL2 Rd Rn =
    \s. let n:int128 = read Rn (s:armstate) in
        let h:int64 = word_subword n (64,64) in
        (Rd := (usimd2 (word_sx:int32->int64) h:int128)) s`;;

let tf_SXTL2_ALT = EXPAND_SIMD_RULE tf_SXTL2;;

let ARM_OPERATION_CLAUSES =
  map (fun th -> CONV_RULE (TOP_DEPTH_CONV let_CONV) (SPEC_ALL th))
   [tf_SXTL2_ALT; tf_SMADDL; x24_arm_XTN2_4S_ALT] @ ARM_OPERATION_CLAUSES;;
