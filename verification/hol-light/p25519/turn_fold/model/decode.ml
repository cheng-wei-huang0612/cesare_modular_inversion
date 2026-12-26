(* ========================================================================= *)
(* Local decoder extensions needed by turn_fold.    *)
(*                                                                           *)
(* The upstream decoder remains authoritative.  These cases are considered  *)
(* only when the upstream decoder returns NONE.                              *)
(* ========================================================================= *)

let x24_upstream_decode_term = `decode`;;

(* Keep the original converter available for coverage tests. *)

let x24_upstream_DECODE_CONV = DECODE_CONV;;

let x24_decode_missing = new_definition
 `x24_decode_missing (w:int32) =
    bitmatch w with
    // XTN2 Vd.4S,Vn.2D
    | [0:1; 1:1; 0b001110:6; 0b10:2; 0b100001001010:12;
       Rn:5; Rd:5] ->
        SOME (x24_arm_XTN2_4S (QREG' Rd) (QREG' Rn))

    // NEG Vd.4S,Vn.4S, represented as a vector subtraction from zero.
    | [0:1; 1:1; 0b101110:6; 0b10:2; 0b100000101110:12;
       Rn:5; Rd:5] ->
        SOME (arm_SUB_VEC (QREG' Rd)
          (rvalue (word 0:(128)word)) (QREG' Rn) 32 128)

    // DUP Vd.4S,Vn.S[ix].  For this arrangement imm5 = ix:2 ^ 100.
    | [0:1; 1:1; 0b001110000:9; ix:2; 1:1; 0:2;
       0b000001:6; Rn:5; Rd:5] ->
        SOME (arm_ORR_VEC (QREG' Rd)
          (QLANE Rn 32 (val ix)) (QLANE Rn 32 (val ix)) 128)

    // SMULL Vd.2D,Vn.2S,Vm.S[ix].
    | [0:1; 0:1; 0b001111:6; 0b10:2; L:1; Rm:5;
       0b1010:4; H:1; 0:1; Rn:5; Rd:5] ->
        SOME (arm_SMULL_VEC (QREG' Rd) (QREG' Rn)
          (QLANE Rm 32 (val (word_join H L:(2)word))) 32)

    // SMLAL Vd.2D,Vn.2S,Vm.S[ix].
    | [0:1; 0:1; 0b001111:6; 0b10:2; L:1; Rm:5;
       0b0010:4; H:1; 0:1; Rn:5; Rd:5] ->
        SOME (arm_SMLAL_VEC (QREG' Rd) (QREG' Rn)
          (QLANE Rm 32 (val (word_join H L:(2)word))) 32)

    // SMLAL2 Vd.2D,Vn.4S,Vm.S[ix].
    | [0:1; 1:1; 0b001111:6; 0b10:2; L:1; Rm:5;
       0b0010:4; H:1; 0:1; Rn:5; Rd:5] ->
        SOME (arm_SMLAL2_VEC (QREG' Rd) (QREG' Rn)
          (QLANE Rm 32 (val (word_join H L:(2)word))) 32)

    // SMLSL Vd.2D,Vn.2S,Vm.S[ix].
    | [0:1; 0:1; 0b001111:6; 0b10:2; L:1; Rm:5;
       0b0110:4; H:1; 0:1; Rn:5; Rd:5] ->
        SOME (arm_SMLSL_VEC (QREG' Rd) (QREG' Rn)
          (QLANE Rm 32 (val (word_join H L:(2)word))) 32)

    // SMADDL and SMULL, scalar signed long multiply-add
    | [0b10011011001:11; Rm:5; 0:1; Ra:5; Rn:5; Rd:5] ->
        SOME (tf_SMADDL (XREG' Rd) (WREG' Rn) (WREG' Rm) (XREG' Ra))
    // SXTL2 Vd.2D,Vn.4S
    | [0b0100111100100000101001:22; Rn:5; Rd:5] ->
        SOME (tf_SXTL2 (QREG' Rd) (QREG' Rn))
    | _ -> NONE`;;

let x24_decode = new_definition
 `x24_decode (w:int32) =
    match decode w with
    | SOME inst -> SOME inst
    | NONE -> x24_decode_missing w`;;

(* Construct the discrimination tree once. The fallback below still needs
   a proof of decode w = NONE for this particular word. *)
let tf_upstream_case =
  match conceal_bitmatch (concl decode) with
  | Some (th,_,_,_,reduce) ->
      let def = GEN_REWRITE_RULE I [th] decode in
      (GEN_REWRITE_CONV I [def] THENC reduce) ORELSEC
      (GEN_REWRITE_CONV I [decode] THENC BITMATCH_SEQ_CONV)
  | None -> GEN_REWRITE_CONV I [decode] THENC BITMATCH_SEQ_CONV;;

let tf_decode_uncached =
  let upstream_decode_conv = x24_upstream_DECODE_CONV
  and dec_tm = x24_upstream_decode_term in
  fun tm ->
    let arg = rand tm in
    let upstream_tm = mk_comb(dec_tm,arg) in
    try
      let dth = upstream_decode_conv upstream_tm in
      REWRITE_CONV[x24_decode;dth] tm
    with Failure _ ->
      let nth = tf_upstream_case upstream_tm in
      let th0 = REWRITE_CONV[x24_decode;nth] tm in
      let th1 =
        (GEN_REWRITE_CONV I [x24_decode_missing] THENC BITMATCH_SEQ_CONV)
        (rhs(concl th0)) in
      let th = TRANS th0 th1 in
      let op,_ = dest_comb(rhs(concl th)) in
      if not(is_const op && name_of op = "SOME") then
        failwith ("X24_DECODE_CONV: " ^ string_of_term tm)
      else
        CONV_RULE
          (RAND_CONV
            (RAND_CONV
              (TOP_DEPTH_CONV QLANE_CONV THENC
               TOP_DEPTH_CONV REG_CONV))) th;;

(* Reuse the very same kernel theorem for any repeated concrete opcode,
   including the independent walk performed by ARM_MK_EXEC_RULE. *)
let X24_DECODE_CONV =
  let cache = Hashtbl.create 1024 in
  fun tm ->
    try Hashtbl.find cache tm with Not_found ->
      let th = tf_decode_uncached tm in
      Hashtbl.add cache tm th; th;;

(* Preserve the standard decoder for all instructions it already accepts. *)

let X24_DECODE_EXTENDS_UPSTREAM = prove
 (`!w inst. decode w = SOME inst ==> x24_decode w = SOME inst`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[x24_decode]);;

(* arm.ml is parsed after this point, so its surface name "decode" denotes
   x24_decode.  my_base.ml restores the original parser interface afterwards. *)

override_interface("decode",`x24_decode`);;

let DECODE_CONV = X24_DECODE_CONV;;
