needs "/work/tools/audit.ml";;
tf_contract "extension" X24_DECODE_EXTENDS_UPSTREAM
 `!w inst. decode w = SOME inst ==> x24_decode w = SOME inst`;;
tf_closed "fixed bytes" turn_fold_mc;;
let _ =
 let len,tab = TURN_FOLD_EXEC in
 tf_contract "length" len `LENGTH turn_fold_mc = 4616`;
 Array.iteri (fun i entry ->
   match entry with
   | Some th when i mod 4 = 0 && hyp th = [] -> ()
   | None when i mod 4 <> 0 -> ()
   | _ -> failwith "decode table shape or hypotheses") tab;;

(* One-based positions cross-checked with LLVM 18 disassembly. The scalar
   SMULL at 1077 has the zero register as its accumulator. *)
let tf_fallback_map =
  [
    ("x24_arm_XTN2_4S", [92;93;97;103;121;480;805]);
    ("arm_SUB_VEC", [184;489;814]);
    ("tf_SXTL2", [203]);
    ("arm_SMULL_VEC", [204;498;500;822;824;1079;1090;1094;1096]);
    ("arm_SMLAL2_VEC", [205;210;236;261;290;314;343;365;370;499;501;506;544;551;
                        552;593;595;600;633;640;643;676;685;687;724;729;763;823;
                        825;830;836;893;900;904;961;967;971;975;1032;1088;1093;1095;
                        1100]);
    ("arm_SMLAL_VEC", [209;235;260;289;313;342;345;369;394;504;543;549;550;591;
                        594;599;632;639;641;644;682;684;723;728;762;764;829;835;
                        892;899;903;960;964;970;974;1031;1033]);
    ("arm_SMLSL_VEC", [237;545;837]);
    ("tf_SMADDL", [1077;1083])
  ];;

let tf_audit_fallbacks () =
  let expected = flat (map (fun (name,ix) -> map (fun i -> (i,name)) ix)
                         tf_fallback_map) in
  if length expected <> tf_extensions then failwith "fallback count";
  List.iteri (fun j (up,_) ->
    let i = j+1 in
    if up then
      (if List.mem_assoc i expected then failwith "unexpected upstream decode")
    else
      let w = mk_comb(`word:num->int32`,mk_small_numeral (List.nth turn_fold_ops j)) in
      let inst = rand(rhs(concl(X24_DECODE_CONV (mk_comb(`x24_decode`,w))))) in
      if name_of(fst(strip_comb inst)) <> List.assoc i expected then
        failwith ("fallback mismatch at instruction " ^ string_of_int i))
    tf_coverage;
  print_endline "TF_FALLBACK_PASS sites=105";;

tf_audit_fallbacks ();;
