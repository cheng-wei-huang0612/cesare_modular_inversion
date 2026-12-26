needs "/work/model/base.ml";;
needs "/work/model/opcodes.ml";;
let turn_fold_mc = define_assert_from_elf "turn_fold_mc"
  "/work/asm/turn_fold.elf" turn_fold_ops;;
let tf_check_decode op =
  let arg = mk_comb(`word:num->int32`,mk_small_numeral op) in
  let up = try ignore (x24_upstream_DECODE_CONV
                       (mk_comb(x24_upstream_decode_term,arg))); true
           with Failure _ -> false in
  let ok = try
    let th = X24_DECODE_CONV (mk_comb(`x24_decode`,arg)) in
    hyp th = [] && is_comb(rhs(concl th)) &&
      is_const(rator(rhs(concl th))) && name_of(rator(rhs(concl th))) = "SOME"
    with Failure _ -> false in
  if not ok then Printf.printf "TF_UNDECODED %08x\n%!" op;
  (up,ok);;
let tf_coverage = map tf_check_decode turn_fold_ops;;
let tf_extensions = length (filter (fun (up,_) -> not up) tf_coverage);;
let _ = if tf_extensions <> 105 || length tf_coverage <> 1154 || not (forall snd tf_coverage)
        then failwith "decoder coverage";;
let TURN_FOLD_EXEC = ARM_MK_EXEC_RULE turn_fold_mc;;
let _ =
 let exec = snd TURN_FOLD_EXEC in
 if Array.length exec <> 4616 ||
    Array.fold_left (fun n t -> if t = None then n else n+1) 0 exec <> 1154
 then failwith "incomplete execution rule"
 else Printf.printf "TF_MACHINE_PASS instructions=1154 extensions=%d\n%!" tf_extensions;;
