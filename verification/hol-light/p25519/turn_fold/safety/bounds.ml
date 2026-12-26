(* Exactly two 16-byte reads and two 16-byte writes. The ranges are
   interpreted modulo 2^64, including unaligned or overlapping buffers. *)
needs "/work/safety/events.ml";;

let TF_JUMPS_SAFE = prove
 (`!pc j rr wr. memaccess_inbounds (tf_jumps pc j) rr wr`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[tf_jumps;memaccess_inbounds;ALL] THEN
  ASM_REWRITE_TAC[GSYM memaccess_inbounds]);;

let TF_BODY_INBOUNDS = prove
 (`!pc x z. memaccess_inbounds (tf_body_trace pc x z) [(x,32)] [(z,32)]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tf_body_trace;MEMACCESS_INBOUNDS_APPEND;TF_JUMPS_SAFE;
              tf_stores;tf_loads] THEN
  REWRITE_TAC[memaccess_inbounds;ALL;EX] THEN
  REPEAT CONJ_TAC THEN CONTAINED_TAC);;

let TF_INBOUNDS = prove
 (`!pc x z ra. memaccess_inbounds (tf_trace pc x z ra) [(x,32)] [(z,32)]`,
  REWRITE_TAC[tf_trace;memaccess_inbounds;ALL] THEN
  REWRITE_TAC[GSYM memaccess_inbounds;TF_BODY_INBOUNDS]);;

let TF_JUMPS_LENGTH = prove
 (`!pc j. LENGTH(tf_jumps pc j) = j`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[tf_jumps;LENGTH]);;

let TF_TRACE_LENGTH = prove
 (`!pc x z ra. LENGTH(tf_trace pc x z ra) = 27`,
  REWRITE_TAC[tf_trace;tf_body_trace;tf_loads;tf_stores;LENGTH_APPEND;
              TF_JUMPS_LENGTH;LENGTH;ARITH]);;
