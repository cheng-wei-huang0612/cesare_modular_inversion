(* ========================================================================= *)
(* Local ARM base for the turn_fold proof.                              *)
(*                                                                           *)
(* The upstream ARM model is left untouched.  The two local extension files  *)
(* are inserted between instruction.ml, decode.ml and arm.ml.                *)
(* ========================================================================= *)

load_path := "/opt/s2n-bignum" :: !load_path;;

if can get_const_type "arm" then
  failwith "my_base.ml must be loaded before the upstream ARM model"
else ();;

loads "update_database.ml";;
prioritize_num();;

needs "Library/iter.ml";;
needs "Library/rstc.ml";;
needs "Library/bitsize.ml";;
needs "Library/pocklington.ml";;
needs "Library/integer.ml";;
needs "Library/words.ml";;
needs "Library/bitmatch.ml";;

loadt "common/overlap.ml";;
loadt "common/for_hollight.ml";;
loadt "common/words2.ml";;
loadt "common/misc.ml";;
loadt "common/components.ml";;
loadt "common/alignment.ml";;
loadt "common/records.ml";;
loadt "common/relational.ml";;
loadt "common/interval.ml";;
loadt "common/elf.ml";;
loadt "common/safety.ml";;

loadt "arm/proofs/sha256.ml";;
loadt "arm/proofs/sha512.ml";;

extra_word_CONV :=
  [SHA256H_REDUCE_CONV; SHA256H2_REDUCE_CONV;
   SHA256SU0_REDUCE_CONV; SHA256SU1_REDUCE_CONV;
   SHA512H_REDUCE_CONV; SHA512H2_REDUCE_CONV;
   SHA512SU0_REDUCE_CONV; SHA512SU1_REDUCE_CONV] @
  (!extra_word_CONV);;

loadt "arm/proofs/aes.ml";;

extra_word_CONV :=
  [AESE_REDUCE_CONV; AESMC_REDUCE_CONV;
   AESD_REDUCE_CONV; AESIMC_REDUCE_CONV] @
  (!extra_word_CONV);;

loadt "arm/proofs/instruction.ml";;
loadt "/work/model/instruction.ml";;
loadt "arm/proofs/decode.ml";;
loadt "/work/model/decode.ml";;
loadt "arm/proofs/arm.ml";;

(* Keep later quotations honest: only arm.ml is intentionally parsed with the
   extended decode interface.  Its closures retain X24_DECODE_CONV. *)

override_interface("decode",x24_upstream_decode_term);;

prioritize_int();;
prioritize_real();;
prioritize_num();;

loadt "common/bignum.ml";;
