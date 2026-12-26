(* Connect the nine column products and the five radix-60 chunks to
   the folded field value used in the last abstract round. *)
needs "/work/arithmetic/chunks.ml";;

let tf_columns = new_definition
 `tf_columns a b l r =
   let c = \i. a * EL i (l:int list) + b * EL i (r:int list) in
   tf_signed_chunks (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8)`;;

let TF_COLUMNS = prove
 (`!a b l r. LENGTH l = 9 /\ LENGTH r = 9 ==>
    tf_columns a b l r = tf_fold (tf_row a b l r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tf_columns; LET_DEF; LET_END_DEF;
                                   TF_FOLDED_COLUMNS; tf_row; tf_h;
              INT_ARITH `a + (b - c):int = (a + b) - c`] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MAP_EVERY (fun l ->
    SUBST1_TAC(MATCH_MP (fst(EQ_IMP_RULE (ISPEC l X24_LENGTH_9)))
      (ASSUME (subst [l,`u:int list`] `LENGTH (u:int list) = 9`))))
    [`l:int list`; `r:int list`] THEN
  REWRITE_TAC[x24_radix30] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  CONV_TAC INT_RING);;
