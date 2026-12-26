(* Regroup the signed dot products after exact low cancellation. *)
needs "/work/arithmetic/fold.ml";;

let tf_chunk = new_definition
 `tf_chunk (x:int) y z =
    x div &2 pow 24 + &2 pow 6 * y + &2 pow 36 * (z rem &2 pow 24)`;;

let tf_radix60 = new_definition
 `tf_radix60 (a:int) b c d e =
    a + &2 pow 60 * (b + &2 pow 60 * (c + &2 pow 60 * (d + &2 pow 60 * e)))`;;

let TF_CHUNKS_EXACT = prove
 (`!a b c d e f g h i:int. a rem &2 pow 24 = &0 ==>
    &2 pow 24 * tf_radix60 (tf_chunk a b c) (tf_chunk c d e)
                           (tf_chunk e f g) (tf_chunk g h i) (i div &2 pow 24)
    = x24_radix30 [a;b;c;d;e;f;g;h;i]`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [t;`(&2:int) pow 24`] INT_DIVISION_SIMP))
    [`a:int`; `c:int`; `e:int`; `g:int`; `i:int`] THEN
  REWRITE_TAC[tf_chunk; tf_radix60; x24_radix30] THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let TF_CARRY60 = prove
 (`!a b c d e:int.
     let b' = b + a div &2 pow 60 in
     let c' = c + b' div &2 pow 60 in
     let d' = d + c' div &2 pow 60 in
     let e' = e + d' div &2 pow 60 in
     tf_radix60 (a rem &2 pow 60) (b' rem &2 pow 60)
                (c' rem &2 pow 60) (d' rem &2 pow 60) e' =
     tf_radix60 a b c d e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; tf_radix60] THEN
  REWRITE_TAC[INT_REM_DIV] THEN CONV_TAC INT_RING);;

let TF_CHUNK_BOUNDS = prove
 (`!x y z:int.
      abs x < &2 pow 56 /\ abs y < &2 pow 54
      ==> abs(tf_chunk x y z) < &2 pow 62`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tf_chunk] THEN
  MP_TAC(SPECL [`x:int`;`(&2:int) pow 24`] INT_DIVISION) THEN
  MP_TAC(SPECL [`z:int`;`(&2:int) pow 24`] INT_DIVISION) THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let tf_signed_chunks = new_definition
 `tf_signed_chunks (a:int) b c d e f g h i =
    let hi = i div &2 pow 15 in
    let m = tf_center (a * &7064091 + hi) in
    let a' = (a + &19 * hi) - &19 * m in
    let i' = i rem &2 pow 15 + &2 pow 15 * m in
    tf_radix60 (tf_chunk a' b c) (tf_chunk c d e)
               (tf_chunk e f g) (tf_chunk g h i') (i' div &2 pow 24)`;;

let TF_FOLDED_COLUMNS = prove
 (`!a b c d e f g h i:int.
     tf_signed_chunks a b c d e f g h i =
     tf_fold (x24_radix30 [a;b;c;d;e;f;g;h;i] - (i div &2 pow 15) * &p_25519)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `hi = i div (&2:int) pow 15` THEN
  ABBREV_TAC `x = x24_radix30 [a;b;c;d;e;f;g;h;i] - hi * &p_25519` THEN
  SUBGOAL_THEN `(x:int == a + &19 * hi) (mod (&2 pow 24))` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN
    REWRITE_TAC[x24_radix30; p_25519] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[int_congruent] THEN
    EXISTS_TAC `&64 * x24_radix30 [b;c;d;e;f;g;h;i] - &2 pow 231 * hi` THEN
    REWRITE_TAC[x24_radix30] THEN CONV_TAC INT_RING; ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`;`hi:int`;`x:int`] TF_CENTER_LOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `m = tf_center (a * &7064091 + hi)` THEN
  SUBGOAL_THEN `((a + &19*hi) - &19*m) rem &2 pow 24 = &0` ASSUME_TAC THENL
   [MP_TAC(SPEC `x:int` TF_FOLD_CANCEL) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC (TAUT `(p <=> q) ==> p ==> q`) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[INT_REM_EQ] THEN
    MATCH_MP_TAC INT_CONG_SUB THEN ASM_REWRITE_TAC[INT_CONG_REFL]; ALL_TAC] THEN
  REWRITE_TAC[tf_signed_chunks; LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `i div &2 pow 15 = hi` SUBST1_TAC THENL
   [EXPAND_TAC "hi" THEN REFL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `tf_center (a * &7064091 + hi) = m` SUBST1_TAC THENL
   [EXPAND_TAC "m" THEN REFL_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(INT_ARITH
    `(&2:int) pow 24 * a = &2 pow 24 * b ==> a = b`) THEN
  ASM_SIMP_TAC[TF_CHUNKS_EXACT; TF_FOLD_EXACT] THEN
  EXPAND_TAC "x" THEN EXPAND_TAC "hi" THEN
  REWRITE_TAC[INT_REM_DIV; x24_radix30; p_25519] THEN CONV_TAC INT_RING);;
