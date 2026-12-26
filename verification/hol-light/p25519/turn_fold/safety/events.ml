(* s2n-bignum records the most recent event first. *)
needs "/work/model/machine_code.ml";;

let tf_loads = new_definition
 `tf_loads x = [EventLoad (x,16);EventLoad (word_add x (word 16),16)]`;;

let tf_jumps = new_recursive_definition num_RECURSION
 `(tf_jumps pc 0 = []) /\
  (tf_jumps pc (SUC j) =
    CONS (EventJump (word(pc + 3248),word(pc + (if SUC j < 22 then 1952 else 3252))))
         (tf_jumps pc j))`;;

let tf_stores = new_definition
 `tf_stores z = [EventStore (word_add z (word 16),16);EventStore (z,16)]`;;

let tf_body_trace = new_definition
 `tf_body_trace pc x z = APPEND (tf_stores z) (APPEND (tf_jumps pc 22) (tf_loads x))`;;

let tf_trace = new_definition
 `tf_trace pc x z ra = CONS (EventJump (word(pc + 4612),ra)) (tf_body_trace pc x z)`;;

let tf_traced = new_definition
 `tf_traced pc z e j (s:armstate) <=>
   aligned_bytes_loaded s (word pc) turn_fold_mc /\
   read PC s = word(pc + (if j < 22 then 1952 else 3252)) /\
   read X0 s = z /\ read X3 s = word(22 - j) /\
   read events s = APPEND (tf_jumps pc j) e`;;

let TF_KEEP_TRACE =
 [`read events s = e`; `read X0 s = z`; `read X1 s = x`;
  `read X3 s = k`; `(a:num) < b`];;
