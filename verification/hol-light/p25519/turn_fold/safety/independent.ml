(* A two-execution statement. No relation on data words or on the other
   registers is required, and existence of both executions is included. *)
needs "/work/safety/safe.ml";;

let tf_public = new_definition
 `tf_public pc x z ra e (s:armstate) <=>
    aligned_bytes_loaded s (word pc) turn_fold_mc /\
    read PC s = word pc /\ read X0 s = z /\ read X1 s = x /\
    read events s = e /\ read X30 s = ra`;;

let TF_TRACE_EXECUTION = prove
 (`!pc x z ra e s.
    nonoverlapping (word pc,4616) (z,32) /\ tf_public pc x z ra e s
    ==> (?t. steps arm 7979 s t) /\
        (!t. steps arm 7979 s t ==>
             read PC t = ra /\ read events t = APPEND (tf_trace pc x z ra) e)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
   (fun no -> let th = MATCH_MP (SPECL [`pc:num`;`x:int64`;`z:int64`;
                 `e:uarch_event list`;`ra:int64`] TURN_FOLD_SUBROUTINE_TRACE_N) no in
              MP_TAC(SPEC `s:armstate` (REWRITE_RULE[ensures_n] th)))
   (fun pub -> DISCH_THEN(fun th ->
     let ev = MATCH_MP th (REWRITE_RULE[tf_public] pub) in
     CONJ_TAC THENL
      [MATCH_ACCEPT_TAC(MATCH_MP EVENTUALLY_N_STEPS ev);
       GEN_TAC THEN DISCH_TAC THEN
       MATCH_ACCEPT_TAC(CONJUNCT1 (MATCH_MP
          (SPEC `t:armstate` (CONJUNCT1 (REWRITE_RULE[eventually_n] ev)))
          (ASSUME `steps arm 7979 s t`)))]))));;

let tf_independent_goal =
 `!pc x z ra e s1 s2.
    nonoverlapping (word pc,4616) (z,32) /\
    tf_public pc x z ra e s1 /\ tf_public pc x z ra e s2
    ==> (?t1 t2. steps arm 7979 s1 t1 /\ steps arm 7979 s2 t2) /\
        (!t1 t2. steps arm 7979 s1 t1 /\ steps arm 7979 s2 t2 ==>
           read PC t1 = ra /\ read PC t2 = ra /\
           read events t1 = read events t2 /\
           read events t1 = APPEND (tf_trace pc x z ra) e)`;;

let TURN_FOLD_TRACE_INDEPENDENT = prove
 (tf_independent_goal,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`x:int64`;`z:int64`;`ra:int64`;`e:uarch_event list`;
    `s1:armstate`] TF_TRACE_EXECUTION) THEN
  MP_TAC(SPECL [`pc:num`;`x:int64`;`z:int64`;`ra:int64`;`e:uarch_event list`;
    `s2:armstate`] TF_TRACE_EXECUTION) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
