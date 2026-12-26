(* MOVI #0xff, MSL #16 writes four 24-bit masks into Q28. *)
needs "/work/arithmetic/support.ml";;

let tf_constants = new_definition
 `tf_constants (s:armstate) <=>
    read X7 s = word 16777216 /\
    read Q27 s = word 19807040610119340325750177791 /\
    read Q28 s = word 1329227916866238350086128051511361535 /\
    read Q29 s = word 559674949893861557636250497685637659 /\
    read Q30 s = word 664613998047200441398604861529915392 /\
    read Q31 s = word 1505335088121519558877071278099`;;
