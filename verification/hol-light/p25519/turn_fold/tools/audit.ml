let tf_closed name th =
 if hyp th <> [] || frees(concl th) <> [] then failwith ("open theorem " ^ name)
 else Printf.printf "TF_CLOSED %s\n%!" name;;

let tf_contract name th tm =
 if not(aconv (concl th) tm) then
   (print_thm th; failwith ("wrong contract " ^ name))
 else tf_closed name th;;
