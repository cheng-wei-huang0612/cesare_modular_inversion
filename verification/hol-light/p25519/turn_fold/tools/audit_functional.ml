needs "/work/tools/audit.ml";;
needs "/work/tools/audit_loop.ml";;
needs "/work/proof/composition.ml";;
tf_contract "TF_CORE_IF_REGISTERS" TF_CORE_IF_REGISTERS
 (mk_imp(tf_register_goal,tf_core_goal));;
tf_contract "TF_ABI_N_IF_REGISTERS" TF_ABI_N_IF_REGISTERS
 (mk_imp(tf_register_goal,tf_abi_n_goal));;
tf_contract "TF_ABI_IF_REGISTERS" TF_ABI_IF_REGISTERS
 (mk_imp(tf_register_goal,tf_abi_goal));;
needs "/work/proof/final.ml";;
tf_closed "TF_CLOSING_UPDATE_N" TF_CLOSING_UPDATE_N;;
tf_closed "TF_TAIL_N" TF_TAIL_N;;
tf_closed "TF_DOT_N" TF_DOT_N;;
tf_closed "TF_CHUNKS_N" TF_CHUNKS_N;;
tf_closed "TF_PACK_AND_CORRECT_N" TF_PACK_AND_CORRECT_N;;
tf_closed "TF_SIGN_RESULT" TF_SIGN_RESULT;;
tf_closed "TF_FINAL_N" TF_FINAL_N;;
tf_contract "TURN_FOLD_REGISTERS" TURN_FOLD_REGISTERS tf_register_goal;;
tf_contract "TURN_FOLD_N_CORRECT" TURN_FOLD_N_CORRECT tf_core_goal;;
tf_contract "TURN_FOLD_SUBROUTINE_N_CORRECT" TURN_FOLD_SUBROUTINE_N_CORRECT tf_abi_n_goal;;
tf_contract "TURN_FOLD_SUBROUTINE_CORRECT" TURN_FOLD_SUBROUTINE_CORRECT tf_abi_goal;;
