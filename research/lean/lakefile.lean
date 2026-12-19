import Lake
open Lake DSL

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

package «utp-cert»

@[default_target]
lean_lib «UtpCert»

lean_lib «transfer_cert»
lean_lib «transfer_refine_cert»
lean_lib «UtpFarkas»
lean_lib «pgcl_cert»
lean_lib «termination_cert»
lean_lib «csp_r1_r3»
lean_lib «higher_order_cert»
lean_lib «hcsp_cert»
lean_lib «csp_composable_refinement»
lean_lib «refinement_chain_cert»
