import KernelReplay
open Erdos142Upper Erdos142Upper.KernelReplay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem three_at_eight : Set.IsAPOfLengthFree.maxCard 3 8 ≤ 4 := by
  apply maxCard_of_unsat (by decide)
  apply transport (derive_by_steps (include_str "typed-3-8-5.cnf") (include_str "typed-3-8-5.lrat"))
  decide +kernel

#print axioms three_at_eight
