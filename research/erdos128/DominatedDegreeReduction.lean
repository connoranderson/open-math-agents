import TightDegreeReduction
import OMAReductions.R_Erdos128_erdos_128_R3_H2_R1_H2_R1

/-!
# Erdős 128 with a unique minimum-degree vertex

The order is divisible by 100. The sharp degree is attained at a vertex
whose open neighborhood is contained
in another vertex's. Quantitative rounding is unconditional, so the second
hypothesis of the reduction alone is equivalent to the full problem.

The imported reduction module is generated from
`reductions/Erdos128.erdos_128.R3.H2.R1.H2.R1.lean` in commit
`3cd8c112ada37ddafe1ac12e9730b6981a4588da` of PR #190101.
-/

namespace Erdos128Chromatic

theorem dominated_minimum_iff_erdos128 :
    OMA.R_Erdos128_erdos_128_R3_H2_R1_H2_R1.H2 ↔ type_of% @Erdos128.erdos_128 := by
  constructor
  · intro h
    apply registered_low_iff_erdos128.mp
    apply OMA.R_Erdos128_erdos_128_R3_H2_R1_H2_R1.main _ h
    intro V _ G m hm T hT
    exact round_blowup G m hm T hT
  · intro h V _ G htf _ _ _ _ _ _ _
    by_contra! bad
    exact h V G bad htf

end Erdos128Chromatic

#print axioms Erdos128Chromatic.dominated_minimum_iff_erdos128
