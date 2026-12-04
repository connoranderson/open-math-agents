import VegaExclusion
import VegaClassification
import ChromaticReduction
import OMAReductions.R_Erdos128_erdos_128_R3_H2_R1
import OMAReductions.R_Erdos128_erdos_128_R2_H2_R3

/-!
# The upper minimum-degree R3 leaf from the accepted Vega results

The two premises are the exact statements proved in PRs 10307 and 10325
by @iskamag. The proof transports the counterexample assumptions to a
maximal triangle-free supergraph as in merged R2.H2.R3.
-/
namespace Erdos128Chromatic

theorem high_of_vega
    (exclude : OMA.R_Erdos128_erdos_128_R2_H2_R3.H1)
    (classify : OMA.R_Erdos128_erdos_128_R2_H2_R3.H2) :
    OMA.R_Erdos128_erdos_128_R3_H2_R1.H1 := by
  classical
  intro V _ G hTF _ hNot3 hδ hlow _ _ _ _
  by_contra! h50
  obtain ⟨v, _⟩ := hlow
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hα := OMA.R_Erdos128_erdos_128_R2.five_mul_indep_lt_two_mul_card G hTF h50
  obtain ⟨M, hGM, hMTF, hMmax⟩ := OMA.R_Erdos128_erdos_128_R2.exists_maximal_triangleFree G hTF
  have hMα : ∀ I : Set V, M.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V :=
    fun I hI => hα I (fun u hu v hv huv hadj => hI hu hv huv (hGM hadj))
  have hMNot3 : ¬ M.Colorable 3 := by
    rintro ⟨c⟩
    exact hNot3 ⟨SimpleGraph.Coloring.mk c (fun {u v} hadj => c.valid (hGM hadj))⟩
  have hMδ : ∀ v : V, Fintype.card V < 3 * (M.neighborSet v).ncard := by
    intro v
    have hsub : G.neighborSet v ⊆ M.neighborSet v := fun w hw => hGM hw
    have hle : (G.neighborSet v).ncard ≤ (M.neighborSet v).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have hv := hδ v
    omega
  have hM50 : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (M.induce V').edgeSet.ncard > Fintype.card V ^ 2 := by
    intro V' hV'
    have hsub : (G.induce V').edgeSet ⊆ (M.induce V').edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ u v => exact hGM he
    have hle : (G.induce V').edgeSet.ncard ≤ (M.induce V').edgeSet.ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have hG50 := h50 V' hV'
    omega
  exact exclude V M hpos hMTF hMα hMδ hM50 (classify V M hMTF hMmax hMδ hMNot3)


theorem high_degree_leaf : OMA.R_Erdos128_erdos_128_R3_H2_R1.H1 :=
  high_of_vega AcceptedVegaExclusion.OMA.solution AcceptedVegaClassification.OMA.solution

theorem low_degree_leaf_iff_erdos128 :
    OMA.R_Erdos128_erdos_128_R3_H2_R1.H2 ↔ type_of% @Erdos128.erdos_128 := by
  constructor
  · intro low
    exact higher_iff_erdos128.mp (OMA.R_Erdos128_erdos_128_R3_H2_R1.main high_degree_leaf low)
  · intro h V _ G htf _ _ _ _ _ _ _
    by_contra! bad
    exact h V G bad htf

end Erdos128Chromatic

#print axioms Erdos128Chromatic.high_degree_leaf
#print axioms Erdos128Chromatic.low_degree_leaf_iff_erdos128
