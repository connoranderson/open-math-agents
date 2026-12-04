import OMAStatements.S_mo_365121

/-!
# Counterexample to the odd identity as printed in MathOverflow 365121

At charge one, the sequence beginning 0,1,1,0,1,0,... gives the
monomial q² t⁵. A product selection with energy two cannot have five
single slots. The later paper's corrected weight subtracts one count.
-/

open OMA.S_mo_365121

namespace JacobiCounterexample

noncomputable def delta : ℕ →₀ ℤ := Finsupp.single 0 (-1) + Finsupp.single 1 1

theorem delta_support : delta.support = {0, 1} := by
  ext j
  by_cases h : j = 0 <;> by_cases h' : j = 1 <;>
    simp_all [delta]

theorem seriesWitness : Nonempty (seriesTerms true 0 2 5) := by
  refine ⟨⟨delta, ?_, ?_, ?_⟩⟩
  · constructor
    · intro j
      by_cases h : j = 0
      · subst j
        norm_num [entry, ground, delta, Finsupp.single_apply]
      by_cases h' : j = 1
      · subst j
        norm_num [entry, ground, delta, Finsupp.single_apply]
      by_cases hp : j % 2 = 0 <;> simp [entry, ground, delta, h, h', hp]
    · intro j
      by_cases h : j = 0
      · subst j
        right
        norm_num [entry, ground, delta, Finsupp.single_apply]
      by_cases h' : j = 1
      · subst j
        left
        norm_num [entry, ground, delta, Finsupp.single_apply]
      simp [entry, ground, delta, h, h']
      omega
  · simp only [energy, Finsupp.sum, delta_support]
    norm_num [delta, Finsupp.single_apply]
  · simp only [marks, delta_support]
    rw [Finset.sum_insert (by decide : 0 ∉ ({1} : Finset ℕ)), Finset.sum_singleton]
    norm_num [entry, ground, delta, Finsupp.single_apply]

theorem noProduct (x : productTerms true 0 2 5) : False := by
  rcases x with ⟨⟨a,b⟩, he, _, hk⟩
  simp [Fin.sum_univ_three] at he hk
  split_ifs at hk <;> omega

end JacobiCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365121.main) := by
  intro h
  obtain ⟨x⟩ := JacobiCounterexample.seriesWitness
  obtain ⟨e⟩ := h true 0 2 5
  exact JacobiCounterexample.noProduct (e x)
