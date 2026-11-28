import OMAStatements.S_mo_217457

/-!
# A nondegenerate common-claim counterexample

Source: Fancier of Mathematica, https://mathoverflow.net/questions/217457 (CC BY-SA 4.0).
Credit: @connoranderson.

Let all three claims equal the same Bernoulli variable, zero with
probability one quarter and one with probability three quarters.
Direct evaluation gives D₁=16, D₂=10, E₀=−7 and E₁=−1.
Thus both proposed directions reverse strictly.
-/

namespace OMA.S_mo_217457

private def outcome (i : Fin 4) : Claims := if i=0 then (0,0,0) else (1,1,1)

private noncomputable def law : PMF Claims := (PMF.uniformOfFintype (Fin 4)).map outcome

private lemma law_mass (f : Claims → ℕ) (k : ℕ) :
    mass law f k = (if k=f (0,0,0) then (1/4 : ℝ) else 0) +
      (if k=f (1,1,1) then (3/4 : ℝ) else 0) := by
  classical
  unfold mass law
  rw [PMF.map_comp,PMF.map_apply,tsum_fintype,Fin.sum_univ_four]
  have e₀ : outcome 0 = (0,0,0) := rfl
  have e₁ : outcome 1 = (1,1,1) := rfl
  have e₂ : outcome 2 = (1,1,1) := rfl
  have e₃ : outcome 3 = (1,1,1) := rfl
  simp only [Function.comp_apply,e₀,e₁,e₂,e₃,PMF.uniformOfFintype_apply,Fintype.card_fin]
  split_ifs <;> norm_num [ENNReal.toReal_add]

private lemma values : detAt law 1 1 = 16 ∧ detAt law 1 2 = 10 ∧
    detAt law 2 0 = -7 ∧ detAt law 2 1 = -1 := by
  norm_num [detAt,alpha,beta,seq,Fin.sum_univ_succ,Finset.sum_range_succ,law_mass,total]

end OMA.S_mo_217457

open OMA.S_mo_217457 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217457.main) := by
    intro h
    have hs : mass law total 0 = 1/4 := by norm_num [law_mass,total]
    have bad := ((h law (by rw [hs]; norm_num) (by rw [hs]; norm_num) 1).1).2
    norm_num [values.1,values.2.1] at bad
