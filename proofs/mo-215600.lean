import OMAStatements.S_mo_215600

/-!
Take the crown graph obtained from the complete bipartite graph on six vertices
in each part by deleting its perfect matching. Every closed neighborhood has
six vertices. With all vertex weights 1/6, the total weight is 2. Put a=1
on the first part and a=0 on the other. For λ=log 3 the first part alone
contributes 3 exp(-1/3)>2, by the strict exponential tangent inequality.
-/

namespace OMA.S_mo_215600
private abbrev Vert := Bool × Fin 6

private def crown : SimpleGraph Vert where
  Adj v w := v.1 ≠ w.1 ∧ v.2 ≠ w.2
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel crown.Adj := fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ _ ≠ _))

private lemma neighbor_count : ∀ v : Vert, (Finset.univ.filter (crown.Adj v)).card=5 := by decide

private noncomputable def γ (_ : Vert) : ℝ := 1/6
private def a (v : Vert) : ℝ := if v.1 then 1 else 0

private lemma closed_weight (v : Vert) : closedSum crown γ v = 1 := by
  simp only [closedSum,γ,Finset.sum_const,neighbor_count,nsmul_eq_mul];norm_num

private lemma closed_selected (v : Vert) :
    closedSum crown (fun u => a u*γ u) v = if v.1 then (1/6:ℝ) else 5/6 := by
  have weight (u : Vert) (h : u ∈ Finset.univ.filter (crown.Adj v)) :
      a u * γ u = (if v.1 then 0 else (1/6:ℝ)) := by
    have hs : v.1 ≠ u.1 := (Finset.mem_filter.mp h).2.1
    cases hv : v.1 <;> cases hu : u.1 <;> simp_all [a,γ]
  rw [closedSum,Finset.sum_congr rfl weight,Finset.sum_const,neighbor_count,nsmul_eq_mul]
  cases hv : v.1 <;> norm_num [a,γ,hv]

private lemma weighted_term (v : Vert) :
    γ v*Real.exp (-(Real.exp (Real.log 3)-1)*closedSum crown (fun u => a u*γ u) v+Real.log 3*a v) =
      if v.1 then (1/6:ℝ)*Real.exp (-1/3)*3 else (1/6:ℝ)*Real.exp (-5/3) := by
  rw [closed_selected,Real.exp_log (by norm_num : (0:ℝ)<3)]
  cases hv : v.1
  · norm_num [γ,a,hv]
  · norm_num [γ,a,hv,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<3)]
    ring

end OMA.S_mo_215600
open OMA.S_mo_215600

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215600.main) := by
  intro h
  have H := h Vert crown γ a 2 (by decide) (fun _ => by norm_num [γ])
    (fun v => by cases hv : v.1 <;> norm_num [a,hv]) closed_weight (by norm_num [γ])
    (Real.log 3) (Real.log_pos (by norm_num))
  simp_rw [weighted_term] at H
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at H
  have h₁ := Real.add_one_lt_exp (by norm_num : (-1/3:ℝ)≠0)
  have h₂ := Real.exp_pos (-5/3)
  linarith

