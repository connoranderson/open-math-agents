import OMAStatements.S_mo_173101

namespace OMA.S_mo_173101
noncomputable section

private theorem criterion {k : ℕ} {Y Z : Type*} [Nonempty Y] (X : Set (Space k))
    (R : Space k → Y → Set Z) (hF : fibers X R) :
    common X R = tests X R (k+1) ∧
    (common X R = separate X R ↔ separate X R ⊆ tests X R (k+1)) := by
  have eqn : common X R = tests X R (k+1) := by
    ext z
    constructor
    · rintro ⟨x,hx,hy⟩ J _
      exact ⟨x,hx,fun y _ => hy y⟩
    · intro hz
      let A (y : Y) : Set (Space k) := {x | x ∈ X ∧ z ∈ R x y}
      have hall := Convex.helly_theorem_compact' (𝕜 := ℝ) (F := A)
        (fun y => (hF z y).2) (fun y => (hF z y).1) (fun J hJ => by
          obtain ⟨x,hx,ht⟩ := hz J (by simpa [Space] using hJ)
          exact ⟨x,Set.mem_iInter₂.mpr (fun y hy => ⟨hx,ht y hy⟩)⟩)
      obtain ⟨x,hx⟩ := hall
      have ha := Set.mem_iInter.mp hx
      exact ⟨x,(ha (Classical.arbitrary Y)).1,fun y => (ha y).2⟩
  have always : common X R ⊆ separate X R := by
    rintro z ⟨x,hx,h⟩ y
    exact ⟨x,hx,h y⟩
  exact ⟨eqn,fun h => h ▸ eqn.le,fun h => Set.Subset.antisymm always (eqn ▸ h)⟩

end
end OMA.S_mo_173101

namespace OMA.S_mo_173101
noncomputable section

private theorem cap_cont {k : ℕ} (j : Option (Fin k)) : Continuous (fun x : Space k => cap x j) := by
  cases j <;> unfold cap <;> fun_prop

private theorem cap_aff {k : ℕ} (j : Option (Fin k)) (x w : Space k) (a b : ℝ) (hab : a+b=1) :
    cap (a • x + b • w) j = a * cap x j + b * cap w j := by
  cases j with
  | some i => rfl
  | none =>
    simp only [cap,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    nlinarith [congrArg (fun t : ℝ => t*k) hab]

private theorem cFib (k : ℕ) : fibers (cube k) intervals := by
  intro z j
  by_cases hz : z ∈ Set.Icc (0:ℝ) 1
  · have he : {x | x ∈ cube k ∧ z ∈ intervals x j} = cube k ∩ {x | z ≤ cap x j} := by
      ext x
      simp [intervals,hz.1,hz.2]
    rw [he]
    refine ⟨isCompact_Icc.inter_right (isClosed_le continuous_const (cap_cont _)),
      (convex_Icc _ _).inter ?_⟩
    intro x hx w hw a b ha hb hab
    change z ≤ cap (a • x + b • w) j
    rw [cap_aff _ _ _ _ _ hab]
    change z ≤ cap x j at hx
    change z ≤ cap w j at hw
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hx),mul_nonneg hb (sub_nonneg.mpr hw),
      congrArg (fun t : ℝ => t*z) hab]
  · have he : {x | x ∈ cube k ∧ z ∈ intervals x j} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨_,h₁,h₂⟩
      exact hz ⟨h₁,h₂.trans (min_le_left ..)⟩
    rw [he]
    exact ⟨isCompact_empty,convex_empty⟩

private theorem endpoints {k : ℕ} (x : Space k) (hx : x ∈ cube k) (j : Option (Fin k)) :
    (0:ℝ) ∈ intervals x j ∧ intervals x j ⊆ Set.Icc 0 1 := by
  have hn : 0 ≤ cap x j := by
    cases j with
    | some i => exact hx.1 i
    | none =>
      change 0 ≤ (k:ℝ)-∑ i, x i
      have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx.2 i)
      simpa using sub_nonneg.mpr h
  exact ⟨⟨le_rfl,le_min (by norm_num) hn⟩,Set.Icc_subset_Icc_right (min_le_left ..)⟩

private theorem shortTests (k : ℕ) : (1:ℝ) ∈ tests (cube k) intervals k := by
  classical
  intro J hJ
  obtain ⟨j,hj⟩ : ∃ j : Option (Fin k), j ∉ J := by
    by_contra! h
    have he : J = Finset.univ := Finset.eq_univ_of_forall h
    simp [he] at hJ
  cases j with
  | none =>
    refine ⟨fun _ => 1,⟨fun _ => zero_le_one,fun _ => le_rfl⟩,?_⟩
    rintro (_ | i) hi
    · exact (hj hi).elim
    · norm_num [intervals,cap]
  | some s =>
    let x : Space k := fun i => if i=s then 0 else 1
    have hx : x ∈ cube k := ⟨fun i => by by_cases h : i=s <;> simp [x,h],
      fun i => by by_cases h : i=s <;> simp [x,h]⟩
    refine ⟨x,hx,?_⟩
    rintro (_ | i) hi
    · have he : ∑ i, x i + (1:ℝ) = k := by
        calc
          _ = ∑ i : Fin k, (x i + if i=s then 1 else 0) := by simp [Finset.sum_add_distrib]
          _ = ∑ _ : Fin k, (1:ℝ) := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases h : i=s <;> simp [x,h]
          _ = _ := by simp
      simp [intervals,cap,show (1:ℝ) ≤ k - ∑ i, x i by linarith]
    · have h : i ≠ s := by rintro rfl; exact hj hi
      simp [intervals,cap,x,h]

private theorem noCommon (k : ℕ) : (1:ℝ) ∉ common (cube k) intervals := by
  rintro ⟨x,hx,h⟩
  have hi (i : Fin k) : 1 ≤ x i := ((h (some i)).2).trans (min_le_right ..)
  have hs : (k:ℝ) ≤ ∑ i, x i := by simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  have hn : 1 ≤ (k:ℝ) - ∑ i, x i := (h none).2.trans (min_le_right ..)
  linarith

end
end OMA.S_mo_173101

open OMA.S_mo_173101 in
theorem OMA.solution : type_of% @OMA.S_mo_173101.main := by
  refine ⟨fun _ _ _ _ X R => criterion X R,fun k _ => ?_⟩
  exact ⟨cFib k,fun j => continuous_const.min (cap_cont j),endpoints,shortTests k,noCommon k⟩
