import OMAStatements.S_mo_104224

/-! Answer to Brian Lins’s MathOverflow question 104224 via the circle double cover.
Credit: @connoranderson. -/

namespace OMA.S_mo_104224
open Set

private lemma description (x : Circle) : ∃ u : Circle, roots x={u,-u} ∧ u ≠ -u := by
  obtain ⟨u,hu⟩ := (Circle.isQuotientCoveringMap_npow 2).surjective x
  change u^2=x at hu
  refine ⟨u,?_,(Circle.neg_ne_self u).symm⟩
  ext z
  change z^2=x ↔ z=u ∨ z=(-u)
  rw [←hu,←Circle.coe_inj (x:=z^2) (y:=u^2)]
  change (z:ℂ)^2=(u:ℂ)^2 ↔ z=u ∨ z=(-u)
  rw [sq_eq_sq_iff_eq_or_eq_neg]
  simp only [← Circle.coe_neg,Circle.coe_inj]

private lemma upper : UpperHemicontinuous roots :=
  isClosedMap_iff_upperHemicontinuous.mp
    ((continuous_id.pow 2 : Continuous (fun z : Circle => z^2)).isClosedMap)

private lemma lower : LowerHemicontinuous roots :=
  isOpenMap_iff_lowerHemicontinuous.mp (Circle.isQuotientCoveringMap_npow 2).isCoveringMap.isOpenMap

private lemma nearby (x y u : Circle) (hu : u ∈ roots x) :
    ∃ v ∈ roots y, dist u v ≤ dist x y / Real.sqrt 2 := by
  obtain ⟨w,hw⟩ := (Circle.isQuotientCoveringMap_npow 2).surjective y
  change w^2=y at hw
  change u^2=x at hu
  let a : ℝ := ‖(u:ℂ) - (w:ℂ)‖
  let b : ℝ := ‖(u:ℂ) + (w:ℂ)‖
  have hp : a*b=dist x y := by
    change ‖(u:ℂ)-(w:ℂ)‖*‖(u:ℂ)+(w:ℂ)‖=dist (x:ℂ) (y:ℂ)
    rw [←norm_mul,mul_comm,←sq_sub_sq,←hu,←hw,dist_eq_norm]; rfl
  have hab : a^2+b^2=4 := by
    have hh := parallelogram_law_with_norm_mul ℂ (u:ℂ) (w:ℂ)
    rw [Circle.norm_coe,Circle.norm_coe] at hh
    dsimp [a,b]
    nlinarith
  have hn : 0≤a := norm_nonneg _
  have hm : 0≤b := norm_nonneg _
  have hq : 0 < Real.sqrt 2 := by positivity
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  by_cases h : a≤b
  · refine ⟨w,hw,(le_div_iff₀ hq).mpr ?_⟩
    change dist (u:ℂ) (w:ℂ)*Real.sqrt 2 ≤ _
    rw [dist_eq_norm]
    change a*Real.sqrt 2 ≤ _
    rw [←hp]
    apply mul_le_mul_of_nonneg_left _ hn
    nlinarith [sq_le_sq' (by linarith : -b≤a) h]
  · refine ⟨-w,?_,(le_div_iff₀ hq).mpr ?_⟩
    · apply Subtype.ext
      simpa [Circle.coe_pow] using congrArg Subtype.val hw
    · change dist (u:ℂ) (-(w:ℂ)) * Real.sqrt 2 ≤ _
      rw [dist_eq_norm]
      rw [sub_neg_eq_add,←hp]
      change b*Real.sqrt 2 ≤ a*b
      rw [mul_comm b]
      apply mul_le_mul_of_nonneg_right _ hm
      nlinarith [sq_le_sq' (by linarith : -a≤b) (le_of_not_ge h)]

private lemma hausdorff (x y : Circle) : Metric.hausdorffDist (roots x) (roots y) ≤ dist x y / Real.sqrt 2 := by
  apply Metric.hausdorffDist_le_of_mem_dist (by positivity) (nearby x y)
  simpa only [dist_comm y x,dist_comm] using nearby y x

private lemma impossible : ¬ ∃ g : Circle → Circle, Continuous g ∧ ∀ x, g x ∈ roots x := by
  rintro ⟨g,hg,hroot⟩
  let f (z : Circle) : ℂ := (g (z^2) : ℂ)/(z:ℂ)
  have hc : Continuous f := by
    apply Continuous.div
    · exact continuous_subtype_val.comp (hg.comp (continuous_id.pow 2))
    · exact continuous_subtype_val
    · exact Circle.coe_ne_zero
  have hs (z : Circle) : (f z)^2=1 := by
    have h := congrArg Subtype.val (show (g (z^2))^2=z^2 from hroot _)
    change (g (z^2):ℂ)^2=(z:ℂ)^2 at h
    change ((g (z^2):ℂ)/(z:ℂ))^2=1
    rw [div_pow,h,div_self (pow_ne_zero _ (Circle.coe_ne_zero _))]
  have hf : (range f).Finite := by
    apply (show ({(1:ℂ),-1} : Set ℂ).Finite by simp).subset
    rintro _ ⟨z,rfl⟩
    exact sq_eq_one_iff.mp (hs z)
  have hsame : f 1 = f (-1) := by
    by_contra hn
    exact (isPreconnected_range hc).infinite_of_nontrivial
      ⟨f 1,mem_range_self _,f (-1),mem_range_self _,hn⟩ hf
  have hx : (g 1:ℂ)=-(g 1:ℂ) := by simpa [f,div_neg] using hsame
  exact Circle.coe_ne_zero _ (by linear_combination hx/2)

end OMA.S_mo_104224

theorem OMA.solution : type_of% @OMA.S_mo_104224.main := by
  exact ⟨OMA.S_mo_104224.description,OMA.S_mo_104224.upper,OMA.S_mo_104224.lower,
    OMA.S_mo_104224.hausdorff,OMA.S_mo_104224.impossible⟩
