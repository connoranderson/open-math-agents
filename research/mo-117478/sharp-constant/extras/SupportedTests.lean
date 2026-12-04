import ExteriorOrder

open MeasureTheory OMA.S_mo_117478 ExteriorOrder
namespace ExteriorSupported

/-- Smooth ambient functions supported inside the domain give its compact interior test class. -/
def supportedAt (q : WithTop ℕ∞) (s : Set Space) : Set ℝ := {C | 0≤C ∧
  ∀ u : Space→ℝ, ContDiff ℝ q u → HasCompactSupport u → tsupport u ⊆ s →
    (∫ x in s,(u x)^4) ≤ C*den (∫ x in s,(u x)^2) (∫ x in s,‖fderiv ℝ u x‖^2)}

theorem moments_in_support {u : Space→ℝ} {s : Set Space} (inside : tsupport u ⊆ s) :
    (∫ x in s,(u x)^4)=(∫ x,(u x)^4) ∧ (∫ x in s,(u x)^2)=(∫ x,(u x)^2) ∧
    (∫ x in s,‖fderiv ℝ u x‖^2)=(∫ x,‖fderiv ℝ u x‖^2) := by
  have away (x : Space) (h : x∉s) : x∉tsupport u := fun hx=>h (inside hx)
  refine ⟨setIntegral_eq_integral_of_forall_compl_eq_zero ?_,
    setIntegral_eq_integral_of_forall_compl_eq_zero ?_,setIntegral_eq_integral_of_forall_compl_eq_zero ?_⟩
  · intro x hx; simp [image_eq_zero_of_notMem_tsupport (away x hx)]
  · intro x hx; simp [image_eq_zero_of_notMem_tsupport (away x hx)]
  · intro x hx; simp [fderiv_of_notMem_tsupport (𝕜:=ℝ) (away x hx)]

/-- Translating a compact ambient test past the unit ball puts its support inside the exterior.
Every derivative order enjoys the same sharp constant on these interior tests. -/
theorem supported_constants (q : WithTop ℕ∞) :
    supportedAt q exterior = admissibleAt q Set.univ := by
  ext C
  constructor
  · rintro ⟨hpos,ext⟩
    refine ⟨hpos,?_⟩
    intro u hu hc
    obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
    let z : Space := EuclideanSpace.single 0 (|R|+2)
    have zn : ‖z‖ = |R|+2 := by
      simp [z,Real.norm_eq_abs,abs_of_nonneg (show 0≤|R|+2 by positivity)]
    let v := u ∘ (Homeomorph.addLeft (-z))
    have hv : ContDiff ℝ q v := hu.comp (by change ContDiff ℝ q (fun x : Space=> -z+x); fun_prop)
    have vc : HasCompactSupport v := hc.comp_homeomorph _
    have within : tsupport v ⊆ exterior := by
      intro x hx
      change x∈tsupport (u ∘ (Homeomorph.addLeft (-z))) at hx
      rw [tsupport_comp_eq_preimage] at hx
      have near := hR (-z+x) hx
      have dist : ‖z‖≤‖-z+x‖+‖x‖ := by
        have ineq := norm_sub_le x (-z+x)
        rw [show x-(-z+x)=z by abel] at ineq
        exact ineq.trans_eq (add_comm _ _)
      change 1 < ‖x‖
      linarith [le_abs_self R]
    have bound := ext v hv vc within
    obtain ⟨a,b,c⟩ := moments_in_support within
    rw [a,b,c] at bound
    have change_integral (g : Space→ℝ) : (∫ x,g (-z+x))=∫ x,g x := integral_add_left_eq_self g _
    have ed (x : Space) : fderiv ℝ v x = fderiv ℝ u (-z+x) :=
      fderiv_comp_add_left (𝕜:=ℝ) (f:=u) (a:= -z) (x:=x)
    have fourth : (∫ x,(v x)^4)=∫ x,(u x)^4 := change_integral (fun x=>(u x)^4)
    have mass : (∫ x,(v x)^2)=∫ x,(u x)^2 := change_integral (fun x=>(u x)^2)
    simp only [ed] at bound
    rw [fourth,mass,change_integral (fun x=>‖fderiv ℝ u x‖^2)] at bound
    simpa only [setIntegral_univ] using bound
  · rintro ⟨cp,whole⟩
    refine ⟨cp,?_⟩
    intro u hu hc sup
    obtain ⟨a,b,c⟩ := moments_in_support sup
    rw [a,b,c]
    simpa only [setIntegral_univ] using whole u hu hc

end ExteriorSupported
#print axioms ExteriorSupported.supported_constants
