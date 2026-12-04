import Mathlib
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal
namespace OMA.Orientation
noncomputable def fair : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
noncomputable instance : IsProbabilityMeasure fair := by unfold fair; infer_instance
noncomputable def coins (B : Type*) [Fintype B] : Measure (B → Bool) :=
  Measure.pi (fun _ : B => fair)
noncomputable instance (B : Type*) [Fintype B] : IsProbabilityMeasure (coins B) := by
  unfold coins; infer_instance
variable {B I K : Type*} [Fintype B] [Fintype K]
def cylinder (coord : I × K → B) (want : I × K → Bool) (i : I) : Set (B → Bool) :=
  {ω | ∀ j, ω (coord (i,j)) = want (i,j)}

private lemma cylinder_product (coord : I × K → B) (want : I × K → Bool)
    (hinj : Function.Injective coord) (s : Finset I) :
    coins B (⋂ i ∈ s, cylinder coord want i) = ((2 : ℝ≥0∞)⁻¹ ^ Fintype.card K) ^ s.card := by
  classical
  let X : I × K → (B → Bool) → Bool := fun a ω => ω (coord a)
  have hi : iIndepFun X (coins B) := by
    have h : iIndepFun (fun (b : B) (ω : B → Bool) => ω b) (coins B) :=
      iIndepFun_pi (μ := fun _ : B => fair) (X := fun _ => id) (fun _ => aemeasurable_id)
    exact h.precomp hinj
  have hp (a : I × K) : coins B ((X a) ⁻¹' {want a}) = (2 : ℝ≥0∞)⁻¹ := by
    have h := (measurePreserving_eval (fun _ : B => fair) (coord a)).measure_preimage
      (MeasurableSet.singleton (want a)).nullMeasurableSet
    change coins B ((X a) ⁻¹' {want a}) = fair {want a} at h
    rw [h]
    simp [fair, PMF.uniformOfFintype_apply]
  have hset : (⋂ i ∈ s, cylinder coord want i) =
      ⋂ a ∈ s ×ˢ (univ : Finset K), (X a) ⁻¹' {want a} := by
    ext ω
    simp [cylinder, X]
    grind
  rw [hset, hi.measure_inter_preimage_eq_mul _ (fun _ _ => MeasurableSet.singleton _)]
  simp [hp, ← pow_mul, Nat.mul_comm]

omit [Fintype K] in
lemma cylinders_measurable (coord : I × K → B) (want : I × K → Bool) (i : I) :
    MeasurableSet (cylinder coord want i) := by
  exact Set.to_countable _ |>.measurableSet

lemma cylinders_mass (coord : I × K → B) (want : I × K → Bool)
    (hinj : Function.Injective coord) (i : I) :
    coins B (cylinder coord want i) = (2 : ℝ≥0∞)⁻¹ ^ Fintype.card K := by
  simpa using cylinder_product coord want hinj {i}

lemma cylinders_indep (coord : I × K → B) (want : I × K → Bool)
    (hinj : Function.Injective coord) : iIndepSet (cylinder coord want) (coins B) := by
  rw [iIndepSet_iff_iIndepSets_singleton (cylinders_measurable coord want), iIndepSets_singleton_iff]
  intro s
  simp [cylinder_product coord want hinj, cylinders_mass coord want hinj]
end OMA.Orientation
