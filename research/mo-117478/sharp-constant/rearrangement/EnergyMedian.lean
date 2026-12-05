import Mathlib

namespace ExteriorMedian
open Set Filter MeasureTheory
open scoped Topology
abbrev Space := EuclideanSpace ℝ (Fin 3)
def left (t : ℝ) := {x : Space | x 0 < t}
def right (t : ℝ) := {x : Space | t < x 0}

lemma coordinate : Continuous (fun x : Space => x 0) :=
  (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 3=>ℝ) 0).continuous

lemma null_slice (t : ℝ) : volume {x : Space | x 0=t}=0 := by
  let plane : AffineSubspace ℝ Space := ⟨{x | x 0=t}, by
    intro s a b c ha hb hc
    change a 0=t at ha
    change b 0=t at hb
    change c 0=t at hc
    change s*(a 0-b 0)+c 0=t
    rw [ha,hb,hc]; ring⟩
  apply Measure.addHaar_affineSubspace volume plane
  intro eq
  let y : Space := WithLp.toLp 2 (fun _ : Fin 3=>t+1)
  have mem : y∈plane := by rw [eq]; trivial
  change t+1=t at mem
  linarith

lemma left_measurable (t : ℝ) : MeasurableSet (left t) := measurableSet_lt coordinate.measurable measurable_const

lemma a.e_split (t : ℝ) : (left t)ᶜ =ᵐ[volume] right t := by
  have ne : ∀ᵐ x : Space, x 0 ≠ t := ae_iff.mpr (by simpa using null_slice t)
  filter_upwards [ne] with x hx
  change (¬ x 0 < t) = (t < x 0)
  exact propext ⟨fun h=>lt_of_le_of_ne (le_of_not_gt h) hx.symm,fun h=>not_lt.mpr h.le⟩

theorem split_integral {f : Space→ℝ} (hf : Integrable f) (t : ℝ) :
    (∫ x in left t,f x)+(∫ x in right t,f x)=∫ x,f x := by
  rw [← setIntegral_congr_set (f:=f) (a.e_split t)]
  exact integral_add_compl (left_measurable t) hf

theorem continuous_left_integral {f : Space→ℝ} (hf : Integrable f) :
    Continuous (fun t=>∫ x in left t,f x) := by
  classical
  simp_rw [←integral_indicator (left_measurable _)]
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_integral_filter_of_dominated_convergence (fun x=>‖f x‖)
  · exact Eventually.of_forall fun z=>hf.aestronglyMeasurable.indicator (left_measurable z)
  · exact Eventually.of_forall fun z=>ae_of_all _ fun x=>by
      by_cases h : x∈left z <;> simp [Set.indicator,h]
  · exact hf.norm
  · have ne : ∀ᵐ x : Space, x 0 ≠ t := ae_iff.mpr (by simpa using null_slice t)
    filter_upwards [ne] with x hx
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hx with less|greater
    · filter_upwards [eventually_gt_nhds less] with z hz
      simp only [Set.indicator_of_mem (show x∈left t from less),Set.indicator_of_mem (show x∈left z from hz)]
    · filter_upwards [eventually_lt_nhds greater] with z hz
      simp only [Set.indicator_of_notMem (show x∉left t from not_lt.mpr greater.le),
        Set.indicator_of_notMem (show x∉left z from not_lt.mpr hz.le)]

theorem median {f : Space→ℝ} (hf : Integrable f) (hc : HasCompactSupport f) (pos : 0 ≤ ∫ x,f x) :
    ∃ t : ℝ, (∫ x in left t,f x)=(∫ x,f x)/2 ∧ (∫ x in right t,f x)=(∫ x,f x)/2 := by
  classical
  have compact := hc.image coordinate
  obtain ⟨a,ha⟩ := compact.bddBelow
  obtain ⟨b,hb⟩ := compact.bddAbove
  let low := min a b-1
  let high := max a b+1
  have outsideLow (x : Space) (hx : x∈left low) : f x=0 := by
    by_contra bad
    have mem := subset_tsupport f (show x∈Function.support f from bad)
    have h := ha (mem_image_of_mem (fun y : Space=>y 0) mem)
    change x 0 < min a b-1 at hx
    have := min_le_left a b
    linarith
  have outsideHi (x : Space) (hx : x∈right high) : f x=0 := by
    by_contra bad
    have mem := subset_tsupport f (show x∈Function.support f from bad)
    have h := hb (mem_image_of_mem (fun y : Space=>y 0) mem)
    change max a b+1 < x 0 at hx
    have := le_max_right a b
    linarith
  have start : (∫ x in left low,f x)=0 := setIntegral_eq_zero_of_forall_eq_zero outsideLow
  have stopR : (∫ x in right high,f x)=0 := setIntegral_eq_zero_of_forall_eq_zero outsideHi
  have stop := split_integral hf high
  rw [stopR,add_zero] at stop
  have order : low≤high := by
    dsimp [low,high]
    linarith [min_le_left a b, le_max_left a b]
  have mid : (∫ x,f x)/2∈ Set.Icc (∫ x in left low,f x) (∫ x in left high,f x) := by
    rw [start,stop]; constructor <;> linarith
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc order (continuous_left_integral hf).continuousOn mid
  refine ⟨t,ht,?_⟩
  have sum := split_integral hf t
  change (∫ x in left t,f x)=(∫ x,f x)/2 at ht
  linarith

end ExteriorMedian
#print axioms ExteriorMedian.median
