import HyperbolaPosition
import Erdos827Bound.Geometry

/-! Six explicit signed points on xy=1. The parameters are ±2, ±3, ±4.
Each of the fifteen four-subsets repeats a circumradius. The prior n₄=7
record by sallerk (2026-09-22) and the independent certifying article at
https://computoergosum.com/en/principia/erdos-827-n4.html report a different
integer-coordinate representative of this centrally symmetric family. -/
open Classical Finset RectangularCircumradii EuclideanGeometry Erdos827
namespace ErdosFourDirections.Six


abbrev Idx := Fin 3 × Bool
def sqVal : Fin 3 → ℚ := ![4,9,16]
def qh (x : ℚ) := x+1/x
def label (t : Finset Idx) := qh (∏ i ∈ t,sqVal i.1)+∑ i ∈ t,qh (sqVal i.1)

private lemma finite_obstruction_aux :
    ((univ : Finset Idx).powersetCard 4).filter
      (fun s => 4 ≤ ((s.powersetCard 3).image label).card) = ∅ := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

theorem four_obstruction {s : Finset Idx} (hs : s.card=4) :
    ∃ t ∈ s.powersetCard 3, ∃ u ∈ s.powersetCard 3, t≠u ∧ label t=label u := by
  have few : ((s.powersetCard 3).image label).card<4 := by
    by_contra! h
    have mem : s∈((univ : Finset Idx).powersetCard 4).filter
      (fun b => 4 ≤ ((b.powersetCard 3).image label).card) :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hs⟩,h⟩
    rw [finite_obstruction_aux] at mem
    exact notMem_empty _ mem
  by_contra! no
  have one : Set.InjOn label (s.powersetCard 3) := by
    intro t ht u hu eq
    by_contra distinct
    exact no t ht u hu distinct eq
  rw [Finset.card_image_iff.mpr one,Finset.card_powersetCard,hs] at few
  norm_num [Nat.choose] at few


noncomputable def parameter (i : Idx) : ℝ :=
  if i.2 then ![(2:ℝ),3,4] i.1 else -(![(2:ℝ),3,4] i.1)

private theorem parameter_sq (i : Idx) : parameter i^2=(sqVal i.1 : ℝ) := by
  obtain ⟨i,b⟩:=i
  fin_cases i <;> cases b <;> norm_num [sqVal,parameter]
private theorem parameter_big (i : Idx) : 1 < |parameter i| := by
  obtain ⟨i,b⟩:=i
  fin_cases i <;> cases b <;> norm_num [parameter]
private theorem parameter_ne (i : Idx) : parameter i≠0 := by
  intro e;have h:=parameter_big i;rw [e,abs_zero] at h;linarith
private theorem parameter_inj : Function.Injective parameter := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [parameter] at h <;> rfl

noncomputable def emb : Idx ↪ Plane := ⟨fun i => point (parameter i),point_injective.comp parameter_inj⟩
noncomputable def configuration : Finset Plane := univ.map emb

theorem configuration_card : configuration.card=6 := by simp [configuration,Idx]
theorem configuration_general : InGeneralPosition (configuration : Set Plane) := by
  have sub : (configuration : Set Plane) ⊆ point '' {t : ℝ | 1 < |t|} := by
    intro a ha
    obtain ⟨i,_,rfl⟩:= mem_map.mp ha
    exact ⟨parameter i,parameter_big i,rfl⟩
  exact ⟨big_hyperbola_general.1.mono sub,fun T ht => big_hyperbola_general.2 T (ht.trans sub)⟩

private theorem label_circle {t : Finset Idx} (ht : t.card=3) :
    OnCircleOfRadius (t.map emb) (Real.sqrt ((label t : ℝ)/4)) := by
  classical
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩:=card_eq_three.mp ht
  have e : (label {i,j,k} : ℝ)=F (parameter i^2) (parameter j^2) (parameter k^2) := by
    simp [label,F,h,qh,parameter_sq,hij,hik,hjk,Rat.cast_add,Rat.cast_mul]; ring
  have f := four_radiusSq_eq_F (parameter_ne i) (parameter_ne j) (parameter_ne k)
  rw [← f] at e
  rw [e,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ)≠0)]
  obtain ⟨hi,hj,hk⟩ := three_distances (parameter_ne i) (parameter_ne j) (parameter_ne k)
  refine ⟨center (parameter i) (parameter j) (parameter k),?_⟩
  intro a ha
  obtain ⟨z,hz,rfl⟩:=mem_map.mp ha
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl <;> assumption

theorem configuration_bad (Y : Finset Plane) (hY : Y⊆configuration) (hy : Y.card=4) :
    ¬HasDistinctCircumradii Y := by
  classical
  let s := univ.filter (fun i => emb i∈Y)
  have im : s.map emb=Y := by
    ext a
    constructor
    · rintro ha
      obtain ⟨i,hi,rfl⟩:=mem_map.mp ha
      exact (mem_filter.mp hi).2
    · intro ha
      obtain ⟨i,_,rfl⟩:=mem_map.mp (hY ha)
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  have hs : s.card=4 := by simpa using (congrArg card im).trans hy
  obtain ⟨t,ht,u,hu,neq,same⟩ := four_obstruction hs
  obtain ⟨ts,t3⟩ := mem_powersetCard.mp ht
  obtain ⟨us,u3⟩ := mem_powersetCard.mp hu
  intro rainbow
  rw [← im] at rainbow
  apply rainbow (t.map emb) (map_subset_map.mpr ts) (u.map emb) (map_subset_map.mpr us)
    (by simpa) (by simpa) (fun e => neq (map_injective emb e)) _ (label_circle t3)
  rw [same]
  exact label_circle u3

theorem seven_le_n_four : 7≤Erdos827.n 4 := by
  unfold Erdos827.n
  apply le_csInf
  · refine ⟨62,fun X sz gp=>?_⟩
    obtain ⟨Y,ys,y5,good⟩:=Erdos827Bound.exists_five_distinct_circumradii X sz gp.2
    obtain ⟨Z,zy,z4⟩:=Finset.exists_subset_card_eq (show 4≤Y.card by omega)
    exact ⟨Z,zy.trans ys,z4,fun T ts U us=>good T (ts.trans zy) U (us.trans zy)⟩
  · intro m hm
    by_contra! h
    have small : m≤configuration.card := by rw [configuration_card]; omega
    obtain ⟨V,hv,cardV⟩ := le_card_iff_exists_subset_card.mp small
    have gen : InGeneralPosition (V : Set Plane) := ⟨configuration_general.1.mono hv,
      fun T ht => configuration_general.2 T (ht.trans hv)⟩
    obtain ⟨Y,hY,hy,rainbow⟩:=hm V cardV gen
    exact configuration_bad Y (hY.trans hv) hy rainbow

#print axioms configuration_card
#print axioms configuration_general
#print axioms configuration_bad
#print axioms seven_le_n_four
end ErdosFourDirections.Six
