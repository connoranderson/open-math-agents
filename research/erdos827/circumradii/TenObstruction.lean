import HyperbolaPosition
import TenCertificate
import Erdos827Bound.Geometry

/-! A ten-point general-position obstruction for five distinct circumradii.
The two signs of each parameter have the same squared parameter. -/
open Finset RectangularCircumradii EuclideanGeometry Erdos827
namespace HyperbolaTen

private theorem sqVal_big (i : Fin 5) : 1<sqVal i := by fin_cases i <;> norm_num [sqVal]
private theorem sqVal_injective : Function.Injective sqVal := by decide +kernel

noncomputable def parameter (i : Idx) : ℝ :=
  if i.2 then Real.sqrt (sqVal i.1 : ℝ) else -Real.sqrt (sqVal i.1 : ℝ)

private theorem rb (i : Fin 5) : 1< (sqVal i : ℝ) := by exact_mod_cast sqVal_big i
private theorem parameter_sq (i : Idx) : parameter i^2=(sqVal i.1 : ℝ) := by
  have p : 0≤ (sqVal i.1 : ℝ) := le_trans zero_le_one (rb _).le
  rcases i with ⟨i,b⟩; cases b <;> simp [parameter,Real.sq_sqrt p]
private theorem parameter_big (i : Idx) : 1 < |parameter i| := by
  have h := rb i.1
  rw [← parameter_sq] at h
  nlinarith [sq_abs (parameter i),abs_nonneg (parameter i)]
private theorem parameter_ne (i : Idx) : parameter i≠0 := by
  intro he; have h := parameter_big i; rw [he,abs_zero] at h; linarith

private theorem parameter_inj : Function.Injective parameter := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have e := congrArg (·^2) h
  rw [parameter_sq,parameter_sq] at e
  have ij : i=j := sqVal_injective (by exact_mod_cast e)
  subst j
  have p : 0<Real.sqrt (sqVal i : ℝ) := Real.sqrt_pos.mpr (lt_trans zero_lt_one (rb _))
  cases b <;> cases c
  · rfl
  · change -Real.sqrt (sqVal i : ℝ)=Real.sqrt (sqVal i : ℝ) at h; linarith
  · change Real.sqrt (sqVal i : ℝ) = -Real.sqrt (sqVal i : ℝ) at h; linarith
  · rfl

noncomputable def emb : Idx ↪ Plane := ⟨fun i => point (parameter i),point_injective.comp parameter_inj⟩
noncomputable def configuration : Finset Plane := univ.map emb

theorem configuration_card : configuration.card=10 := by simp [configuration,Idx]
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

theorem configuration_bad (Y : Finset Plane) (hY : Y⊆configuration) (hy : Y.card=5) :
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
  have hs : s.card=5 := by simpa using (congrArg card im).trans hy
  obtain ⟨t,ht,u,hu,neq,same⟩ := five_obstruction hs
  obtain ⟨ts,t3⟩ := mem_powersetCard.mp ht
  obtain ⟨us,u3⟩ := mem_powersetCard.mp hu
  intro rainbow
  rw [← im] at rainbow
  apply rainbow (t.map emb) (map_subset_map.mpr ts) (u.map emb) (map_subset_map.mpr us)
    (by simpa) (by simpa) (fun e => neq (map_injective emb e)) _ (label_circle t3)
  rw [same]
  exact label_circle u3

theorem eleven_le_n_five : 11≤Erdos827.n 5 := by
  unfold Erdos827.n
  apply le_csInf
  · exact ⟨62,fun X hX hg => Erdos827Bound.exists_five_distinct_circumradii X hX hg.2⟩
  · intro m hm
    by_contra! h
    have small : m≤configuration.card := by rw [configuration_card]; omega
    obtain ⟨V,hv,cardV⟩ := le_card_iff_exists_subset_card.mp small
    have gen : InGeneralPosition (V : Set Plane) := ⟨configuration_general.1.mono hv,
      fun T ht => configuration_general.2 T (ht.trans hv)⟩
    obtain ⟨Y,hY,hy,rainbow⟩:=hm V cardV gen
    exact configuration_bad Y (hY.trans hv) hy rainbow

end HyperbolaTen
