import CycleGeometry
import Similarity
import RadiusAPI

/-! A repeated circumradius on a fixed chord pairs the complex edge directions
of its two completing vertices. -/
open Complex EuclideanGeometry Erdos827 RectangularCircumradii
open scoped ComplexConjugate
namespace ChordDirections

noncomputable def edge (a b : ℂ) : ℂ := (a-b)/conj (a-b)

theorem edge_comm (a b : ℂ) : edge a b=edge b a := by
  unfold edge
  rw [show b-a=-(a-b) by ring, map_neg, neg_div_neg_eq]

private theorem conj_ne {z : ℂ} (h : z≠0) : conj z≠0 := by
  simpa only [map_zero] using (starRingEnd ℂ).injective.ne h

private theorem edge_on_circle {a c o : ℂ} (ne : a≠c) (same : ‖a-o‖=‖c-o‖) :
    edge a c * conj (c-o) = -(a-o) := by
  have eq : (a-o)*conj (a-o)=(c-o)*conj (c-o) := by
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,same]
  have den : conj (a-c)≠0 := conj_ne (sub_ne_zero.mpr ne)
  unfold edge
  field_simp
  rw [map_sub,map_sub] at eq
  simp only [map_sub]
  linear_combination eq

theorem reflected_edge_product {a b c d o s : ℂ} (ne : a≠b)
    (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d)
    (centres : o+s=a+b) (eac : ‖a-o‖=‖c-o‖) (ebc : ‖b-o‖=‖c-o‖)
    (ead : ‖a-s‖=‖d-s‖) (ebd : ‖b-s‖=‖d-s‖) :
    edge a c * edge a d = edge b c * edge b d := by
  have hc : c≠o := by
    intro h
    subst c
    simp at eac ebc
    exact ne (sub_left_inj.mp (eac.trans ebc.symm))
  have hd : d≠s := by
    intro h
    subst d
    simp at ead ebd
    exact ne (sub_left_inj.mp (ead.trans ebd.symm))
  have h1 := edge_on_circle ac eac
  have h2 := edge_on_circle bd ebd
  have h3 := edge_on_circle ad ead
  have h4 := edge_on_circle bc ebc
  apply mul_right_cancel₀ (mul_ne_zero (conj_ne (sub_ne_zero.mpr hc)) (conj_ne (sub_ne_zero.mpr hd)))
  calc _ = (edge a c * conj (c-o)) * (edge a d * conj (d-s)) := by ring
       _ = (edge b c * conj (c-o)) * (edge b d * conj (d-s)) := by
         rw [h1,h2,h3,h4]
         have e : s=a+b-o := by linear_combination centres
         rw [e]
         ring
       _ = _ := by ring

set_option maxHeartbeats 1200000 in
theorem paired_chord {X : Finset Plane} (gp : NoFourConcyclic (X : Set Plane))
    {a b c d : Plane} (ha : a∈X) (hb : b∈X) (hc : c∈X) (hd : d∈X)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d)
    {r : ℝ} (h₁ : OnCircleOfRadius {a,b,c} r) (h₂ : OnCircleOfRadius {a,b,d} r) :
    edge (toComplex a) (toComplex c) * edge (toComplex a) (toComplex d) =
      edge (toComplex b) (toComplex c) * edge (toComplex b) (toComplex d) := by
  classical
  obtain ⟨o,ho⟩ := h₁
  obtain ⟨s,hs⟩ := h₂
  have os : o≠s := by
    rintro rfl
    apply gp (↑({a,b,c,d} : Finset Plane)) (Finset.coe_subset.mpr (by simp [Finset.insert_subset_iff,ha,hb,hc,hd]))
      (by simp [ab,ac,ad,bc,bd,cd])
    refine ⟨o,r,?_⟩
    intro x hx
    change x∈({a,b,c,d} : Finset Plane) at hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ho _ (by simp)
    · exact ho _ (by simp)
    · exact ho _ (by simp)
    · exact hs _ (by simp)
  have sum := CircumradiusCycles.centres_sum ab os (ho _ (by simp)) (ho _ (by simp))
    (hs _ (by simp)) (hs _ (by simp))
  apply reflected_edge_product (o:=toComplex o) (s:=toComplex s) (toComplex.injective.ne ab)
    (toComplex.injective.ne ac) (toComplex.injective.ne ad)
    (toComplex.injective.ne bc) (toComplex.injective.ne bd)
  · simpa only [map_add] using congrArg toComplex sum
  all_goals rw [← dist_eq_norm, ← dist_eq_norm, toComplex.isometry.dist_eq, toComplex.isometry.dist_eq]
  · exact (ho _ (by simp)).trans (ho _ (by simp)).symm
  · exact (ho _ (by simp)).trans (ho _ (by simp)).symm
  · exact (hs _ (by simp)).trans (hs _ (by simp)).symm
  · exact (hs _ (by simp)).trans (hs _ (by simp)).symm

theorem recover_centre {a b c d o s : ℂ} (ab : a≠b)
    (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d)
    (eac : ‖a-o‖=‖c-o‖) (ebc : ‖b-o‖=‖c-o‖)
    (ead : ‖a-s‖=‖d-s‖) (ebd : ‖b-s‖=‖d-s‖)
    (crossing : edge a c * edge b d=edge b c*edge a d) : o=s := by
  have h : (a-o)*(b-s)=(b-o)*(a-s) := by
    calc _ = (edge a c * conj (c-o))*(edge b d * conj (d-s)) := by
              rw [edge_on_circle ac eac,edge_on_circle bd ebd];ring
         _ = (edge b c * conj (c-o))*(edge a d * conj (d-s)) := by
              linear_combination conj (c-o)*conj (d-s)*crossing
         _ = _ := by rw [edge_on_circle bc ebc,edge_on_circle ad ead];ring
  have prod : (a-b)*(o-s)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr ab))

set_option maxHeartbeats 1200000 in
theorem uncrossed {X : Finset Plane} (gp : InGeneralPosition (X : Set Plane))
    {a b c d : Plane} (ha : a∈X) (hb : b∈X) (hc : c∈X) (hd : d∈X)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    edge (toComplex a) (toComplex c) * edge (toComplex b) (toComplex d) ≠
      edge (toComplex b) (toComplex c) * edge (toComplex a) (toComplex d) := by
  classical
  intro e
  have abc : ({a,b,c}:Finset Plane)⊆X := by simp [Finset.insert_subset_iff,ha,hb,hc]
  have abd : ({a,b,d}:Finset Plane)⊆X := by simp [Finset.insert_subset_iff,ha,hb,hd]
  obtain ⟨o,ho⟩ := CircumradiusColour.on_rad gp abc (by simp [ab,ac,bc])
  obtain ⟨s,hs⟩ := CircumradiusColour.on_rad gp abd (by simp [ab,ad,bd])
  have so : o=s := by
    apply toComplex.injective
    apply recover_centre (toComplex.injective.ne ab) (toComplex.injective.ne ac)
      (toComplex.injective.ne ad) (toComplex.injective.ne bc) (toComplex.injective.ne bd) _ _ _ _ e
    all_goals rw [← dist_eq_norm, ← dist_eq_norm, toComplex.isometry.dist_eq, toComplex.isometry.dist_eq]
    · exact (ho _ (by simp)).trans (ho _ (by simp)).symm
    · exact (ho _ (by simp)).trans (ho _ (by simp)).symm
    · exact (hs _ (by simp)).trans (hs _ (by simp)).symm
    · exact (hs _ (by simp)).trans (hs _ (by simp)).symm
  subst s
  apply gp.2 (↑({a,b,c,d} : Finset Plane)) (Finset.coe_subset.mpr (by simp [Finset.insert_subset_iff,ha,hb,hc,hd]))
    (by simp [ab,ac,ad,bc,bd,cd])
  refine ⟨o,dist a o,?_⟩
  intro x hx
  change x∈({a,b,c,d} : Finset Plane) at hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · rfl
  · exact (ho _ (by simp)).trans (ho _ (by simp)).symm
  · exact (ho _ (by simp)).trans (ho _ (by simp)).symm
  · exact (hs _ (by simp)).trans (hs _ (by simp)).symm

end ChordDirections
#print axioms ChordDirections.uncrossed
#print axioms ChordDirections.paired_chord
