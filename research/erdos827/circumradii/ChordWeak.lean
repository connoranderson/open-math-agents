import ChordDirections
import Erdos827Bound.FourInfiniteRadius

/-! Opposite chord-direction products characterize a generalized circle:
a Euclidean circle or a line. -/
open Complex EuclideanGeometry Erdos827 RectangularCircumradii ErdosFourDirections
open scoped ComplexConjugate
namespace ChordDirections

private theorem real_multiplier {x y : ℂ} (hx : x≠0) (hy : y≠0) :
    x/conj x=y/conj y ↔ ∃r : ℝ, x=(r:ℂ)*y := by
  have cx : conj x≠0 := by simpa only [map_zero] using (starRingEnd ℂ).injective.ne hx
  have cy : conj y≠0 := by simpa only [map_zero] using (starRingEnd ℂ).injective.ne hy
  constructor
  · intro eq
    have cross:=(div_eq_div_iff cx cy).mp eq
    have real : conj (x/y)=x/y := by
      rw [map_div₀]
      apply (div_eq_div_iff cy hy).mpr
      linear_combination -cross
    obtain ⟨r,hr⟩:=Complex.conj_eq_iff_real.mp real
    exact ⟨r,(div_eq_iff hy).mp hr⟩
  · rintro ⟨r,hr⟩
    apply (div_eq_div_iff cx cy).mpr
    rw [hr,map_mul,Complex.conj_ofReal]
    ring

theorem collinear_iff_equal_edges {a b c : Plane} (ac : a≠c) (bc : b≠c) :
    Collinear ℝ ({a,b,c}:Set Plane) ↔
      edge (toComplex a) (toComplex c)=edge (toComplex b) (toComplex c) := by
  let x:=toComplex a-toComplex c
  let y:=toComplex b-toComplex c
  have xn : x≠0 := sub_ne_zero.mpr (toComplex.injective.ne ac)
  have yn : y≠0 := sub_ne_zero.mpr (toComplex.injective.ne bc)
  change _ ↔ x/conj x=y/conj y
  rw [real_multiplier xn yn]
  constructor
  · intro col
    have mem : (a-ᵥc)+ᵥc ∈ line[ℝ,c,b] := by
      rw [vsub_vadd]
      exact col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) bc.symm
    obtain ⟨r,hr⟩:=vadd_left_mem_affineSpan_pair.mp mem
    change r • (b-c)=a-c at hr
    refine ⟨r,?_⟩
    simpa only [x,y,map_smul,map_sub,Complex.real_smul] using congrArg toComplex hr.symm
  · rintro ⟨r,hr⟩
    have eq : r • (b-c)=a-c := by
      apply toComplex.injective
      simpa only [map_sub,map_smul,Complex.real_smul] using hr.symm
    have mem : (a-ᵥc)+ᵥc ∈ line[ℝ,c,b] := vadd_left_mem_affineSpan_pair.mpr ⟨r,eq⟩
    rw [vsub_vadd] at mem
    have col:=collinear_insert_of_mem_affineSpan_pair mem
    simpa only [Set.pair_comm c b] using col

theorem opposite_circle_or_line {a b c d : Plane}
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d)
    (crossing : edge (toComplex a) (toComplex c)*edge (toComplex b) (toComplex d)=
      edge (toComplex b) (toComplex c)*edge (toComplex a) (toComplex d)) :
    Cospherical ({a,b,c,d}:Set Plane) ∨ Collinear ℝ ({a,b,c,d}:Set Plane) := by
  classical
  let A:=toComplex a
  let B:=toComplex b
  let C:=toComplex c
  let D:=toComplex d
  change edge A C*edge B D=edge B C*edge A D at crossing
  have nz {z w : ℂ} (h : z≠w) : edge z w≠0 := by
    have v:=sub_ne_zero.mpr h
    exact div_ne_zero v (by simpa only [map_zero] using (starRingEnd ℂ).injective.ne v)
  have together : Collinear ℝ ({a,b,c}:Set Plane) ↔ Collinear ℝ ({a,b,d}:Set Plane) := by
    rw [collinear_iff_equal_edges ac bc,collinear_iff_equal_edges ad bd]
    change edge A C=edge B C ↔ edge A D=edge B D
    constructor
    · intro h
      rw [h] at crossing
      exact (mul_left_cancel₀ (nz (toComplex.injective.ne bc)) crossing).symm
    · intro h
      rw [h] at crossing
      exact mul_right_cancel₀ (nz (toComplex.injective.ne bd)) crossing
  by_cases col : Collinear ℝ ({a,b,c}:Set Plane)
  · right
    have cOn : c∈line[ℝ,a,b]:=col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ab
    have dOn : d∈line[ℝ,a,b]:=(together.mp col).mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ab
    have four:=collinear_insert_insert_of_mem_affineSpan_pair cOn dOn
    convert four using 1
    ext x
    simp [or_comm,or_left_comm]
  · left
    have nc : ¬Collinear ℝ (↑({a,b,c}:Finset Plane):Set Plane) := by simpa using col
    have nd : ¬Collinear ℝ (↑({a,b,d}:Finset Plane):Set Plane) := by simpa using (mt together.mpr col)
    obtain ⟨r,o,ho⟩:=(exists_circle_iff (by simp [ab,ac,bc])).mpr nc
    obtain ⟨s,u,hu⟩:=(exists_circle_iff (by simp [ab,ad,bd])).mpr nd
    have eq : o=u := by
      apply toComplex.injective
      apply recover_centre (toComplex.injective.ne ab) (toComplex.injective.ne ac) (toComplex.injective.ne ad)
        (toComplex.injective.ne bc) (toComplex.injective.ne bd) _ _ _ _ crossing
      all_goals rw [←dist_eq_norm,←dist_eq_norm,toComplex.isometry.dist_eq,toComplex.isometry.dist_eq]
      · exact (ho _ (by simp)).trans (ho _ (by simp)).symm
      · exact (ho _ (by simp)).trans (ho _ (by simp)).symm
      · exact (hu _ (by simp)).trans (hu _ (by simp)).symm
      · exact (hu _ (by simp)).trans (hu _ (by simp)).symm
    subst u
    refine ⟨o,dist a o,?_⟩
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · rfl
    · exact (ho _ (by simp)).trans (ho _ (by simp)).symm
    · exact (ho _ (by simp)).trans (ho _ (by simp)).symm
    · exact (hu _ (by simp)).trans (hu _ (by simp)).symm

theorem uncrossed_weak {X : Finset Plane} (noline : noFourCollinear X) (nocircle : NoFourConcyclic (X:Set Plane))
    {a b c d : Plane} (ha : a∈X) (hb : b∈X) (hc : c∈X) (hd : d∈X)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    edge (toComplex a) (toComplex c)*edge (toComplex b) (toComplex d)≠
      edge (toComplex b) (toComplex c)*edge (toComplex a) (toComplex d) := by
  classical
  intro e
  let Q:Finset Plane:={a,b,c,d}
  have qs : Q⊆X := by simp [Q,Finset.insert_subset_iff,ha,hb,hc,hd]
  have q4 : Q.card=4 := by simp [Q,ab,ac,ad,bc,bd,cd]
  rcases opposite_circle_or_line ab ac ad bc bd e with h|h
  · apply nocircle (Q:Set Plane) (Finset.coe_subset.mpr qs) (by simpa using q4)
    simpa only [Q,Finset.coe_insert,Finset.coe_singleton] using h
  · apply noline Q qs q4
    simpa only [Q,Finset.coe_insert,Finset.coe_singleton] using h

theorem weak_model_uncrossed (m : WeakSevenPoints) {a b c d : Fin 7}
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    edge (toComplex (m.p a)) (toComplex (m.p c))*edge (toComplex (m.p b)) (toComplex (m.p d))≠
      edge (toComplex (m.p b)) (toComplex (m.p c))*edge (toComplex (m.p a)) (toComplex (m.p d)) := by
  have ins i : m.p i∈Finset.univ.image m.p := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact uncrossed_weak m.noLine m.noCircle (ins a) (ins b) (ins c) (ins d)
    (m.inj.ne ab) (m.inj.ne ac) (m.inj.ne ad) (m.inj.ne bc) (m.inj.ne bd) (m.inj.ne cd)

#print axioms opposite_circle_or_line
#print axioms uncrossed_weak
#print axioms weak_model_uncrossed
end ChordDirections
