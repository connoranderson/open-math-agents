import Similarity
import HyperbolaGeometry

/-! A rectangular hyperbola pencil through four normalized points. -/
namespace RectangularCircumradii
open Erdos827 EuclideanGeometry

theorem triple_sphere {a b c : Plane} (hn : ¬Collinear ℝ ({a,b,c}:Set Plane)) :
    Cospherical ({a,b,c}:Set Plane) := by
  let s : Affine.Simplex ℝ Plane 2 := ⟨![a,b,c],affineIndependent_iff_not_collinear_set.mpr hn⟩
  refine ⟨s.circumcenter,s.circumradius,?_⟩
  intro z hz
  rcases hz with (rfl|rfl|h)
  · exact s.dist_circumcenter_eq_circumradius 0
  · exact s.dist_circumcenter_eq_circumradius 1
  · rw [Set.mem_singleton_iff.mp h]; exact s.dist_circumcenter_eq_circumradius 2

theorem face_circle (X : Finset Plane) (tri : NonTrilinear (X:Set Plane))
    (T : Finset Plane) (sub : T ⊆ X) (card : T.card=3) :
    ∃ r, OnCircleOfRadius T r := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp card
  have hn := tri (sub (show a∈({a,b,c}:Finset Plane) by simp)) (sub (by simp : b∈ _)) (sub (by simp : c∈ _)) hab hbc hac
  obtain ⟨o,r,h⟩ := triple_sphere hn
  exact ⟨r,o,fun _ hp => h _ (by simpa using hp)⟩

theorem general_image (S : Finset Plane) (gp : InGeneralPosition (S : Set Plane))
    (e : Plane ≃ Plane) (k : ℝ) (hk : k≠0)
    (scale : ∀ x y, dist (e x) (e y)=k*dist x y) :
    InGeneralPosition (S.image e : Set Plane) := by
  classical
  constructor
  · intro a ha b hb c hc hab hbc hac
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    have old := triple_sphere (gp.1 hx hy hz (fun h => hab (congrArg e h))
      (fun h => hbc (congrArg e h)) (fun h => hac (congrArg e h)))
    apply affineIndependent_iff_not_collinear_set.mp
    apply Cospherical.affineIndependent_of_ne _ hab hac hbc
    obtain ⟨o,r,h⟩ := old
    refine ⟨e o,k*r,?_⟩
    intro p hp
    rcases hp with (rfl|rfl|hp)
    · rw [scale,h x (by simp)]
    · rw [scale,h y (by simp)]
    · rw [Set.mem_singleton_iff.mp hp,scale,h z (by simp)]
  · intro A sub h4 cir
    let B : Set Plane := e ⁻¹' A
    have eq : e '' B=A := e.surjective.image_preimage A
    have hc : B.ncard=4 := by
      rw [← eq,Set.ncard_image_of_injective _ e.injective] at h4
      exact h4
    have bsub : B ⊆ (S : Set Plane) := by
      intro x hx
      obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp (sub hx)
      simpa [e.injective ey] using hy
    apply gp.2 B bsub hc
    obtain ⟨o,r,rr⟩ := cir
    refine ⟨e.symm o,r/k,?_⟩
    intro x hx
    apply (eq_div_iff hk).mpr
    have v := scale x (e.symm o)
    rw [e.apply_symm_apply,rr _ hx] at v
    linarith only [v,mul_comm k (dist x (e.symm o))]

private theorem coord_line (j : Fin 2) :
    Collinear ℝ {x : Plane | x j=0} := by
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  fin_cases j
  · refine ⟨0,xy 0 1,?_⟩
    intro x hx
    refine ⟨x 1,?_⟩
    ext i
    fin_cases i
    · change x 0=x 1*0+0
      simpa using hx
    · change x 1=x 1*1+0
      ring
  · refine ⟨0,xy 1 0,?_⟩
    intro x hx
    refine ⟨x 0,?_⟩
    ext i
    fin_cases i
    · change x 0=x 0*1+0
      ring
    · change x 1=x 0*0+0
      simpa using hx

private theorem axis_cap (S : Finset Plane) (gp : NonTrilinear (S:Set Plane)) (j : Fin 2) :
    (S.filter (fun p => p j=0)).card≤2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp h
  have A := Finset.mem_filter.mp ha
  have B := Finset.mem_filter.mp hb
  have C := Finset.mem_filter.mp hc
  apply gp A.1 B.1 C.1 hab hbc hac
  apply (coord_line j).subset
  simp [Set.insert_subset_iff,A.2,B.2,C.2]

theorem pencil_set (S : Finset Plane) (tri : NonTrilinear (S:Set Plane)) (size : 25≤S.card)
    (u v : ℝ) (nonzero : u*v≠0 ∨ u^2-v^2-1≠0)
    (onP : ∀ p∈S, (p 0)*(p 1)*(u^2-v^2-1)=u*v*((p 0)^2-(p 1)^2-1)) :
    ∃ Y ⊆ S, Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  by_cases uv : u*v=0
  · have coef := nonzero.resolve_left (not_not.mpr uv)
    have sub : S ⊆ S.filter (fun p => p 0=0) ∪ S.filter (fun p => p 1=0) := by
      intro p hp
      have id := onP p hp
      rw [uv,zero_mul] at id
      rcases mul_eq_zero.mp ((mul_eq_zero.mp id).resolve_right coef) with a | b
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,a⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,b⟩)
    have card := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have c₀:=axis_cap S tri 0
    have c₁:=axis_cap S tri 1
    omega
  · let w : ℂ := ⟨-(u^2-v^2-1)/2,u*v⟩
    have hw : w≠0 := fun h => uv (congrArg Complex.im h)
    apply five_on_quadratic S 0 w (u*v) hw uv size
    intro p hp
    have hv := onP p hp
    simp only [sub_zero,pow_two,Complex.mul_im,Complex.mul_re,Complex.orthonormalBasisOneI_repr_symm_apply]
    change (-(u^2-v^2-1)/2)*(_*_+_*_)+(u*v)*(_*_-_*_)=_
    simp [Complex.add_re, Complex.add_im]
    linarith only [hv]

end RectangularCircumradii
#print axioms RectangularCircumradii.pencil_set
