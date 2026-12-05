import PencilBound
import HyperbolaPencil

/-! Common-apex bounds for a fixed parallelogram with a normalized diagonal. -/
namespace RectangularCircumradii
open Erdos827 EuclideanGeometry
noncomputable def leftPt := xy (-1) 0
noncomputable def rightPt := xy 1 0

theorem xy_eta (p : Plane) : xy (p 0) (p 1)=p := by
  ext i
  fin_cases i <;> rfl

theorem left_ne_right : leftPt ≠ rightPt := by
  intro h
  have h' := congrArg (fun (p : Plane) => p 0) h
  norm_num [leftPt,rightPt,xy] at h'

private theorem off_base (X : Finset Plane) (tri : NonTrilinear (X:Set Plane))
    {d : Plane} (hl : leftPt∈X) (hr : rightPt∈X) (hd : d∈X)
    (nl : d≠leftPt) (nr : d≠rightPt) : d 1≠0 := by
  intro h
  apply tri hl hr hd left_ne_right nr.symm nl.symm
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨0,xy 1 0,?_⟩
  intro p hp
  have hy : p 1=0 := by
    rcases hp with (rfl|rfl|hp)
    · rfl
    · rfl
    · exact (Set.mem_singleton_iff.mp hp) ▸ h
  refine ⟨p 0,?_⟩
  ext i
  fin_cases i
  · change p 0=p 0*1+0; ring
  · change p 1=p 0*0+0; simpa using hy

def pencilEq (d p : Plane) : Prop :=
  (p 0)*(p 1)*((d 0)^2-(d 1)^2-1)=(d 0)*(d 1)*((p 0)^2-(p 1)^2-1)

theorem circle_to_pencil (X : Finset Plane) (gp : InGeneralPosition (X:Set Plane))
    (d a : Plane) (hl : leftPt∈X) (hr : rightPt∈X) (hd : d∈X) (ha : a∈X)
    (dl : d≠leftPt) (dr : d≠rightPt) (al : a≠leftPt) (ar : a≠rightPt) (ad : a≠d)
    (r : ℝ) (c₁ : OnCircleOfRadius {a,d,leftPt} r) (c₂ : OnCircleOfRadius {a,d,rightPt} r) :
    pencilEq d a := by
  classical
  obtain ⟨o,ho⟩ := c₁
  obtain ⟨o',ho'⟩ := c₂
  have sep : d 0≠a 0 ∨ d 1≠a 1 := by
    by_contra! hh
    exact ad (by ext j; fin_cases j; exact hh.1.symm; exact hh.2.symm)
  have id := radius_pencil (d 0) (d 1) (a 0) (a 1) r o o'
    (ho leftPt (by simp)) (by rw [xy_eta]; exact ho d (by simp))
    (by rw [xy_eta]; exact ho a (by simp)) (ho' rightPt (by simp))
    (by rw [xy_eta]; exact ho' d (by simp)) (by rw [xy_eta]; exact ho' a (by simp)) sep
  rcases id with cy | result
  · have hy := off_base X gp.1 hl hr hd dl dr
    obtain ⟨c,hc,hdc,hac⟩ := cyclic_factor hy cy
    rw [xy_eta] at hdc hac
    have bad := gp.2 ({leftPt,rightPt,d,a}:Set Plane)
      (by simp [Set.insert_subset_iff,hl,hr,hd,ha])
      (by simp [Set.ncard_insert_of_notMem, left_ne_right, dl.symm, dr.symm, al.symm, ar.symm, ad.symm])
    apply False.elim (bad ?_)
    refine ⟨c,dist rightPt c,?_⟩
    intro p hp
    rcases hp with (rfl|rfl|rfl|hp)
    · exact hc
    · rfl
    · exact hdc
    · exact (Set.mem_singleton_iff.mp hp) ▸ hac
  · exact result.symm

theorem normalized_figure (X A : Finset Plane) (d : Plane)
    (gp : InGeneralPosition (X : Set Plane)) (hA : A ⊆ X)
    (hl : leftPt∈X) (hr : rightPt∈X) (hd : d∈X) (hm : -d∈X)
    (dl : d≠leftPt) (dr : d≠rightPt)
    (four : ({leftPt,rightPt,d,-d}:Finset Plane).card=4)
    (disj : Disjoint A {leftPt,rightPt,d,-d})
    (circs : ∀ a∈A, ∃ r, OnCircleOfRadius {a,d,leftPt} r ∧ OnCircleOfRadius {a,d,rightPt} r)
    (large : 20<A.card) : ∃ Y ⊆ X, Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  let Q : Finset Plane := {leftPt,rightPt,d,-d}
  have qX : Q ⊆ X := by
    intro p hp
    simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  have sub : A ∪ Q ⊆ X := Finset.union_subset hA qX
  have tri : NonTrilinear ((A∪Q : Finset Plane):Set Plane) := fun _ ha _ hb _ hc hab hbc hac =>
    gp.1 (sub ha) (sub hb) (sub hc) hab hbc hac
  have size : 25 ≤ (A∪Q).card := by
    rw [Finset.card_union_of_disjoint disj,four]
    omega
  have nonzero : (d 0)*(d 1)≠0 ∨ (d 0)^2-(d 1)^2-1≠0 := by
    have hy := off_base X gp.1 hl hr hd dl dr
    by_cases h : d 0=0
    · right; rw [h]; nlinarith [sq_nonneg (d 1)]
    · exact .inl (mul_ne_zero h hy)
  obtain ⟨Y,hY,hcard,good⟩ := pencil_set (A∪Q) tri size (d 0) (d 1) nonzero (by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨r,l,r'⟩ := circs p h
      have ne : p∉Q := Finset.disjoint_left.mp disj h
      simp only [Q,Finset.mem_insert,Finset.mem_singleton,not_or] at ne
      exact circle_to_pencil X gp d p hl hr hd (hA h) dl dr ne.1 ne.2.1 ne.2.2.1 r l r'
    · simp only [Q,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl
      · change (-1:ℝ)*0*_=d 0*d 1*((-1)^2-0^2-1); ring
      · change (1:ℝ)*0*_=d 0*d 1*(1^2-0^2-1); ring
      · rfl
      · change (-d 0)*(-d 1)*_=d 0*d 1*((-d 0)^2-(-d 1)^2-1); ring)
  exact ⟨Y,hY.trans sub,hcard,good⟩

end RectangularCircumradii
