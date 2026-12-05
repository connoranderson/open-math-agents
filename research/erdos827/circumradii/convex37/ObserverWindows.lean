import HullWindows

open Finset
namespace ConvexRainbow

/-- A long window starting at t contains every short window starting in [t,t+d]. -/
theorem window_exclusion (M d : ℕ) (A S : Finset ℕ)
    (left : A ⊆ range M) (right : S ⊆ range (M+d))
    (forbidden : ∀t∈A, ∀j∈S, t≤j → j≤t+d → False)
    (nonempty : A.Nonempty) : S.card + A.card ≤ M := by
  classical
  let a := A.max' nonempty
  have am : a ∈ A := A.max'_mem nonempty
  have ab : a < M := mem_range.mp (left am)
  let B := Ioc a (a+d)
  have cd : B.card=d := by simp [B]
  have disAB : Disjoint A B := disjoint_left.mpr (by
    intro x hx bx
    have := A.le_max' x hx
    have := (mem_Ioc.mp bx).1
    omega)
  have disSA : Disjoint S (A∪B) := disjoint_left.mpr (by
    intro j hj h
    rcases mem_union.mp h with hA|hB
    · exact forbidden j hA j hj le_rfl (by omega)
    · obtain ⟨lo,hi⟩:=mem_Ioc.mp hB
      exact forbidden a am j hj lo.le hi)
  have sub : S ∪ (A ∪ B) ⊆ range (M+d) := by
    intro x hx
    rcases mem_union.mp hx with xs|h
    · exact right xs
    rcases mem_union.mp h with xa|xb
    · have := mem_range.mp (left xa)
      exact mem_range.mpr (by omega)
    · have := (mem_Ioc.mp xb).2
      exact mem_range.mpr (by omega)
  have count := card_le_card sub
  rw [card_union_of_disjoint disSA,card_union_of_disjoint disAB,cd,card_range] at count
  omega

/-- Short obtuse and long acute windows measured from one vertex of a convex polygon. -/
theorem observer (M d k : ℕ) (hk : k=M+1)
    (g : ℕ→ℝ) (pos : ∀i,0≤g i)
    (total : ∑i∈range (M+d+k-1),g i≤Real.pi)
    (A S : Finset ℕ) (left : A ⊆ range M) (right : S ⊆ range (M+d))
    (acute : ∀t∈A, ∑i∈Ico t (t+k+d),g i < Real.pi/2)
    (obtuse : ∀j∈S, Real.pi/2 < ∑i∈Ico j (j+k),g i) :
    S.card + A.card ≤ k := by
  by_cases nonempty : A.Nonempty
  · have f (t : ℕ) (ht : t∈A) (j : ℕ) (hj : j∈S) (l : t≤j) (h : j≤t+d) : False := by
      have incl : Ico j (j+k) ⊆ Ico t (t+k+d) := by
        intro i hi
        obtain ⟨a,b⟩ := mem_Ico.mp hi
        exact mem_Ico.mpr ⟨by omega,by omega⟩
      have cmp := sum_le_sum_of_subset_of_nonneg (f:=g) incl (fun i _ _=>pos i)
      linarith [acute t ht,obtuse j hj]
    have := window_exclusion M d A S left right f nonempty
    omega
  · have eq := not_nonempty_iff_eq_empty.mp nonempty
    rw [eq,card_empty,add_zero]
    exact HullWindows.hull_bound g pos total S (by
      intro j hj
      have := mem_range.mp (right hj)
      exact ⟨by omega,obtuse j hj⟩)

/-- With chord endpoints (-a,0),(a,0), the circumcentre has ordinate h.
The dot product of the two rays from the third site is x²+y²-a². -/
theorem halfplane_sign {a x y h : ℝ} (y0 : y≠0)
    (circle : x^2+(y-h)^2=a^2+h^2) :
    0<h ↔ (0<y ∧ 0<x^2+y^2-a^2) ∨ (y<0 ∧ x^2+y^2-a^2<0) := by
  have eq : x^2+y^2-a^2=2*y*h := by nlinarith [circle]
  rw [eq]
  rcases lt_or_gt_of_ne y0 with neg|pos
  · simp only [not_lt_of_ge neg.le,neg,true_and,false_and,false_or]
    constructor
    · intro posh
      exact mul_neg_of_neg_of_pos (by linarith) posh
    · intro prod
      by_contra! nonpos
      have := mul_nonneg_of_nonpos_of_nonpos (show 2*y≤0 by linarith) nonpos
      linarith
  · simp only [pos,not_lt_of_ge pos.le,true_and,false_and,or_false]
    exact (mul_pos_iff_of_pos_left (by linarith : 0<2*y)).symm

theorem opposite_centers {a h j : ℝ} (eq : a^2+h^2=a^2+j^2) (distinct : h≠j) :
    (0<h ∧ j<0) ∨ (0<j ∧ h<0) := by
  have product : (h-j)*(h+j)=0 := by nlinarith [eq]
  have plus := (mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr distinct)
  rcases lt_or_gt_of_ne distinct with smaller|larger
  · right; constructor <;> linarith
  · left; constructor <;> linarith

end ConvexRainbow
#print axioms ConvexRainbow.observer
#print axioms ConvexRainbow.halfplane_sign
#print axioms ConvexRainbow.opposite_centers
