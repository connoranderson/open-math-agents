import Lower
import Growth

namespace Erdos101Quartic
open Finset

abbrev Line := ℝ×ℝ

noncomputable def hits (A B C D : ℝ) (X : Finset ℕ) (l : Line) : Finset ℕ :=
  X.filter (fun x => polynomial4 A B C D x=l.1*x+l.2)

private theorem pin_strict {q : Quad} (h : q.ordered) : StrictMono q.pin := by
  obtain ⟨ab,bc,cd⟩ := h
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> simp [Quad.pin] <;> assumption

private theorem same_pins {q r : Quad} (h : q.ordered) (k : r.ordered)
    (e : Set.range q.pin=Set.range r.pin) : q=r := by
  have f := ((pin_strict h).range_inj (pin_strict k)).mp e
  exact Quad.ext (congrFun f 0) (congrFun f 1) (congrFun f 2) (congrFun f 3)

private theorem points_pin (q : Quad) {x : ℝ} (hx : x∈({(q.a:ℝ),(q.b:ℝ),(q.c:ℝ),(q.d:ℝ)} : Finset ℝ)) :
    ∃ i : Fin 4, x=(q.pin i:ℝ) := by
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

private theorem roots_realized (q : Quad) (x : ℝ) :
    polynomial4 (-(q.sum:ℝ)) (q.cross:ℝ) 0 0 x=((q.third:ℝ)*x-(q.fourth:ℝ)) ↔
    x=q.a ∨ x=q.b ∨ x=q.c ∨ x=q.d := by
  have h : polynomial4 (-(q.sum:ℝ)) (q.cross:ℝ) 0 0 x-((q.third:ℝ)*x-(q.fourth:ℝ))=
      (x-q.a)*(x-q.b)*(x-q.c)*(x-q.d) := by
    dsimp [polynomial4,Quad.sum,Quad.cross,Quad.third,Quad.fourth]; push_cast; ring
  rw [← sub_eq_zero,h]
  simp only [mul_eq_zero,sub_eq_zero]
  tauto

/-- The upper bound counts actual distinct affine lines, each containing at
least four sampled points. Vertical lines contain at most one graph point. -/
theorem rich_lines_upper (A B C D : ℝ) (X : Finset ℕ) (H : ℕ) (L : Finset Line)
    (box : ∀ x∈X, x≤H) (rich : ∀ l∈L, 4≤(hits A B C D X l).card) :
    4*L.card≤X.card*divisorMax (H^2) := by
  classical
  have choose4 (l : {l // l∈L}) : ∃ t⊆hits A B C D X l, t.card=4 := exists_subset_card_eq (rich _ l.property)
  choose t sub ht using choose4
  let q (l : {l // l∈L}) := sortQuad (t l)
  have covered (l : {l // l∈L}) (i : Fin 4) : (q l).pin i∈hits A B C D X l := by
    apply sub l
    rw [show (q l).pin i=(t l).orderEmbOfFin (ht l) i from sorted_pin _ _ _]
    exact (t l).orderEmbOfFin_mem _ _
  have point (l : {l // l∈L}) (i : Fin 4) := (mem_filter.mp (covered l i)).2
  have inj : Function.Injective q := by
    intro l m e
    -- The two incidences determine both line coefficients.
    have same (i : Fin 4) : l.val.1*(q l).pin i+l.val.2=m.val.1*(q l).pin i+m.val.2 := by
      rw [← point l i,e,point m i]
    have eq : ((q l).pin 0 : ℝ)≠(q l).pin 1 := by
      exact_mod_cast (pin_strict (sorted_order _ (ht l)) (by decide : (0:Fin 4)<1)).ne
    have mul : (l.val.1-m.val.1)*(((q l).pin 0:ℝ)-(q l).pin 1)=0 := by
      linear_combination (same 0)-(same 1)
    have slope := sub_eq_zero.mp ((mul_eq_zero.mp mul).resolve_right (sub_ne_zero.mpr eq))
    have off := same 0
    rw [slope] at off
    exact Subtype.ext (Prod.ext slope (by linarith))
  let Q := (univ : Finset {l // l∈L}).image q
  have valid (v : Quad) (hv : v∈Q) : v.ordered ∧ (∀ i, v.pin i∈X) ∧ v.onQuarticLine A B C D := by
    obtain ⟨l,_,rfl⟩ := mem_image.mp hv
    refine ⟨sorted_order _ (ht l),fun i => (mem_filter.mp (covered l i)).1,l.val.1,l.val.2,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := points_pin _ hx
    exact point l i
  simpa [Q,card_image_of_injective _ inj] using quartic_box_lines A B C D X H Q box valid

def realizedLine (q : Quad) : Line := (q.third,-(q.fourth:ℝ))

private theorem realized_hits {q : Quad} {A B : ℝ} {X : Finset ℕ}
    (h : q.ordered) (inside : ∀ i, q.pin i∈X) (valid : q.onQuarticLine A B 0 0) :
    hits A B 0 0 X (realizedLine q)=(univ : Finset (Fin 4)).image q.pin := by
  obtain ⟨s,t,onL⟩ := valid
  obtain ⟨ab,bc,cd⟩ := h
  have e := quartic_moments A B 0 0 s t (q.a:ℝ) q.b q.c q.d
    (by exact_mod_cast ab) (by exact_mod_cast bc) (by exact_mod_cast cd) onL
  have eA : A= -(q.sum:ℝ) := by
    have a : (q.sum:ℝ)= -A := by simpa [Quad.sum] using e.1
    linarith
  have eB : B=(q.cross:ℝ) := by simpa [Quad.cross] using e.2.symm
  rw [eA,eB]
  ext n
  change (n∈X.filter (fun x : ℕ => polynomial4 (-(q.sum:ℝ)) (q.cross:ℝ) 0 0 x=(q.third:ℝ)*x+ -(q.fourth:ℝ))) ↔ _
  simp only [mem_filter,← sub_eq_add_neg,roots_realized,Nat.cast_inj,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨_,e|e|e|e⟩
    · exact ⟨0,e.symm⟩
    · exact ⟨1,e.symm⟩
    · exact ⟨2,e.symm⟩
    · exact ⟨3,e.symm⟩
  · rintro ⟨i,rfl⟩
    refine ⟨inside i,?_⟩
    fin_cases i <;> simp [Quad.pin]

theorem lines_of_quads {A B : ℝ} {X : Finset ℕ} (Q : Finset Quad)
    (valid : ∀ q∈Q, q.ordered ∧ (∀ i : Fin 4, q.pin i∈X) ∧ q.onQuarticLine A B 0 0) :
    ∃ L : Finset Line, L.card=Q.card ∧ ∀ l∈L, (hits A B 0 0 X l).card=4 := by
  classical
  have eqn {q : Quad} (hq : q∈Q) := realized_hits (valid q hq).1 (valid q hq).2.1 (valid q hq).2.2
  have inj : Set.InjOn realizedLine (Q : Set Quad) := by
    intro q hq r hr e
    have same := (eqn hq).symm.trans ((congrArg (hits A B 0 0 X) e).trans (eqn hr))
    apply same_pins (valid q hq).1 (valid r hr).1
    simpa using congrArg (fun v : Finset ℕ => (v : Set ℕ)) same
  refine ⟨Q.image realizedLine,card_image_of_injOn inj,?_⟩
  intro l hl
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hl
  rw [eqn hq,card_image_of_injective _ (pin_strict (valid q hq).1).injective]
  decide

theorem rich_lines_grid_lower (n : ℕ) : ∃ (A B : ℝ) (L : Finset Line),
    (n.choose 4)/((4*n+1)*(6*n^2+1))≤L.card ∧ ∀ l∈L, (hits A B 0 0 (range n) l).card=4 := by
  obtain ⟨A,B,Q,hq,h⟩ := grid_lower n
  obtain ⟨L,e,valid⟩ := lines_of_quads Q h
  exact ⟨A,B,L,e ▸ hq,valid⟩

end Erdos101Quartic

#print axioms Erdos101Quartic.rich_lines_upper
#print axioms Erdos101Quartic.rich_lines_grid_lower
