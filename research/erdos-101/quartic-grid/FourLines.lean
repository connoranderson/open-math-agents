import Triples
import Moments

namespace Erdos101Quartic
open Finset

@[ext] structure Quad where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def Quad.ordered (q : Quad) : Prop := q.a<q.b ∧ q.b<q.c ∧ q.c<q.d
def Quad.sum (q : Quad) := q.a+q.b+q.c+q.d
def Quad.squares (q : Quad) := q.a^2+q.b^2+q.c^2+q.d^2
def Quad.cross (q : Quad) := q.a*q.b+q.a*q.c+q.a*q.d+q.b*q.c+q.b*q.d+q.c*q.d
def Quad.pin (q : Quad) : Fin 4 → ℕ := ![q.a,q.b,q.c,q.d]
def Quad.drop (q : Quad) : Fin 4 → Triple :=
  ![⟨q.b,q.c,q.d⟩,⟨q.a,q.c,q.d⟩,⟨q.a,q.b,q.d⟩,⟨q.a,q.b,q.c⟩]

private theorem drop_facts {q : Quad} (i : Fin 4) (ord : q.ordered) :
    let t := q.drop i
    t.x<t.y ∧ t.y<t.z ∧ t.z≤q.d ∧ q.pin i+t.sum=q.sum ∧ (q.pin i)^2+t.squares=q.squares := by
  obtain ⟨ab,bc,cd⟩ := ord
  fin_cases i <;> simp [Quad.pin,Quad.drop,Quad.sum,Quad.squares,Triple.sum,Triple.squares] <;> omega

private theorem drop_recover {q r : Quad} {i j : Fin 4} (h : q.ordered) (k : r.ordered)
    (pin : q.pin i=r.pin j) (drop : q.drop i=r.drop j) : (q,i)=(r,j) := by
  obtain ⟨ab,bc,cd⟩ := h; obtain ⟨ef,fg,gh⟩ := k
  have ex := congrArg Triple.x drop; have ey := congrArg Triple.y drop; have ez := congrArg Triple.z drop
  fin_cases i <;> fin_cases j <;> simp [Quad.pin,Quad.drop] at pin ex ey ez <;>
    (first | exact False.elim (by omega) | exact Prod.ext (Quad.ext (by omega) (by omega) (by omega) (by omega)) rfl)

def Quad.onQuarticLine (A B C D : ℝ) (q : Quad) : Prop := ∃ s t : ℝ,
  ∀ x∈({(q.a:ℝ),(q.b:ℝ),(q.c:ℝ),(q.d:ℝ)} : Finset ℝ), polynomial4 A B C D x=s*x+t

private theorem shape {A B C D : ℝ} {q : Quad} (ord : q.ordered) (onL : q.onQuarticLine A B C D) :
    (q.sum:ℝ)= -A ∧ (q.cross:ℝ)=B := by
  obtain ⟨s,t,line⟩ := onL
  obtain ⟨ab,bc,cd⟩ := ord
  simpa [Quad.sum,Quad.cross] using quartic_moments A B C D s t (q.a:ℝ) q.b q.c q.d
    (by exact_mod_cast ab) (by exact_mod_cast bc) (by exact_mod_cast cd) line

private theorem square_id (q : Quad) : q.sum^2=q.squares+2*q.cross := by
  dsimp [Quad.sum,Quad.squares,Quad.cross]; ring

/-- Four times the number of different collinear quadruples on a quartic
sampled at n integer positions in [0,H] is at most n times the largest
divisor count of an integer through H². -/
theorem quartic_box_lines (A B C D : ℝ) (X : Finset ℕ) (H : ℕ) (Q : Finset Quad)
    (inBox : ∀ x∈X, x≤H)
    (valid : ∀ q∈Q, q.ordered ∧ (∀ i : Fin 4, q.pin i∈X) ∧ q.onQuarticLine A B C D) :
    4*Q.card≤X.card*divisorMax (H^2) := by
  classical
  by_cases empty : Q=∅
  · simp [empty]
  obtain ⟨q0,h0⟩ := nonempty_iff_ne_empty.mpr empty
  have base := shape (valid q0 h0).1 (valid q0 h0).2.2
  have shared {q : Quad} (hq : q∈Q) : q.sum=q0.sum ∧ q.squares=q0.squares := by
    have e := shape (valid q hq).1 (valid q hq).2.2
    have s : q.sum=q0.sum := by exact_mod_cast e.1.trans base.1.symm
    have c : q.cross=q0.cross := by exact_mod_cast e.2.trans base.2.symm
    have id := square_id q
    rw [s,c] at id
    exact ⟨s,by have := square_id q0; omega⟩
  let U := Q ×ˢ (univ : Finset (Fin 4))
  let pin (v : Quad×Fin 4) := v.1.pin v.2
  let drop (v : Quad×Fin 4) := v.1.drop v.2
  have maps : (U : Set (Quad×Fin 4)).MapsTo pin X := fun v hv => (valid v.1 (mem_product.mp hv).1).2.1 v.2
  have fiber (x : ℕ) : (U.filter fun v => pin v=x).card≤divisorMax (H^2) := by
    let F := U.filter fun v => pin v=x
    have inj : Set.InjOn drop (F : Set (Quad×Fin 4)) := by
      intro u hu v hv eq
      obtain ⟨hu,hp⟩ := mem_filter.mp hu
      obtain ⟨hv,hp'⟩ := mem_filter.mp hv
      exact drop_recover (valid _ (mem_product.mp hu).1).1 (valid _ (mem_product.mp hv).1).1 (hp.trans hp'.symm) eq
    have bound := triple_count (S:=q0.sum-x) (Q:=q0.squares-x^2) (H:=H) (F.image drop) (by
      intro v hv
      obtain ⟨⟨q,i⟩,hu,rfl⟩ := mem_image.mp hv
      obtain ⟨hpair,hp⟩ := mem_filter.mp hu
      have hq := (mem_product.mp hpair).1
      obtain ⟨ho,place,_⟩ := valid q hq
      obtain ⟨lt1,lt2,le,su,sq⟩ := drop_facts i ho
      have endin : q.d∈X := by simpa [Quad.pin] using place 3
      obtain ⟨hs,hz⟩ := shared hq
      change q.pin i=x at hp
      change (q.drop i).x<(q.drop i).y ∧ (q.drop i).y<(q.drop i).z ∧ _ ∧ _ ∧ _
      rw [hp,hs] at su
      rw [hp,hz] at sq
      exact ⟨lt1,lt2,le.trans (inBox _ endin),show (q.drop i).sum=q0.sum-x by omega,show (q.drop i).squares=q0.squares-x^2 by omega⟩)
    rw [card_image_of_injOn inj] at bound
    exact bound
  calc
    4*Q.card = U.card := by simp [U,Nat.mul_comm]
    _ = ∑ x∈X, (U.filter fun v => pin v=x).card := card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _x∈X, divisorMax (H^2) := sum_le_sum (fun x _ => fiber x)
    _ = _ := by simp

end Erdos101Quartic

#print axioms Erdos101Quartic.quartic_box_lines
