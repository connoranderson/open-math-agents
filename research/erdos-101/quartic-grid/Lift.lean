import Lower

namespace Erdos101Quartic
open Finset

private abbrev QuadMod (W : ℕ) := ZMod W × ZMod W × ZMod W × ZMod W
private abbrev Digits (k : ℕ) := Fin k × Fin k × Fin k × Fin k

private def enc {W k : ℕ} (b : ℕ) (i : Fin k) (r : ZMod W) := (b*k+i.val)*W+r.val
private theorem enc_cast {W k : ℕ} [NeZero W] (b : ℕ) (i : Fin k) (r : ZMod W) :
    ((enc b i r : ℕ) : ZMod W)=r := by simp [enc]
private theorem enc_inj {W k : ℕ} [NeZero W] {b : ℕ} {i j : Fin k} {r s : ZMod W}
    (e : enc b i r=enc b j s) : r=s ∧ i=j := by
  have h := congrArg (fun x : ℕ => (x : ZMod W)) e
  simp only [enc_cast] at h
  subst s
  unfold enc at e
  have eq := Nat.eq_of_mul_eq_mul_right (NeZero.pos W) (Nat.add_right_cancel e)
  exact ⟨rfl,Fin.ext (Nat.add_left_cancel eq)⟩

private theorem enc_box {W k : ℕ} [NeZero W] (b : ℕ) (i : Fin k) (r : ZMod W) :
    b*k*W≤enc b i r ∧ enc b i r<(b+1)*k*W := by
  unfold enc
  constructor
  · have le := Nat.mul_le_mul_right W (Nat.le_add_right (b*k) i.val)
    omega
  · calc
      _ < (b*k+i.val)*W+W := Nat.add_lt_add_left r.val_lt _
      _ = (b*k+i.val+1)*W := by ring
      _ ≤ _ := Nat.mul_le_mul_right W (by rw [Nat.add_mul]; have := i.isLt; omega)

private def liftQuad {W k : ℕ} (r : QuadMod W) (i : Digits k) : Quad :=
  ⟨enc 0 i.1 r.1,enc 1 i.2.1 r.2.1,enc 2 i.2.2.1 r.2.2.1,enc 3 i.2.2.2 r.2.2.2⟩

private theorem lift_inj {W k : ℕ} [NeZero W] {r s : QuadMod W} {i j : Digits k}
    (e : liftQuad r i=liftQuad s j) : r=s ∧ i=j := by
  obtain ⟨hr1,hi1⟩ := enc_inj (congrArg Quad.a e)
  obtain ⟨hr2,hi2⟩ := enc_inj (congrArg Quad.b e)
  obtain ⟨hr3,hi3⟩ := enc_inj (congrArg Quad.c e)
  obtain ⟨hr4,hi4⟩ := enc_inj (congrArg Quad.d e)
  exact ⟨Prod.ext hr1 (Prod.ext hr2 (Prod.ext hr3 hr4)),Prod.ext hi1 (Prod.ext hi2 (Prod.ext hi3 hi4))⟩

private theorem lift_box {W k : ℕ} [NeZero W] (r : QuadMod W) (i : Digits k) :
    (liftQuad r i).ordered ∧ (liftQuad r i).d<4*k*W := by
  have a := enc_box 0 i.1 r.1
  have b := enc_box 1 i.2.1 r.2.1
  have c := enc_box 2 i.2.2.1 r.2.2.1
  have d := enc_box 3 i.2.2.2 r.2.2.2
  exact ⟨⟨a.2.trans_le b.1,b.2.trans_le c.1,c.2.trans_le d.1⟩,d.2⟩

/-- Lift each residue pattern independently to one point in each of four
successive blocks. Distinct patterns and digit choices give distinct quadruples. -/
theorem lift_family {W k : ℕ} [NeZero W] (R : Finset (ZMod W × ZMod W × ZMod W × ZMod W))
    (good : ∀ r∈R, r.1+r.2.1+r.2.2.1+r.2.2.2=0 ∧
      r.1^2+r.2.1^2+r.2.2.1^2+r.2.2.2^2= -4) :
    ∃ U : Finset Quad, U.card=R.card*k^4 ∧
      ∀ q∈U, q.ordered ∧ q.d<4*k*W ∧ (q.sum : ZMod W)=0 ∧ (q.squares : ZMod W)= -4 := by
  classical
  let f (v : {r // r∈R} × Digits k) := liftQuad v.1.val v.2
  have inj : Function.Injective f := by
    intro a b e
    obtain ⟨hr,hi⟩ := lift_inj e
    exact Prod.ext (Subtype.ext hr) hi
  refine ⟨univ.image f,?_,?_⟩
  · rw [card_image_of_injective _ inj]
    simp [Digits,pow_succ,mul_assoc]
  · intro q hq
    obtain ⟨⟨r,i⟩,_,rfl⟩ := mem_image.mp hq
    obtain ⟨ord,bd⟩ := lift_box r.val i
    obtain ⟨s,t⟩ := good r.val r.property
    refine ⟨ord,bd,?_,?_⟩
    · simpa [f,Quad.sum,liftQuad,enc_cast] using s
    · simpa [f,Quad.squares,liftQuad,enc_cast] using t

end Erdos101Quartic

#print axioms Erdos101Quartic.lift_family
