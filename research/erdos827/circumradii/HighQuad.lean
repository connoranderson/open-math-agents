import SevenDefs

/-! Strict comparison of triangle values when every four distinct squared parameters
have product larger than one. -/
namespace RectangularCircumradii

def HighQuad {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ a b c d, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d → 1<x a*x b*x c*x d

theorem highQuad_comp {m n : ℕ} {x : Fin n → ℝ} (qh : HighQuad x) {v : Fin m → Fin n}
    (iv : Function.Injective v) : HighQuad (x ∘ v) :=
  fun a b c d ab ac ad bc bd cd => qh (v a) (v b) (v c) (v d)
    (iv.ne ab) (iv.ne ac) (iv.ne ad) (iv.ne bc) (iv.ne bd) (iv.ne cd)

theorem high_move {a b c d : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (across : 1<a*b*c*d) (cd : c<d) : F a b c < F a b d := by
  have factor : F a b d-F a b c = (d-c)*(a*b+1)*(a*b*c*d-1)/(a*b*c*d) := by
    unfold F h
    field_simp
    <;> ring
  have pos : 0 < F a b d-F a b c := by
    rw [factor]
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr cd) (by positivity)) (sub_pos.mpr across)) (by positivity)
  linarith

theorem high_change {n : ℕ} {x : Fin n → ℝ} (pos : ∀ i,0<x i) (hi : HighQuad x)
    (ord : StrictMono x) {a b c d : Fin n} (ab : a≠b) (ac : a≠c) (ad : a≠d)
    (bc : b≠c) (bd : b≠d) (cd : c≤d) :
    F (x a) (x b) (x c) ≤ F (x a) (x b) (x d) ∧
      (c<d → F (x a) (x b) (x c) < F (x a) (x b) (x d)) := by
  have strict (lt : c<d) := high_move (pos a) (pos b) (pos c) (pos d)
    (hi a b c d ab ac ad bc bd lt.ne) (ord lt)
  refine ⟨?_,strict⟩
  rcases cd.eq_or_lt with rfl|l
  · rfl
  · exact (strict l).le

theorem high_coordinate {n : ℕ} {x : Fin n → ℝ} (pos : ∀ i,0<x i) (hi : HighQuad x)
    (ord : StrictMono x) {a b c d e f : Fin n} (ab : a<b) (bc : b<c) (de : d<e) (ef : e<f)
    (ad : a≤d) (be_ : b≤e) (cf : c≤f) (one : a<d ∨ b<e ∨ c<f) :
    F (x a) (x b) (x c) < F (x d) (x e) (x f) := by
  have z := high_change pos hi ord ab.ne (ab.trans bc).ne (by omega : a≠f)
    bc.ne (by omega : b≠f) cf
  have y' := high_change pos hi ord (by omega : a≠f) ab.ne (by omega : a≠e)
    (by omega : f≠b) ef.ne.symm be_
  have y : F (x a) (x b) (x f) ≤ F (x a) (x e) (x f) ∧
      (b<e → F (x a) (x b) (x f) < F (x a) (x e) (x f)) := by
    simpa only [F, mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using y'
  have w' := high_change pos hi ord ef.ne (by omega : e≠a) de.ne.symm
    (by omega : f≠a) (by omega : f≠d) ad
  have w : F (x a) (x e) (x f) ≤ F (x d) (x e) (x f) ∧
      (a<d → F (x a) (x e) (x f) < F (x d) (x e) (x f)) := by
    simpa only [F, mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using w'
  rcases one with l|l|l
  · exact (z.1.trans y.1).trans_lt (w.2 l)
  · exact (z.1.trans_lt (y.2 l)).trans_le w.1
  · exact ((z.2 l).trans_le y.1).trans_le w.1

end RectangularCircumradii
