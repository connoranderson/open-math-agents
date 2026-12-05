import NineBase
import EightResult
import SignedHomogeneous

/-! Signed products required by general position on the hyperbola. -/
namespace RectangularCircumradii.Signed.GPEight

set_option maxRecDepth 15000
set_option synthInstance.maxSize 10000
set_option maxHeartbeats 0

noncomputable def mirror (x : Fin 8 → ℝ) (i : Nat) : ℝ :=
  x (Fin.ofNat 8 i) * x (Fin.ofNat 8 (7-i))

def Exceptional (x : Fin 8 → ℝ) : Prop :=
  (mirror x 0=1 ∧ mirror x 1=1 ∧ mirror x 3=1) ∨
  (mirror x 0=1 ∧ mirror x 2=1 ∧ mirror x 3=1) ∨
  (mirror x 1=1 ∧ mirror x 2=1 ∧ mirror x 3=1)

theorem three_units {a b c : ℝ} (ha : 0<a) (hb : 0<b)
    (ab : a*b=1) (ac : a*c=1) (bc : b*c=1) : a=1 ∧ b=1 ∧ c=1 := by
  have e : b=c := mul_left_cancel₀ ha.ne' (ab.trans ac.symm)
  subst c
  have sq : b^2=(1:ℝ)^2 := by nlinarith
  have one : b=1 := (sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_right (by linarith)
  subst b
  simpa using ab

structure Model where
  x : Fin 8 → ℝ
  hp : ∀ i, 0 < x i
  ord : StrictMono x
  no : ¬ Exceptional x
  bad : ¬ ∃ f : Fin 5 → Fin 8, Function.Injective f ∧ FiveGood (x ∘ f)

noncomputable def Model.v (m : Model) (k : Nat) : ℝ :=
  F (m.x (Fin.ofNat 8 (k/64))) (m.x (Fin.ofNat 8 (k/8))) (m.x (Fin.ofNat 8 k))

noncomputable def Model.q (m : Model) (k : Nat) : ℝ :=
  m.x (Fin.ofNat 8 (k/512)) * m.x (Fin.ofNat 8 (k/64)) *
    m.x (Fin.ofNat 8 (k/8)) * m.x (Fin.ofNat 8 k)

def Model.outer (m : Model) (k : Nat) : Prop :=
  m.x (Fin.ofNat 8 (k/64)) * m.x (Fin.ofNat 8 (k/8)) <
  m.x (Fin.ofNat 8 (k/512)) * m.x (Fin.ofNat 8 k)


open Eight in
theorem circuit {a b c : ℝ} (ab : a*b = -1) (ac : a*c = -1) (bc : b*c = -1) : False := by
  have prod : (a*b*c)^2 = (a*b)*(a*c)*(b*c) := by ring
  rw [ab,ac,bc] at prod
  nlinarith [sq_nonneg (a*b*c)]

private theorem quartets_eight (s : Finset (Fin 8)) (hs : s.card=4) :
    s={0,1,2,3} ∨
    s={0,1,2,4} ∨
    s={0,1,2,5} ∨
    s={0,1,2,6} ∨
    s={0,1,2,7} ∨
    s={0,1,3,4} ∨
    s={0,1,3,5} ∨
    s={0,1,3,6} ∨
    s={0,1,3,7} ∨
    s={0,1,4,5} ∨
    s={0,1,4,6} ∨
    s={0,1,4,7} ∨
    s={0,1,5,6} ∨
    s={0,1,5,7} ∨
    s={0,1,6,7} ∨
    s={0,2,3,4} ∨
    s={0,2,3,5} ∨
    s={0,2,3,6} ∨
    s={0,2,3,7} ∨
    s={0,2,4,5} ∨
    s={0,2,4,6} ∨
    s={0,2,4,7} ∨
    s={0,2,5,6} ∨
    s={0,2,5,7} ∨
    s={0,2,6,7} ∨
    s={0,3,4,5} ∨
    s={0,3,4,6} ∨
    s={0,3,4,7} ∨
    s={0,3,5,6} ∨
    s={0,3,5,7} ∨
    s={0,3,6,7} ∨
    s={0,4,5,6} ∨
    s={0,4,5,7} ∨
    s={0,4,6,7} ∨
    s={0,5,6,7} ∨
    s={1,2,3,4} ∨
    s={1,2,3,5} ∨
    s={1,2,3,6} ∨
    s={1,2,3,7} ∨
    s={1,2,4,5} ∨
    s={1,2,4,6} ∨
    s={1,2,4,7} ∨
    s={1,2,5,6} ∨
    s={1,2,5,7} ∨
    s={1,2,6,7} ∨
    s={1,3,4,5} ∨
    s={1,3,4,6} ∨
    s={1,3,4,7} ∨
    s={1,3,5,6} ∨
    s={1,3,5,7} ∨
    s={1,3,6,7} ∨
    s={1,4,5,6} ∨
    s={1,4,5,7} ∨
    s={1,4,6,7} ∨
    s={1,5,6,7} ∨
    s={2,3,4,5} ∨
    s={2,3,4,6} ∨
    s={2,3,4,7} ∨
    s={2,3,5,6} ∨
    s={2,3,5,7} ∨
    s={2,3,6,7} ∨
    s={2,4,5,6} ∨
    s={2,4,5,7} ∨
    s={2,4,6,7} ∨
    s={2,5,6,7} ∨
    s={3,4,5,6} ∨
    s={3,4,5,7} ∨
    s={3,4,6,7} ∨
    s={3,5,6,7} ∨
    s={4,5,6,7} := by decide +revert

theorem unit_required (m : Model)
    (h0 : m.x 0 * m.x 1 * m.x 2 * m.x 3 ≠ 1)
    (h1 : m.x 0 * m.x 1 * m.x 2 * m.x 4 ≠ 1)
    (h2 : m.x 0 * m.x 1 * m.x 2 * m.x 5 ≠ 1)
    (h3 : m.x 0 * m.x 1 * m.x 2 * m.x 6 ≠ 1)
    (h4 : m.x 0 * m.x 1 * m.x 2 * m.x 7 ≠ 1)
    (h5 : m.x 0 * m.x 1 * m.x 3 * m.x 4 ≠ 1)
    (h6 : m.x 0 * m.x 1 * m.x 3 * m.x 5 ≠ 1)
    (h7 : m.x 0 * m.x 1 * m.x 3 * m.x 6 ≠ 1)
    (h8 : m.x 0 * m.x 1 * m.x 3 * m.x 7 ≠ 1)
    (h9 : m.x 0 * m.x 1 * m.x 4 * m.x 5 ≠ 1)
    (h10 : m.x 0 * m.x 1 * m.x 4 * m.x 6 ≠ 1)
    (h11 : m.x 0 * m.x 1 * m.x 4 * m.x 7 ≠ 1)
    (h12 : m.x 0 * m.x 1 * m.x 5 * m.x 6 ≠ 1)
    (h13 : m.x 0 * m.x 1 * m.x 5 * m.x 7 ≠ 1)
    (h14 : m.x 0 * m.x 1 * m.x 6 * m.x 7 ≠ 1)
    (h15 : m.x 0 * m.x 2 * m.x 3 * m.x 4 ≠ 1)
    (h16 : m.x 0 * m.x 2 * m.x 3 * m.x 5 ≠ 1)
    (h17 : m.x 0 * m.x 2 * m.x 3 * m.x 6 ≠ 1)
    (h18 : m.x 0 * m.x 2 * m.x 3 * m.x 7 ≠ 1)
    (h19 : m.x 0 * m.x 2 * m.x 4 * m.x 5 ≠ 1)
    (h20 : m.x 0 * m.x 2 * m.x 4 * m.x 6 ≠ 1)
    (h21 : m.x 0 * m.x 2 * m.x 4 * m.x 7 ≠ 1)
    (h22 : m.x 0 * m.x 2 * m.x 5 * m.x 6 ≠ 1)
    (h23 : m.x 0 * m.x 2 * m.x 5 * m.x 7 ≠ 1)
    (h24 : m.x 0 * m.x 2 * m.x 6 * m.x 7 ≠ 1)
    (h25 : m.x 0 * m.x 3 * m.x 4 * m.x 5 ≠ 1)
    (h26 : m.x 0 * m.x 3 * m.x 4 * m.x 6 ≠ 1)
    (h27 : m.x 0 * m.x 3 * m.x 4 * m.x 7 ≠ 1)
    (h28 : m.x 0 * m.x 3 * m.x 5 * m.x 6 ≠ 1)
    (h29 : m.x 0 * m.x 3 * m.x 5 * m.x 7 ≠ 1)
    (h30 : m.x 0 * m.x 3 * m.x 6 * m.x 7 ≠ 1)
    (h31 : m.x 0 * m.x 4 * m.x 5 * m.x 6 ≠ 1)
    (h32 : m.x 0 * m.x 4 * m.x 5 * m.x 7 ≠ 1)
    (h33 : m.x 0 * m.x 4 * m.x 6 * m.x 7 ≠ 1)
    (h34 : m.x 0 * m.x 5 * m.x 6 * m.x 7 ≠ 1)
    (h35 : m.x 1 * m.x 2 * m.x 3 * m.x 4 ≠ 1)
    (h36 : m.x 1 * m.x 2 * m.x 3 * m.x 5 ≠ 1)
    (h37 : m.x 1 * m.x 2 * m.x 3 * m.x 6 ≠ 1)
    (h38 : m.x 1 * m.x 2 * m.x 3 * m.x 7 ≠ 1)
    (h39 : m.x 1 * m.x 2 * m.x 4 * m.x 5 ≠ 1)
    (h40 : m.x 1 * m.x 2 * m.x 4 * m.x 6 ≠ 1)
    (h41 : m.x 1 * m.x 2 * m.x 4 * m.x 7 ≠ 1)
    (h42 : m.x 1 * m.x 2 * m.x 5 * m.x 6 ≠ 1)
    (h43 : m.x 1 * m.x 2 * m.x 5 * m.x 7 ≠ 1)
    (h44 : m.x 1 * m.x 2 * m.x 6 * m.x 7 ≠ 1)
    (h45 : m.x 1 * m.x 3 * m.x 4 * m.x 5 ≠ 1)
    (h46 : m.x 1 * m.x 3 * m.x 4 * m.x 6 ≠ 1)
    (h47 : m.x 1 * m.x 3 * m.x 4 * m.x 7 ≠ 1)
    (h48 : m.x 1 * m.x 3 * m.x 5 * m.x 6 ≠ 1)
    (h49 : m.x 1 * m.x 3 * m.x 5 * m.x 7 ≠ 1)
    (h50 : m.x 1 * m.x 3 * m.x 6 * m.x 7 ≠ 1)
    (h51 : m.x 1 * m.x 4 * m.x 5 * m.x 6 ≠ 1)
    (h52 : m.x 1 * m.x 4 * m.x 5 * m.x 7 ≠ 1)
    (h53 : m.x 1 * m.x 4 * m.x 6 * m.x 7 ≠ 1)
    (h54 : m.x 1 * m.x 5 * m.x 6 * m.x 7 ≠ 1)
    (h55 : m.x 2 * m.x 3 * m.x 4 * m.x 5 ≠ 1)
    (h56 : m.x 2 * m.x 3 * m.x 4 * m.x 6 ≠ 1)
    (h57 : m.x 2 * m.x 3 * m.x 4 * m.x 7 ≠ 1)
    (h58 : m.x 2 * m.x 3 * m.x 5 * m.x 6 ≠ 1)
    (h59 : m.x 2 * m.x 3 * m.x 5 * m.x 7 ≠ 1)
    (h60 : m.x 2 * m.x 3 * m.x 6 * m.x 7 ≠ 1)
    (h61 : m.x 2 * m.x 4 * m.x 5 * m.x 6 ≠ 1)
    (h62 : m.x 2 * m.x 4 * m.x 5 * m.x 7 ≠ 1)
    (h63 : m.x 2 * m.x 4 * m.x 6 * m.x 7 ≠ 1)
    (h64 : m.x 2 * m.x 5 * m.x 6 * m.x 7 ≠ 1)
    (h65 : m.x 3 * m.x 4 * m.x 5 * m.x 6 ≠ 1)
    (h66 : m.x 3 * m.x 4 * m.x 5 * m.x 7 ≠ 1)
    (h67 : m.x 3 * m.x 4 * m.x 6 * m.x 7 ≠ 1)
    (h68 : m.x 3 * m.x 5 * m.x 6 * m.x 7 ≠ 1)
    (h69 : m.x 4 * m.x 5 * m.x 6 * m.x 7 ≠ 1)
    : False := by
  apply m.bad
  apply Eight.magnitude_eight m.x m.hp m.ord
  intro a b c d ab ac ad bc bd cd
  let S : Finset (Fin 8) := {a,b,c,d}
  have he : m.x a*m.x b*m.x c*m.x d=∏ i∈S,m.x i := by simp [S,ab,ac,ad,bc,bd,cd,mul_assoc]
  have hc : S.card=4 := by simp [S,ab,ac,ad,bc,bd,cd]
  rw [he]
  rcases quartets_eight S hc with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e]
  · simpa [mul_assoc] using h0
  · simpa [mul_assoc] using h1
  · simpa [mul_assoc] using h2
  · simpa [mul_assoc] using h3
  · simpa [mul_assoc] using h4
  · simpa [mul_assoc] using h5
  · simpa [mul_assoc] using h6
  · simpa [mul_assoc] using h7
  · simpa [mul_assoc] using h8
  · simpa [mul_assoc] using h9
  · simpa [mul_assoc] using h10
  · simpa [mul_assoc] using h11
  · simpa [mul_assoc] using h12
  · simpa [mul_assoc] using h13
  · simpa [mul_assoc] using h14
  · simpa [mul_assoc] using h15
  · simpa [mul_assoc] using h16
  · simpa [mul_assoc] using h17
  · simpa [mul_assoc] using h18
  · simpa [mul_assoc] using h19
  · simpa [mul_assoc] using h20
  · simpa [mul_assoc] using h21
  · simpa [mul_assoc] using h22
  · simpa [mul_assoc] using h23
  · simpa [mul_assoc] using h24
  · simpa [mul_assoc] using h25
  · simpa [mul_assoc] using h26
  · simpa [mul_assoc] using h27
  · simpa [mul_assoc] using h28
  · simpa [mul_assoc] using h29
  · simpa [mul_assoc] using h30
  · simpa [mul_assoc] using h31
  · simpa [mul_assoc] using h32
  · simpa [mul_assoc] using h33
  · simpa [mul_assoc] using h34
  · simpa [mul_assoc] using h35
  · simpa [mul_assoc] using h36
  · simpa [mul_assoc] using h37
  · simpa [mul_assoc] using h38
  · simpa [mul_assoc] using h39
  · simpa [mul_assoc] using h40
  · simpa [mul_assoc] using h41
  · simpa [mul_assoc] using h42
  · simpa [mul_assoc] using h43
  · simpa [mul_assoc] using h44
  · simpa [mul_assoc] using h45
  · simpa [mul_assoc] using h46
  · simpa [mul_assoc] using h47
  · simpa [mul_assoc] using h48
  · simpa [mul_assoc] using h49
  · simpa [mul_assoc] using h50
  · simpa [mul_assoc] using h51
  · simpa [mul_assoc] using h52
  · simpa [mul_assoc] using h53
  · simpa [mul_assoc] using h54
  · simpa [mul_assoc] using h55
  · simpa [mul_assoc] using h56
  · simpa [mul_assoc] using h57
  · simpa [mul_assoc] using h58
  · simpa [mul_assoc] using h59
  · simpa [mul_assoc] using h60
  · simpa [mul_assoc] using h61
  · simpa [mul_assoc] using h62
  · simpa [mul_assoc] using h63
  · simpa [mul_assoc] using h64
  · simpa [mul_assoc] using h65
  · simpa [mul_assoc] using h66
  · simpa [mul_assoc] using h67
  · simpa [mul_assoc] using h68
  · simpa [mul_assoc] using h69

end RectangularCircumradii.Signed.GPEight
