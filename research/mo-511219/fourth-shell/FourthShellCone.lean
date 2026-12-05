import ThirdShellScalar

/-! Arithmetic in the fourth-shell estimate. Writing t=E+b and
z=Z+6b leaves an affine lower bound for the strict gap. Its two endpoint
values are positive-coefficient polynomials on the admissible degree cone. -/
open AssocThird
namespace AssocFourth

def c5 (x : ℚ) := x*(x-1)*(x-2)*(x-3)*(x-4)/120
def cap (d b : ℚ) := d-2+3*b
def adj (d b : ℚ) := d-1+b
def T (d b : ℚ) := c3 d+(d-2)*adj d b-b
def L (d b : ℚ) := c4 d+c2 (d-2)*adj d b+c2 (adj d b)-(d-4)*b-9*b
def U (d b : ℚ) := c5 d+c3 (d-2)*adj d b-c2 (d-3)*b+
  (d-4)*(c2 (adj d b)-9*b)-(adj d b-2)*b+21*b+(d-3)*b
def K (d b : ℚ) := c2 (d-3)+adj d b-2-(d-3)
def coefT (d b : ℚ) := 2*(d-4)*L d b-T d b*K d b-U d b
def coefZ (d b : ℚ) := 2*L d b-(d-4)*T d b
def coefW (d b : ℚ) := coefZ d b-66*T d b
def low (d b : ℚ) := L d b^2-T d b*U d b+coefW d b*cap d b+coefZ d b*(6*b+10*cap d b)
def high (d b : ℚ) := low d b+2*cap d b*coefT d b

def certificate (d b : ℚ) : Prop :=
  0<T d b ∧ 0< -coefZ d b ∧ 0<(d-4)^2-K d b-54 ∧ 0<low d b ∧ 0<high d b

set_option maxHeartbeats 2000000 in
private theorem certificate0 (u : ℚ) (hu : 0≤u) : certificate (16+u) 0 := by
  unfold certificate high low coefW coefZ coefT K U L T adj cap c2 c3 c4 c5
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

set_option maxHeartbeats 2000000 in
private theorem certificate1 (u : ℚ) (hu : 0≤u) : certificate (16+u) 1 := by
  unfold certificate high low coefW coefZ coefT K U L T adj cap c2 c3 c4 c5
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

set_option maxHeartbeats 2000000 in
private theorem certificate2 (u : ℚ) (hu : 0≤u) : certificate (16+u) 2 := by
  unfold certificate high low coefW coefZ coefT K U L T adj cap c2 c3 c4 c5
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

set_option maxHeartbeats 2000000 in
private theorem certificate3 (u : ℚ) (hu : 0≤u) : certificate (16+u) 3 := by
  unfold certificate high low coefW coefZ coefT K U L T adj cap c2 c3 c4 c5
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

set_option maxHeartbeats 2000000 in
private theorem certificate4 (u : ℚ) (hu : 0≤u) : certificate (16+u) 4 := by
  unfold certificate high low coefW coefZ coefT K U L T adj cap c2 c3 c4 c5
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

set_option maxHeartbeats 2000000 in
private theorem certificate5 (u : ℚ) (hu : 0≤u) : certificate (16+u) 5 := by
  unfold certificate high low coefW coefZ coefT K U L T adj cap c2 c3 c4 c5
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

set_option maxHeartbeats 2000000 in
private theorem certificate6 (u : ℚ) (hu : 0≤u) : certificate (16+u) 6 := by
  unfold certificate high low coefW coefZ coefT K U L T adj cap c2 c3 c4 c5
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

set_option maxHeartbeats 2000000 in
private theorem certificate7 (u : ℚ) (hu : 0≤u) : certificate (16+u) 7 := by
  unfold certificate high low coefW coefZ coefT K U L T adj cap c2 c3 c4 c5
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

set_option maxHeartbeats 2000000 in
private theorem certificate8 (u v : ℚ) (hu : 0≤u) (hv : 0≤v) : certificate (17+u+2*v) (8+v) := by
  unfold certificate high low coefW coefZ coefT K U L T adj cap c2 c3 c4 c5
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

theorem degree_certificate (d b : ℕ) (hd : 16≤d) (hb : 2*b+1≤d) : certificate d b := by
  by_cases small : b≤7
  · let u : ℚ := d-16
    have hu : 0≤u := sub_nonneg.mpr (by exact_mod_cast hd)
    have eq : 16+u=(d:ℚ) := by dsimp [u]; ring
    interval_cases b
    · simpa only [eq,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using certificate0 u hu
    · simpa only [eq,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using certificate1 u hu
    · simpa only [eq,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using certificate2 u hu
    · simpa only [eq,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using certificate3 u hu
    · simpa only [eq,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using certificate4 u hu
    · simpa only [eq,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using certificate5 u hu
    · simpa only [eq,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using certificate6 u hu
    · simpa only [eq,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using certificate7 u hu
  · let u : ℚ := d-2*(b:ℚ)-1
    let v : ℚ := b-8
    have hu : 0≤u := by
      have h : 2*(b:ℚ)+1≤d := by exact_mod_cast hb
      dsimp [u]; linarith
    have hv : 0≤v := sub_nonneg.mpr (by exact_mod_cast (show 8≤b by omega))
    have ed : 17+u+2*v=(d:ℚ) := by dsimp [u,v];ring
    have eb : 8+v=(b:ℚ) := by dsimp [v];ring
    simpa only [ed,eb] using certificate8 u v hu hv

end AssocFourth
#print axioms AssocFourth.degree_certificate
