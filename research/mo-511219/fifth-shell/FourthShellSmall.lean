import ThirdShellSmall

/-! The two transition ranks reduce to a convex quadratic in the four-edge
correction. Its minimum over a closed interval is at the projected vertex.
All counts below are exact integers, using twice the vertex coordinate. -/
namespace AssocFourth.Small
open List

def third (d a : ℕ) (e : ℤ) : ℤ := d.choose 3+((d:ℤ)-2)*a+e
def fourth (d a b w : ℕ) (e : ℤ) : ℤ :=
  d.choose 4+((d-2).choose 2:ℤ)*a+(a.choose 2:ℤ)+((d:ℤ)-4)*e+w-3*b
def fifth (d a b w f : ℕ) (e : ℤ) : ℤ :=
  d.choose 5+((d-2).choose 3:ℤ)*a+((d-3).choose 2:ℤ)*e+
    ((d:ℤ)-4)*((a.choose 2:ℤ)-w-3*b)+((a:ℤ)-2)*e+21*b+
    ((d:ℤ)-3)*(2*(w:ℤ)-e)+32*f
def opt (s3 s4 k l h : ℤ) := min (2*h) (max (2*l) (k*s3-2*s4))

theorem quadratic (s3 s4 s5 k l h z : ℤ) (zl : l≤z) (zh : z≤h)
    (yes : 2*s3*(2*s5+k*opt s3 s4 k l h)<(2*s4+opt s3 s4 k l h)^2) :
    s3*(s5+k*z)<(s4+z)^2 := by
  let x:=opt s3 s4 k l h
  have square : (2*s4+x-k*s3)^2 ≤ (2*s4+2*z-k*s3)^2 := by
    dsimp [x,opt]
    by_cases left : k*s3-2*s4≤2*l
    · rw [max_eq_left left,min_eq_right (by omega)]
      apply pow_le_pow_left₀ (by linarith) (by linarith)
    by_cases right : 2*h≤k*s3-2*s4
    · rw [max_eq_right (by omega),min_eq_left right]
      nlinarith only [mul_nonneg (show 0≤(k*s3-2*s4-2*z)-(k*s3-2*s4-2*h) by linarith)
        (show 0≤(k*s3-2*s4-2*z)+(k*s3-2*s4-2*h) by linarith)]
    · rw [max_eq_right (by omega),min_eq_right (by omega)]
      nlinarith only [sq_nonneg (2*s4+2*z-k*s3)]
  change 2*s3*(2*s5+k*x)<(2*s4+x)^2 at yes
  nlinarith only [yes,square]

def test (d b w j : ℕ) : Bool := decide <|
  let a := AssocThird.Small.adjacent d b
  let f := AssocThird.Small.pathCap d b w
  let e : ℤ := (w:ℤ)-b+j
  let k : ℤ := d-4
  let s3 := third d a e
  let s4 := fourth d a b w e
  let s5 := fifth d a b w f e
  let z := opt s3 s4 k (-6*(b:ℤ)) (5*(f:ℤ))
  2*s3*(2*s5+k*z)<(2*s4+z)^2

def dimension (d : ℕ) := (range (((d-1)/2)+1)).all fun b =>
  (range (min (d-2+3*b) (d.choose 2-AssocThird.Small.adjacent d b)+1)).all fun w =>
    (range (w+1)).all fun j => test d b w j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fourteen : dimension 14=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fifteen : dimension 15=true := by decide +kernel

theorem strict (d a b W F : ℕ) (e z s₃ s₄ s₅ : ℤ) (hd : d=14 ∨ d=15)
    (ha : a=d-1+b) (hb : 2*b≤d-1) (hw : W≤d-2+3*b)
    (endpoints : F+a+W≤d.choose 2) (extend : F≤2*W) (chain : b=0 → F≤W)
    (subsets : F≤d.choose 4) (elo : (W:ℤ)-b≤e) (ehi : e≤2*(W:ℤ)-b)
    (zlo : -6*(b:ℤ)≤z) (zhi : z≤5*(F:ℤ)) (nonneg : 0 ≤ s₃)
    (eq3 : s₃=third d a e) (eq4 : s₄=fourth d a b W e+z)
    (bound5 : s₅≤fifth d a b W F e+((d:ℤ)-4)*z) : s₃*s₅<s₄^2 := by
  let j := (e-W+b).toNat
  have castj : (j:ℤ)=e-W+b := Int.toNat_of_nonneg (by omega)
  have dim : dimension d=true := hd.elim (fun eq=>eq ▸ fourteen) (fun eq=>eq ▸ fifteen)
  unfold dimension at dim
  rw [all_eq_true] at dim
  have row := dim b (mem_range.mpr (by omega))
  rw [all_eq_true] at row
  have eqA : AssocThird.Small.adjacent d b=a := ha.symm
  have col := row W (mem_range.mpr (by rw [eqA];omega))
  rw [all_eq_true] at col
  have h := col j (mem_range.mpr (by omega))
  have fp : F ≤ AssocThird.Small.pathCap d b W := by
    unfold AssocThird.Small.pathCap
    rw [eqA]; split <;> omega
  have z' : z≤5*(AssocThird.Small.pathCap d b W:ℤ) := by exact zhi.trans (by exact_mod_cast Nat.mul_le_mul_left 5 fp)
  have exactE : (W:ℤ)-b+j=e := by omega
  unfold test at h
  simp only [decide_eq_true_eq,eqA,exactE] at h
  have strict := quadratic _ _ _ _ _ _ z zlo z' h
  have relax : s₅ ≤ fifth d a b W (AssocThird.Small.pathCap d b W) e+((d:ℤ)-4)*z := by
    apply bound5.trans
    unfold fifth
    gcongr
  exact (mul_le_mul_of_nonneg_left relax nonneg).trans_lt (by simpa only [eq3,eq4] using strict)

end AssocFourth.Small
#print axioms AssocFourth.Small.strict
