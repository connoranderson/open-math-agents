import FourthParamCheck
open List
namespace AssocFourth.Nine
open AssocFourth.Small
def path5 (b w f : ℕ) :=
  min (if b=0 then f else 2*f) (min ((9:ℕ).choose 2-(9-1+b)-w-f) (25-9-w))

def check (b w f j : ℕ) : Bool := decide <|
  let a:=9-1+b
  let e:ℤ:=(w:ℤ)-b+j
  let x:=third 9 a e
  let y:=fourth 9 a b w e
  let q:=fifth 9 a b w 0 e-6*(b:ℤ)+5*f+14*path5 b w f
  let z:=opt x y 4 (-6*(b:ℤ)) (5*(f:ℤ))
  2*x*(2*q+4*z)<(2*y+z)^2

def admissible (b w : ℕ) : Bool := decide (9≤w+b+2 ∧ 9+b≤w+4)
def table := (range 5).all fun b=>
  (range (min (9-2+3*b) ((9:ℕ).choose 2-(9-1+b))+1)).all fun w=>
    (if admissible b w then (range (AssocThird.Small.pathCap 9 b w+1)).all (fun f=>
      (range (w+1)).all (check b w f)) else true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3800000 in
private theorem enumerated : table=true := by decide +kernel

theorem strict (b w f p : ℕ) (e z s3n s4n s5n : ℤ)
    (hb : 2*b≤8) (hw : w≤7+3*b) (lw : 9≤w+b+2) (lb : 9+b≤w+4)
    (endpoints : p+f+w+(8+b)≤(9:ℕ).choose 2) (odd : 4*(9+w+p)≤100)
    (quad : f≤AssocThird.Small.pathCap 9 b w) (path : p≤2*f) (chain : b=0 → p≤f)
    (elo : (w:ℤ)-b≤e) (ehi : e≤2*(w:ℤ)-b) (zlo : -6*(b:ℤ)≤z) (zhi : z≤5*(f:ℤ))
    (nonneg : 0 ≤ s3n) (eq3 : s3n=third 9 (8+b) e) (eq4 : s4n=fourth 9 (8+b) b w e+z)
    (upper : s5n≤fifth 9 (8+b) b w 0 e-6*(b:ℤ)+5*f+14*p+4*z) : s3n*s5n<s4n^2 := by
  let j:=(e-w+b).toNat
  have castj : (j:ℤ)=e-w+b := Int.toNat_of_nonneg (by omega)
  have all:=enumerated;unfold table at all;rw [all_eq_true] at all
  have byW:=all b (mem_range.mpr (by omega))
  rw [all_eq_true] at byW
  have safe:=byW w (mem_range.mpr (by omega))
  have adm : admissible b w=true:=by simp [admissible,lw,lb]
  rw [if_pos adm,all_eq_true] at safe
  have row:=safe f (mem_range.mpr (by omega))
  rw [all_eq_true] at row
  have h:=row j (mem_range.mpr (by omega))
  have ee : (w:ℤ)-b+j=e:=by omega
  unfold check at h;simp only [decide_eq_true_eq,ee] at h
  have cap : p≤path5 b w f := by unfold path5;split <;> omega
  have bound : s5n≤fifth 9 (8+b) b w 0 e-6*(b:ℤ)+5*f+14*path5 b w f+4*z := by omega
  have strict:=quadratic _ _ _ _ _ _ z zlo zhi h
  exact (mul_le_mul_of_nonneg_left bound nonneg).trans_lt (by simpa only [eq3,eq4] using strict)
end AssocFourth.Nine
#print axioms AssocFourth.Nine.strict
