import FourthShellSmall
import FiniteDualStats
open List
namespace AssocFourth.Small

def atOffset (d b w f corr j : ℕ) : Bool := decide <|
  let a:=d-1+b
  let e : ℤ := (w:ℤ)-b+j
  let s3:=third d a e
  let s4:=fourth d a b w e
  let s5:=fifth d a b w 0 e+corr
  let k : ℤ := d-4
  let z:=opt s3 s4 k (-6*(b:ℤ)) (5*(f:ℤ))
  2*s3*(2*s5+k*z)<(2*s4+z)^2

def safe (d b w f corr : ℕ) := (range (w+1)).all (atOffset d b w f corr)

theorem strict_of_safe (d a b w f corr : ℕ) (e z s₃ s₄ s₅ : ℤ)
    (check : safe d b w f corr=true) (ha : a=d-1+b)
    (elo : (w:ℤ)-b≤e) (ehi : e≤2*(w:ℤ)-b)
    (zlo : -6*(b:ℤ)≤z) (zhi : z≤5*(f:ℤ)) (nonneg : 0 ≤ s₃)
    (eq3 : s₃=third d a e) (eq4 : s₄=fourth d a b w e+z)
    (bound5 : s₅≤fifth d a b w 0 e+corr+((d:ℤ)-4)*z) : s₃*s₅<s₄^2 := by
  let j:=(e-w+b).toNat
  have castj : (j:ℤ)=e-w+b := Int.toNat_of_nonneg (by omega)
  have exactE : (w:ℤ)-b+j=e := by omega
  have h := all_eq_true.mp check j (mem_range.mpr (by omega))
  unfold atOffset at h
  simp only [←ha,exactE,decide_eq_true_eq] at h
  have strict := quadratic _ _ _ _ _ _ z zlo zhi h
  exact (mul_le_mul_of_nonneg_left bound5 nonneg).trans_lt (by simpa only [eq3,eq4] using strict)

def budget (d b w : ℕ) := min (32*AssocThird.Small.pathCap d b w) (32*(d.choose 2-(d-1+b)-w)/3)
def dimBound (d : ℕ) := (range ((d-1)/2+1)).all fun b=>
  (range (min (d-2+3*b) (d.choose 2-(d-1+b))+1)).all fun w=>
    safe d b w (AssocThird.Small.pathCap d b w) (budget d b w)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem eleven : dimBound 11=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem twelve : dimBound 12=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem thirteen : dimBound 13=true := by decide +kernel

theorem safe_medium {d b w : ℕ} (hd : 11≤d) (hi : d≤13) (hb : 2*b≤d-1)
    (hw : w ≤ min (d-2+3*b) (d.choose 2-(d-1+b))) :
    safe d b w (AssocThird.Small.pathCap d b w) (budget d b w)=true := by
  have h : dimBound d=true := by
    interval_cases d
    · exact eleven
    · exact twelve
    · exact thirteen
  have row := all_eq_true.mp h b (mem_range.mpr (by omega))
  exact all_eq_true.mp row w (mem_range.mpr (by omega))

def codeOK (c : AssocTreeCode.Code) : Prop :=
  let p:=c.parameters
  safe p.d p.b p.W p.F (4*p.F+14*p.P)=true
instance (c) : Decidable (codeOK c) := by unfold codeOK;infer_instance

end AssocFourth.Small
#print axioms AssocFourth.Small.safe_medium
