import Lean

/-! # Executable verifier for finite Egyptian fraction certificates -/
namespace EgyptianCertificate

def allowed (p : Nat) : Bool :=
  [1,121,169,289,361,529].contains (p%840) &&
  [1,2,3,4,5,6,9].contains (p%11) && [1,2,3,4,5,7,9,10,12].contains (p%13)

def witness (p w : Nat) : Nat × Nat × Nat :=
  let d := (w/2)%64
  let u := w/128
  let x := (p+d)/4
  let m := p*x
  (x,(m+u)/d,(m+m*m/u)/d)

def valid (p w : Nat) : Bool :=
  if w%2=0 then
    let q := w/2
    decide (p=1 ∨ (1<q ∧ q<p ∧ q ∣ p) ∨ (q%4=3 ∧ (q ∣ p+4 ∨ q ∣ 4*p+1)))
  else
    let (x,y,z) := witness p w
    decide (1 ≤ x ∧ x<y ∧ y<z ∧ 4*x*y*z = p*(x*y+x*z+y*z))

abbrev radix : Nat := 2^64

def check (k : Nat) (len : Nat) (code : Nat) : Bool :=
  match len with
  | 0 => true
  | len+1 =>
    let p := 120*k+1
    if allowed p then valid p (code%radix) && check (k+1) len (code/radix)
    else check (k+1) len code

def Confirmed (k len : Nat) : Prop :=
  ∀ i, k ≤ i → i < k+len → allowed (120*i+1) = true → ∃ w, valid (120*i+1) w = true

theorem sound (k len code : Nat) (h : check k len code = true) : Confirmed k len := by
  induction len generalizing k code with
  | zero => intro i h₁ h₂; omega
  | succ n ih =>
    simp only [check] at h
    intro i h₁ h₂ hf
    split at h
    · obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
      by_cases he : k=i
      · subst i; exact ⟨_,ha⟩
      · exact ih _ _ hb i (by omega) (by omega) hf
    · rename_i hfalse
      have hne : k ≠ i := by rintro rfl; exact hfalse hf
      exact ih _ _ h i (by omega) (by omega) hf

theorem join {a m n : Nat} (h : Confirmed a m) (h' : Confirmed (a+m) n) : Confirmed a (m+n) := by
  intro i h₁ h₂ hf
  by_cases hi : i<a+m
  · exact h i h₁ hi hf
  · exact h' i (by omega) (by omega) hf

end EgyptianCertificate
