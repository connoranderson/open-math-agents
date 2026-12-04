import Mathlib
import CoreCheck

/-! # A kernel-replayable verifier for the Erdős–Straus reduction's finite residual sieve -/
namespace EgyptianCertificate

def Filters (p : ℕ) : Prop := p.Prime ∧ allowed p = true ∧
  (∀ q : ℕ, q ∣ p+4 → q%4 ≠ 3) ∧ (∀ q : ℕ, q ∣ 4*p+1 → q%4 ≠ 3)

def Solved (p : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4/(p:ℚ)) = 1/x+1/y+1/z

theorem rational_identity {p x y z : ℕ} (hp : p ≠ 0) (hx : 1 ≤ x) (hy : x < y) (hz : y < z)
    (he : 4*x*y*z=p*(x*y+x*z+y*z)) : (4/(p:ℚ))=1/x+1/y+1/z := by
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp
  have hx' : (x:ℚ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  have hy' : (y:ℚ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by omega)
  have hz' : (z:ℚ) ≠ 0 := by exact_mod_cast (show z ≠ 0 by omega)
  have eqn : 4*(x:ℚ)*y*z=p*(x*y+x*z+y*z) := by exact_mod_cast he
  field_simp [hp', hx', hy', hz']
  linarith only [eqn]

theorem valid_sound {p w : ℕ} (h : valid p w = true) (hf : Filters p) : Solved p := by
  obtain ⟨hp,_,hfirst,hsecond⟩ := hf
  unfold valid at h
  split at h
  · have hb := of_decide_eq_true h
    rcases hb with h | ⟨hq,hlt,hd⟩ | ⟨hr,hd|hd⟩
    · exact (hp.ne_one h).elim
    · rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
    · exact (hfirst _ hd hr).elim
    · exact (hsecond _ hd hr).elim
  · rcases hval : witness p w with ⟨x,y,z⟩
    rw [hval] at h
    obtain ⟨hx,hy,hz,he⟩ := of_decide_eq_true h
    refine ⟨x,y,z,hx,hy,hz,?_⟩
    exact rational_identity hp.ne_zero hx hy hz he

theorem solved_of_confirmed {k len i : ℕ} (h : Confirmed k len) (hl : k ≤ i) (hr : i < k+len)
    (hf : Filters (120*i+1)) : Solved (120*i+1) :=
  let ⟨_,hw⟩ := h i hl hr hf.2.1
  valid_sound hw hf

end EgyptianCertificate
#print axioms EgyptianCertificate.solved_of_confirmed
