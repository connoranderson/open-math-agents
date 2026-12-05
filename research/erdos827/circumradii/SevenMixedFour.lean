import SevenMixedRecurrence
import SevenMixedTriple
/-! Definitions for the seven-parameter comparison. -/

open Finset
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]

abbrev Floor4 (α : Type*) [DecidableEq α] (d a p n b : ℕ) :=
  Floor α ![d,a,p,n] b

theorem floor4_step (d a p n b r0 r1 r2 r3 rh : ℕ)
    (size : 5≤d+a+p+n)
    (D : 0<d → Floor4 α (d-1) a p n r0)
    (A : 0<a → Floor4 α d (a-1) p n r1)
    (P : 0<p → Floor4 α d a (p-1) n r2)
    (N : 0<n → Floor4 α d a p (n-1) r3)
    (H : 0<d → Floor4 α (d-1) (a+1) p n rh)
    (cert : (d+a+p+n-5)*(b-1)<d*r0+a*r1+p*r2+n*r3 ∨
      (2*d+a+p+n-5)*(b-1)<2*d*rh+a*r1+p*r2+n*r3) :
    Floor4 α d a p n b := by
  let q : Fin 4 → ℕ := ![d,a,p,n]
  let lo : Fin 4 → ℕ := ![r0,r1,r2,r3]
  change Floor α q b
  apply floor_step (lo:=lo) (half:=rh)
  · simpa [q,Fin.sum_univ_four,Nat.add_assoc] using size
  · intro j hj
    fin_cases j
    · convert D hj using 2 <;> first | rfl | (funext i; fin_cases i <;> simp [dec,q])
    · convert A hj using 2 <;> first | rfl | (funext i; fin_cases i <;> simp [dec,q])
    · convert P hj using 2 <;> first | rfl | (funext i; fin_cases i <;> simp [dec,q])
    · convert N hj using 2 <;> first | rfl | (funext i; fin_cases i <;> simp [dec,q])
  · intro h
    convert H h using 2; funext i; fin_cases i <;> simp [demote,q]
  · intro r l1 l2
    simp [q,lo,Fin.sum_univ_four,Nat.add_assoc] at l1 l2
    by_contra! bad
    have rle : r≤b-1 := by omega
    rcases cert with h|h
    · have mono := Nat.mul_le_mul_left (d+a+p+n-5) rle
      simp only [Nat.add_assoc] at mono h
      omega
    · have mono := Nat.mul_le_mul_left (2*d+a+p+n-5) rle
      have eq : 2*d+a+p+n=d+(a+(p+(n+d))) := by omega
      have eq2 : 2*d*rh = d*(2*rh) := by ring
      rw [eq] at mono h
      rw [eq2] at h
      omega

theorem floor4_base (d a p n : ℕ)
    (ok : d+a+p+n=8 ∨ d+a+p+n=7 ∧ SafeCounts p n) :
    Floor4 α d a p n (2^(5-(a+p+n))) := by
  apply floor_base
  simpa [Fin.sum_univ_four,Nat.add_assoc] using ok

theorem floor4_special23 : Floor4 α 3 0 2 3 6 :=
  floor_special ![3,0,2,3] 3 (by decide) (by decide) rfl rfl (Or.inr (Or.inr ⟨by decide,by decide⟩))
theorem floor4_special32 : Floor4 α 3 0 3 2 6 :=
  floor_special ![3,0,3,2] 2 (by decide) (by decide) rfl rfl (Or.inr (Or.inr ⟨by decide,by decide⟩))
end SharpHyperbola.Mixed
