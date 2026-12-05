import Erdos827Bound.Magnitude

open MagnitudeCounting
namespace HyperbolaQuartets

/-- Four times the allowed fractional packing bound for forbidden quartets on
s singleton representatives. No forbidden quartet exists when s is less than four. -/
def allowance (s : ℕ) := if 4≤ s then s.choose 3 else 0

def minimum (m r : ℕ) := 16*m.choose 4+8*r*m.choose 3

theorem expansions (s d : ℕ) :
    ways s d 0=1 ∧ ways s d 1=s+2*d ∧
    ways s d 2=s.choose 2+2*d*s+4*d.choose 2 ∧
    ways s d 3=s.choose 3+2*d*s.choose 2+4*d.choose 2*s+8*d.choose 3 ∧
    ways s d 4=s.choose 4+2*d*s.choose 3+4*d.choose 2*s.choose 2+
       8*d.choose 3*s+16*d.choose 4 := by
  induction d with
  | zero => simp [ways]
  | succ d ih =>
    obtain ⟨h0,h1,h2,h3,h4⟩:=ih
    simp only [ways,h0,h1,h2,h3,h4,Nat.choose_succ_succ,Nat.choose_one_right]
    exact ⟨trivial,by ring,by ring,by ring,by ring⟩

theorem pair_singletons (s d : ℕ) : ways (s+2) d 4=ways s (d+1) 4+ways s d 2 := by
  rw [(expansions ..).2.2.2.2,(expansions ..).2.2.2.2,(expansions ..).2.2.1]
  simp only [Nat.choose_succ_succ,Nat.choose_one_right,Nat.choose_zero_right]
  ring

theorem allowance_step (s : ℕ) : allowance (s+2)≤allowance s+4*s.choose 2 := by
  by_cases small : s<4
  · interval_cases s <;> decide
  · obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show 4≤ s by omega)
    simp [allowance,Nat.add_comm 4 t,Nat.choose_succ_succ,Nat.choose_one_right]
    omega

theorem packed_count (k r d : ℕ) (hr : r≤1) :
    4*minimum (d+k) r + allowance (2*k+r) ≤ 4*ways (2*k+r) d 4 := by
  induction k generalizing d with
  | zero =>
    rw [(expansions ..).2.2.2.2]
    interval_cases r
    · norm_num [minimum,allowance,Nat.choose]
    · norm_num [minimum,allowance,Nat.choose]
      omega
  | succ k ih =>
    let s:=2*k+r
    have step:=allowance_step s
    have extra : s.choose 2 ≤ ways s d 2 := by rw [(expansions ..).2.2.1];omega
    have prev:=ih (d+1)
    change 4*minimum (d+(k+1)) r+allowance (2*(k+1)+r) ≤ 4*ways (2*(k+1)+r) d 4
    rw [show 2*(k+1)+r=s+2 by dsimp [s];omega,pair_singletons,
      show d+(k+1)=d+1+k by omega]
    change 4*minimum (d+1+k) r+allowance s ≤ 4*ways s (d+1) 4 at prev
    omega

theorem attainment (m r : ℕ) (hr : r≤1) : ways r m 4=minimum m r := by
  rw [(expansions ..).2.2.2.2]
  interval_cases r
  · norm_num [minimum,Nat.choose]
  · norm_num [minimum,Nat.choose]
    ring

#print axioms packed_count
#print axioms attainment
end HyperbolaQuartets
