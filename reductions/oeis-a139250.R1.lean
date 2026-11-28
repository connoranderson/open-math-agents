import OMAStatements.S_oeis_a139250

namespace OMA.S_oeis_a139250
open Finset

private theorem central_arm {i : ℕ} {b : Box} (h : b ∈ centralLayer i) : (fun z : Box => ∃ i : ℕ, (width z = 2^i ∧ (height z = 1 ∨ height z = 2)) ∨
    (height z = 2^i ∧ (width z = 1 ∨ width z = 2))) b := by
  simp only [centralLayer, mem_insert, mem_singleton] at h
  have hc : (2:ℤ)^i = ((2^i : ℕ) : ℤ) := by norm_cast
  have hp : 0 < (2:ℤ)^i := by positivity
  rcases h with rfl | rfl | rfl | rfl <;> refine ⟨i, ?_⟩ <;> simp only [width, height, hc] <;> omega

private theorem hidden_arm {i : ℕ} {b : Box} (h : b ∈ hiddenLayer i) : (fun z : Box => ∃ i : ℕ, (width z = 2^i ∧ (height z = 1 ∨ height z = 2)) ∨
    (height z = 2^i ∧ (width z = 1 ∨ width z = 2))) b := by
  simp only [hiddenLayer, mem_insert, mem_singleton] at h
  have hc : (2:ℤ)^i = ((2^i : ℕ) : ℤ) := by norm_cast
  have hp : 0 < (2:ℤ)^i := by positivity
  rcases h with rfl | rfl | rfl | rfl <;> refine ⟨i, ?_⟩ <;> simp only [width, height, hc] <;> omega

private theorem arm_place {b : Box} (h : (fun z : Box => ∃ i : ℕ, (width z = 2^i ∧ (height z = 1 ∨ height z = 2)) ∨
    (height z = 2^i ∧ (width z = 1 ∨ width z = 2))) b) (u v w : Bool) (p : Pt) :
    (fun z : Box => ∃ i : ℕ, (width z = 2^i ∧ (height z = 1 ∨ height z = 2)) ∨
    (height z = 2^i ∧ (width z = 1 ∨ width z = 2))) (place u v w p b) := by
  rcases h with ⟨i,hi⟩
  refine ⟨i,?_⟩
  cases u <;> cases v <;> cases w <;> simp [place, width, height] at * <;> omega

private theorem arm_shape_bounds {b : Box} (h : (fun z : Box => ∃ i : ℕ, (width z = 2^i ∧ (height z = 1 ∨ height z = 2)) ∨
    (height z = 2^i ∧ (width z = 1 ∨ width z = 2))) b) :
    (∃ u : ℕ, width b = 2^u) ∧ (∃ v : ℕ, height b = 2^v) ∧
    (∃ w : ℕ, width b * height b = 2^w) ∧ (width b ≤ 2 ∨ height b ≤ 2) := by
  rcases h with ⟨i,⟨hw, hh | hh⟩ | ⟨hh, hw | hw⟩⟩
  · exact ⟨⟨i,hw⟩, ⟨0,by simpa using hh⟩, ⟨i,by simp [hw,hh]⟩, Or.inr (by omega)⟩
  · exact ⟨⟨i,hw⟩, ⟨1,by simpa using hh⟩, ⟨i+1,by simp [hw,hh,pow_succ]⟩, Or.inr (by omega)⟩
  · exact ⟨⟨0,by simpa using hw⟩, ⟨i,hh⟩, ⟨i,by simp [hw,hh]⟩, Or.inl (by omega)⟩
  · exact ⟨⟨1,by simpa using hw⟩, ⟨i,hh⟩, ⟨i+1,by simp [hw,hh,pow_succ']⟩, Or.inl (by omega)⟩

/-- Every rectangular face covered by the proposed cross decomposition satisfies all four size bounds. -/
theorem shape_of_decomposition {k : ℕ} {groups : Finset (Finset Box)} (hg : CrossDecomposition k groups)
    {b : Box} (hb : face (2^k) b) :
    (∃ u : ℕ, width b = 2^u) ∧ (∃ v : ℕ, height b = 2^v) ∧
    (∃ w : ℕ, width b * height b = 2^w) ∧ (width b ≤ 2 ∨ height b ≤ 2) := by
  obtain ⟨g,hg',hbg⟩ := (hg.2.1 b).mp hb
  obtain ⟨s,_,_,hcenter | hhidden⟩ := hg.2.2.2 g hg'
  · rw [hcenter.1] at hbg
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hbg
    exact arm_shape_bounds (central_arm hi)
  · obtain ⟨u,v,w,p,rfl⟩ := hhidden
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hbg
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hc
    exact arm_shape_bounds (arm_place (hidden_arm hi) u v w p)

end OMA.S_oeis_a139250

namespace OMA.R_oeis_a139250_R1

open OMA.S_oeis_a139250

/-- The cross decomposition at the powers of two. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ groups : Finset (Finset Box), CrossDecomposition k groups ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ k-1 →
      (groups.filter fun g => g.card = 4*(k-m)).card = 4^(m-1)) ∧
    groups.card = (4^(k-1)-1)/3

/-- Rectangular faces persist for one step of the exposed-endpoint evolution. -/
def H2 : Prop := ∀ n : ℕ, ∀ b : Box, face n b → face (n+1) b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a139250.main := by
  intro hdyad hstep
  refine ⟨?_, hdyad⟩
  intro n b hb
  have hp : ∀ m : ℕ, n ≤ m → face m b := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact hb
    | succ i _ ih => exact hstep i b ih
  obtain ⟨groups,hgroups,_⟩ := hdyad (n+2) (by omega)
  apply shape_of_decomposition hgroups
  apply hp
  have ht := Nat.lt_two_pow_self (n := n+2)
  omega

end OMA.R_oeis_a139250_R1
