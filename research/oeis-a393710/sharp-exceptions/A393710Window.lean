import A393710NearSquares
import OMAReductions.R_oeis_a393710_R1

namespace A393710Window

open OMA.S_oeis_a393710 A393710NearSquares

private def masks : List (ℕ × ℕ) :=
  [(3, 2), (5, 18), (7, 22), (11, 570), (13, 5658), (17, 107286),
   (19, 199410), (23, 340830), (29, 332473074), (31, 303908790),
   (37, 96068509338), (41, 1870503675702), (43, 3678700564050),
   (47, 4626135339998), (53, 5310023542746834), (59, 156326468341437114),
   (61, 1662926210933060154), (67, 61808106872519771730),
   (71, 20052041432995567486), (73, 9059857384996697084766),
   (79, 89932533647391829339958)]

private def hit (n : ℕ) : Bool :=
  masks.any fun z => z.2.testBit (n % z.1)

private def valid (n : ℕ) : Bool :=
  decide (n ≤ 20000 ∨ 100000000 < n ∨ n % 4 = 0) || hit n

private def four (s d : ℕ) : Bool :=
  decide (d % 2 = 0) ||
    (valid (s ^ 2 + d) && valid (s ^ 2 - d) &&
      valid (s ^ 2 + 2 * d) && valid (s ^ 2 - 2 * d))

private def screen (s : ℕ) : Bool :=
  (List.range (s.sqrt + 1)).all fun k =>
    decide (k = 0 ∨ s % k ≠ 0) || (four s k && four s (s / k))

private def block (q : ℕ) : Bool :=
  (List.range 100).all fun i => screen (100 * q + i)

private def decade (q : ℕ) : Bool :=
  (List.range 10).all fun i => block (10 * q + i)

private def validMask (z : ℕ × ℕ) : Bool :=
  decide (z.1 % 2 = 1 ∧ z.1 ≤ 99 ∧
    ∀ r : Fin z.1, z.2.testBit r.val = true →
      ∃ k : Fin z.1, 0 < k.val ∧ k.val ^ 2 % z.1 = r.val)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem masks_checked : masks.all validMask = true := by decide +kernel

section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private theorem decade0 : decade 0 = true := by decide +kernel
private theorem decade1 : decade 1 = true := by decide +kernel
private theorem decade2 : decade 2 = true := by decide +kernel
private theorem decade3 : decade 3 = true := by decide +kernel
private theorem decade4 : decade 4 = true := by decide +kernel
private theorem decade5 : decade 5 = true := by decide +kernel
private theorem decade6 : decade 6 = true := by decide +kernel
private theorem decade7 : decade 7 = true := by decide +kernel
private theorem decade8 : decade 8 = true := by decide +kernel
private theorem decade9 : decade 9 = true := by decide +kernel
private theorem decade10 : decade 10 = true := by decide +kernel

end

private theorem screenChecked {s : ℕ} (hs : s < 10002) : screen s = true := by
  have cover (q : Fin 11) : decade q.val = true := by
    fin_cases q
    · exact decade0
    · exact decade1
    · exact decade2
    · exact decade3
    · exact decade4
    · exact decade5
    · exact decade6
    · exact decade7
    · exact decade8
    · exact decade9
    · exact decade10
  have hd := cover ⟨s / 1000, by omega⟩
  have hb := List.all_eq_true.mp hd (s / 100 % 10) (List.mem_range.mpr (by omega))
  have hr := List.all_eq_true.mp hb (s % 100) (List.mem_range.mpr (by omega))
  convert hr using 2
  dsimp
  omega

private theorem twoOfHit {n : ℕ} (hn : 20000 < n) (h : hit n = true) : 2 ≤ a n := by
  obtain ⟨⟨p, mask⟩, hmem, hbit⟩ := List.any_eq_true.mp h
  have hmask := List.all_eq_true.mp masks_checked (p, mask) hmem
  unfold validMask at hmask
  obtain ⟨hodd, hupper, htable⟩ := of_decide_eq_true hmask
  change p % 2 = 1 at hodd
  change p ≤ 99 at hupper
  have hp : 0 < p := by omega
  obtain ⟨k, hk, he⟩ := htable ⟨n % p, Nat.mod_lt _ hp⟩ hbit
  apply twoOfShortOddModulus (s := k.val) (d := p) (Nat.odd_iff.mpr hodd)
  · intro hd
    exact (Nat.not_le_of_lt k.isLt) (Nat.le_of_dvd hk hd)
  · nlinarith [Nat.pow_le_pow_left hupper 2]
  · exact he

private theorem fourOfScreen {s d : ℕ} (hs : 0 < s) (hd : d ∣ s) (h : screen s = true) :
    four s d = true := by
  obtain ⟨e, he⟩ := hd
  have both (k : ℕ) (hk : 0 < k) (hsmall : k * k ≤ s) (hdiv : k ∣ s) :
      four s k = true ∧ four s (s / k) = true := by
    have hle : k ≤ s.sqrt := Nat.le_sqrt.mpr hsmall
    have hrow := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
    simpa [Nat.ne_of_gt hk, Nat.mod_eq_zero_of_dvd hdiv] using hrow
  have hd0 : 0 < d := by by_contra! hn; simp_all
  have he0 : 0 < e := by by_contra! hn; simp_all
  by_cases hde : d ≤ e
  · exact (both d hd0 (he ▸ Nat.mul_le_mul_left d hde) ⟨e, he⟩).1
  · have he' : s = e * d := by rwa [Nat.mul_comm]
    have hr := (both e he0 (he' ▸ Nat.mul_le_mul_left e (by omega)) ⟨d, he'⟩).2
    simpa [he, he0.ne'] using hr

private theorem validOfGap {n s d : ℕ} (hodd : Odd d) (h : four s d = true)
    (hgap : SquareGap n s d) : valid n = true := by
  have hp := Nat.odd_iff.mp hodd
  simp [four, hp] at h
  rcases hgap with e | e | e | e
  · exact e ▸ h.1.1.1
  · have e' : n = s ^ 2 - d := by omega
    exact e' ▸ h.1.1.2
  · exact e ▸ h.1.2
  · have e' : n = s ^ 2 - 2 * d := by omega
    exact e' ▸ h.2

theorem twoInWindow {n : ℕ} (lo : 20000 < n) (hi : n ≤ 100000000) : 2 ≤ a n := by
  by_cases hm : n % 4 = 0
  · exact twoOfZeroModFour (by omega) hm
  by_contra hfew
  have finish (s d : ℕ) (hs : 0 < s) (hub : s < 10002) (hd : d ∣ s) (ho : Odd d)
      (hg : SquareGap n s d) : False := by
    have hv := validOfGap ho (fourOfScreen hs hd (screenChecked hub)) hg
    have hr : hit n = true := by simpa [valid, lo.not_ge, hi.not_gt, hm] using hv
    exact hfew (twoOfHit lo hr)
  by_cases he : n % 2 = 0
  · obtain ⟨s, d, hs, hd, ho, _, hg⟩ := evenExceptions (by omega) (by omega) hfew
    have lower : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    have upper : n.sqrt ≤ 10000 := (Nat.sqrt_le_sqrt hi).trans (by decide +kernel)
    exact finish s d (by rcases hs with h | h <;> omega)
      (by rcases hs with h | h <;> omega) hd ho hg
  · obtain ⟨s, hg⟩ := oddExceptions (by omega) (Nat.odd_iff.mpr (by omega)) hfew
    have lower : 0 < s := by by_contra! h; simp_all
    have upper : s < 10002 := by
      by_contra! h
      have hw := Nat.pow_le_pow_left h 2
      norm_num at hw
      rcases hg with h | h | h <;> omega
    apply finish s 1 lower upper (one_dvd _) (by decide)
    rcases hg with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (by simpa using h)))
    · exact Or.inr (Or.inr (Or.inl (by simpa using h)))

theorem sharpThroughOneHundredMillion :
    a 1482 = 1 ∧ a 1722 = 0 ∧
    ∀ n : ℕ, 1482 < n → n ≤ 100000000 → n ≠ 1722 → 2 ≤ a n := by
  refine ⟨Kimberling.value_1482, Kimberling.value_1722, ?_⟩
  intro n lo hi hne
  by_cases hsmall : n ≤ 20000
  · exact (Kimberling.finite_window n lo hsmall).resolve_right hne
  · exact twoInWindow (by omega) hi

theorem fixedPrimeExample :
    1514286009613583 + 1 = 38913828 ^ 2 ∧
    (∀ p : Fin 80, p.val.Prime → Odd p.val → ∀ x : Fin p.val,
      x.val ^ 2 % p.val ≠ 1514286009613583 % p.val) ∧
    2 ≤ a 1514286009613583 := by
  refine ⟨by decide, by decide +kernel, ?_⟩
  exact twoOfShortOddModulus (s := 38) (d := 101) (by decide) (by decide)
    (by decide) (by decide)

end A393710Window
