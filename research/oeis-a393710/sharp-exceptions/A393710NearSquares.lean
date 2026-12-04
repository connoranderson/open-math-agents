import OMAStatements.S_oeis_a393710

namespace A393710NearSquares

open OMA.S_oeis_a393710

def SecondPair (n : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ x < y ∧ 2 < y ∧ x ^ 2 + y ^ 2 < n ∧ x ^ 2 ≡ n [MOD y]

theorem pairOfTriple {n x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hy : 2 < y)
    (hyz : y < z) (he : x ^ 2 + y * z = n) : SecondPair n := by
  refine ⟨x, y, hx, hxy, hy, ?_, ?_⟩
  · have h := Nat.mul_lt_mul_of_pos_left hyz (by omega : 0 < y)
    simpa [← he, sq] using Nat.add_lt_add_left h (x * x)
  · rw [← he]
    exact Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)

theorem pairOfModulus {s d n : ℕ} (hd : 2 < d) (hs : d < s) (hdiv : ¬ d ∣ s)
    (hb : (s - d) ^ 2 + d ^ 2 < n) (hm : s ^ 2 ≡ n [MOD d]) : SecondPair n := by
  have hx : 0 < s % d := Nat.pos_of_ne_zero fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
  have hu : s % d ≤ s - d := by
    rw [Nat.mod_eq_sub_mod hs.le]
    exact Nat.mod_le _ _
  refine ⟨s % d, d, hx, Nat.mod_lt _ (by omega), hd, ?_, ((Nat.mod_modEq s d).pow 2).trans hm⟩
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.pow_le_pow_left hu 2) _) hb

theorem nearSquareWitness {s d n : ℕ} (hd : 2 < d) (hs : d < s) (hdiv : ¬ d ∣ s)
    (hn : n = s ^ 2 + d ∨ n + d = s ^ 2) : SecondPair n := by
  apply pairOfModulus hd hs hdiv
  · have ht : 1 ≤ s - d := by omega
    have he : (d + (s - d)) ^ 2 = s ^ 2 := by rw [Nat.add_sub_of_le hs.le]
    have hl : s ^ 2 ≤ n + d := by rcases hn with h | h <;> omega
    nlinarith [Nat.mul_le_mul_left d ht]
  · rcases hn with he | he
    · rw [he]
      exact Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl _)
    · rw [← he]
      exact (Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl _)).symm

theorem pairOfSmallOddDivisor {n d : ℕ} (ho : Odd n) (hd : 3 ≤ d) (hdiv : d ∣ n)
    (hb : 5 * d ^ 2 < n) : SecondPair n := by
  obtain ⟨v, rfl⟩ := hdiv
  obtain ⟨hdOdd, hvOdd⟩ := Nat.odd_mul.mp ho
  have hlarge : 5 * d < v := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left d h]
  obtain ⟨e, he⟩ := hdOdd
  obtain ⟨f, hf⟩ := hvOdd
  have hlen : v = d + 2 * ((v - d) / 2) := by omega
  apply pairOfTriple (x := d) (y := 2 * d) (z := (v - d) / 2) (by omega) (by omega)
    (by omega) (by omega)
  nlinarith [congrArg (d * ·) hlen]

theorem oddNearSquare {n s d : ℕ} (ho : Odd n) (hd : 3 ≤ d) (hs : d < s)
    (hn : n = s ^ 2 + d ∨ n + d = s ^ 2) : SecondPair n := by
  by_cases hdiv : d ∣ s
  · obtain ⟨k, hk⟩ := hdiv
    have hk2 : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> simp_all
    have hdivn : d ∣ n := by
      have hd2 : d ∣ s ^ 2 := dvd_pow (show d ∣ s from ⟨k, hk⟩) (by decide : 2 ≠ 0)
      rcases hn with he | he
      · exact he ▸ dvd_add hd2 (dvd_refl d)
      · exact (Nat.dvd_add_iff_left (dvd_refl d)).mpr (he ▸ hd2)
    by_cases hk3 : 3 ≤ k
    · have hl : 3 * d ≤ s := by nlinarith [Nat.mul_le_mul_left d hk3]
      have hl2 := Nat.pow_le_pow_left hl 2
      have hlow : s ^ 2 ≤ n + d := by rcases hn with h | h <;> omega
      exact pairOfSmallOddDivisor ho hd hdivn (by nlinarith [Nat.mul_le_mul_left d hd])
    · have hke : k = 2 := by omega
      obtain ⟨u, hu⟩ := Odd.of_dvd_nat ho hdivn
      rcases hn with he | he
      · apply pairOfTriple (x := u + 1) (y := 3 * u + 2) (z := 5 * u + 2)
          (by omega) (by omega) (by omega) (by omega)
        rw [he, hk, hke, hu]
        ring
      · apply pairOfTriple (x := u) (y := 3 * u + 1) (z := 5 * u + 3)
          (by omega) (by omega) (by omega) (by omega)
        rw [hk, hke, hu] at he
        nlinarith [hu]
  · exact nearSquareWitness hd hs hdiv hn

private theorem thirdCoordinate {x y n : ℕ}
    (hl : x ^ 2 + y ^ 2 < n) (hm : x ^ 2 ≡ n [MOD y]) :
    ∃ z : ℕ, y < z ∧ x ^ 2 + y * z = n := by
  have hle : x ^ 2 ≤ n := by omega
  obtain ⟨z, hz⟩ := (Nat.modEq_iff_dvd' hle).mp hm
  have he : x ^ 2 + y * z = n := by omega
  refine ⟨z, ?_, he⟩
  by_contra! h
  have hle' := Nat.mul_le_mul_left y h
  nlinarith

private theorem twoOfDistinct {n x y u v : ℕ} (hx : 0 < x) (hxy : x < y)
    (hl : x ^ 2 + y ^ 2 < n) (hm : x ^ 2 ≡ n [MOD y])
    (hu : 0 < u) (huv : u < v) (hl' : u ^ 2 + v ^ 2 < n) (hm' : u ^ 2 ≡ n [MOD v])
    (hd : x ≠ u ∨ y ≠ v) : 2 ≤ a n := by
  obtain ⟨z, hyz, he⟩ := thirdCoordinate hl hm
  obtain ⟨w, hvw, hf⟩ := thirdCoordinate hl' hm'
  have mem {i j k : ℕ} (hi : 0 < i) (hij : i < j) (hjk : j < k)
      (e : i ^ 2 + j * k = n) :
      (i, j, k) ∈ ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
        (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 ^ 2 + t.2.1 * t.2.2 = n)) := by
    have hk := Nat.le_mul_of_pos_left k (by omega : 0 < j)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hi, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hij, hjk, e⟩
  apply Finset.one_lt_card.mpr
  refine ⟨(x, y, z), mem hx hxy hyz he, (u, v, w), mem hu huv hvw hf, ?_⟩
  simpa only [ne_eq, Prod.mk.injEq] using
    (show ¬ (x = u ∧ y = v ∧ z = w) from fun h => hd.elim (· h.1) (· h.2.1))

theorem twoOfOdd {n : ℕ} (hn : 5 < n) (ho : Odd n) (h : SecondPair n) : 2 ≤ a n := by
  obtain ⟨x, y, hx, hxy, hy, hl, hm⟩ := h
  apply twoOfDistinct (x := 1) (y := 2) (by decide) (by decide) (by norm_num; omega)
    _ hx hxy hl hm (Or.inr (by omega))
  exact (Nat.odd_iff.mp ho).symm

theorem twoOfOneModFour {n : ℕ} (hn : 25 < n) (hm : n % 4 = 1) : 2 ≤ a n := by
  refine twoOfDistinct (x := 1) (y := 4) (u := 3) (v := 4)
    (by decide) (by decide) (by norm_num; omega) ?_ (by decide) (by decide)
    (by norm_num; omega) ?_ (Or.inl (by decide))
  · exact hm.symm
  · exact hm.symm

theorem oddExceptions {n : ℕ} (hn : 25 < n) (ho : Odd n) (hcount : ¬ 2 ≤ a n) :
    ∃ s : ℕ, n + 1 = s ^ 2 ∨ n + 2 = s ^ 2 ∨ n = s ^ 2 + 2 := by
  let s := n.sqrt
  have hs : s ^ 2 ≤ n := Nat.sqrt_le' _
  have ht : n < (s + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hpar := Nat.odd_iff.mp ho
  have h4 : n % 4 ≠ 1 := fun h => hcount (twoOfOneModFour hn h)
  have sqMod (i : ℕ) : i ^ 2 % 4 = 0 ∨ i ^ 2 % 4 = 1 := by
    rw [sq, Nat.mul_mod]
    have := Nat.mod_lt i (by decide : 0 < 4)
    interval_cases i % 4 <;> decide
  by_cases hcut : n ≤ s ^ 2 + s
  · let d := n - s ^ 2
    have he : n = s ^ 2 + d := by dsimp [d]; omega
    by_cases h3 : 3 ≤ d
    · have hds : d < s := by
        have hne : n ≠ s ^ 2 + s := by
          intro h
          rw [h, Nat.add_mod, sq, Nat.mul_mod] at hpar
          have := Nat.mod_lt s (by decide : 0 < 2)
          interval_cases s % 2 <;> contradiction
        omega
      exact (hcount (twoOfOdd (by omega) ho (oddNearSquare ho h3 hds (Or.inl he)))).elim
    · have hm := sqMod s
      exact ⟨s, Or.inr (Or.inr (by omega))⟩
  · let d := (s + 1) ^ 2 - n
    have he : n + d = (s + 1) ^ 2 := by dsimp [d]; omega
    have hd : d < s + 1 := by
      have : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
      omega
    by_cases h3 : 3 ≤ d
    · exact (hcount (twoOfOdd (by omega) ho (oddNearSquare ho h3 hd (Or.inr he)))).elim
    · exact ⟨s + 1, by omega⟩

theorem twoOfShortOddModulus {n s d : ℕ} (hodd : Odd d) (hdiv : ¬ d ∣ s)
    (hsize : 2 * d ^ 2 ≤ n) (hm : s ^ 2 ≡ n [MOD d]) : 2 ≤ a n := by
  obtain ⟨k, hk⟩ := hodd
  let x := s % d
  have hx : 0 < x := Nat.pos_of_ne_zero fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
  have hxlt : x < d := Nat.mod_lt _ (by omega)
  have hsum : d - x + x = d := Nat.sub_add_cancel hxlt.le
  have hother : d - x < d := by omega
  have hr : (d - x) ^ 2 ≡ x ^ 2 [MOD d] := by
    have e : (d - x) ^ 2 + 2 * x * d = x ^ 2 + d * d := by nlinarith
    have mc := congrArg (fun t => t % d) e
    simpa [Nat.ModEq, Nat.add_mod] using mc
  have hroot : x ^ 2 ≡ n [MOD d] := ((Nat.mod_modEq s d).pow 2).trans hm
  apply twoOfDistinct hx hxlt _ hroot (by omega : 0 < d - x) hother _ (hr.trans hroot)
    (Or.inl (by omega))
  · nlinarith [Nat.mul_self_lt_mul_self hxlt]
  · nlinarith [Nat.mul_self_lt_mul_self hother]

def SquareGap (n s d : ℕ) : Prop :=
  n = s ^ 2 + d ∨ n + d = s ^ 2 ∨ n = s ^ 2 + 2 * d ∨ n + 2 * d = s ^ 2

private theorem modOfGap {n s d : ℕ} (h : SquareGap n s d) : s ^ 2 ≡ n [MOD d] := by
  rcases h with h | h | h | h
  · rw [h]
    exact Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl _)
  · rw [← h]
    exact (Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl _)).symm
  · rw [h]
    exact Nat.modEq_add_mul_modulus_iff.mpr (Nat.ModEq.refl _)
  · rw [← h]
    exact (Nat.modEq_add_mul_modulus_iff.mpr (Nat.ModEq.refl _)).symm

private theorem smallSide {s a b : ℕ} (hs : 9 ≤ s) (he : a + 2 * b = 2 * s + 1) :
    2 * a ^ 2 ≤ s ^ 2 ∨ 2 * b ^ 2 ≤ s ^ 2 := by
  have bound (d : ℕ) (hd : 3 * d ≤ 2 * s + 1) : 2 * d ^ 2 ≤ s ^ 2 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hs
    subst s
    nlinarith [Nat.pow_le_pow_left hd 2]
  by_cases hab : a ≤ b
  · exact Or.inl (bound a (by omega))
  · exact Or.inr (bound b (by omega))

theorem evenExceptions {n : ℕ} (hn : 100 ≤ n) (hpar : n % 4 = 2) (hcount : ¬ 2 ≤ a n) :
    ∃ s d : ℕ, (s = n.sqrt ∨ s = n.sqrt + 1) ∧ d ∣ s ∧ Odd d ∧
      2 * d ^ 2 ≤ n ∧ SquareGap n s d := by
  let m := n.sqrt
  have hm9 : 9 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hlo : m ^ 2 ≤ n := Nat.sqrt_le' _
  have hhi : n < (m + 1) ^ 2 := Nat.lt_succ_sqrt' _
  let l := n - m ^ 2
  let u := (m + 1) ^ 2 - n
  have hl : n = m ^ 2 + l := by dsimp [l]; omega
  have hu : n + u = (m + 1) ^ 2 := by dsimp [u]; omega
  have hsum : l + u = 2 * m + 1 := by nlinarith
  have sqMod (t : ℕ) : t ^ 2 % 4 = t % 2 := by
    have ht := Nat.mod_lt t (by decide : 0 < 4)
    have he : t % 2 = (t % 4) % 2 := by omega
    rw [he, sq, Nat.mul_mod]
    interval_cases t % 4 <;> decide
  have hm4 := sqMod m
  have hm4' := sqMod (m + 1)
  have finish (s t a b : ℕ) (hs : s = m ∨ s = m + 1) (ht : t = m ∨ t = m + 1)
      (hab : a + 2 * b = 2 * m + 1) (ha : Odd a) (hb : Odd b)
      (hga : SquareGap n s a) (hgb : SquareGap n t b) :
      ∃ s d : ℕ, (s = m ∨ s = m + 1) ∧ d ∣ s ∧ Odd d ∧
        2 * d ^ 2 ≤ n ∧ SquareGap n s d := by
    rcases smallSide hm9 hab with h | h
    · exact ⟨s, a, hs, by_contra fun hd => hcount (twoOfShortOddModulus ha hd (h.trans hlo) (modOfGap hga)),
        ha, h.trans hlo, hga⟩
    · exact ⟨t, b, ht, by_contra fun hd => hcount (twoOfShortOddModulus hb hd (h.trans hlo) (modOfGap hgb)),
        hb, h.trans hlo, hgb⟩
  by_cases he : m % 2 = 0
  · exact finish (m + 1) m u (l / 2) (Or.inr rfl) (Or.inl rfl) (by omega)
      (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) (Or.inr (Or.inl hu))
      (Or.inr (Or.inr (Or.inl (by omega))))
  · exact finish m (m + 1) l (u / 2) (Or.inl rfl) (Or.inr rfl) (by omega)
      (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) (Or.inl hl)
      (Or.inr (Or.inr (Or.inr (by omega))))

theorem twoOfZeroModFour {n : ℕ} (hn : 100 < n) (hm : n % 4 = 0) : 2 ≤ a n := by
  by_cases he : n % 8 = 0
  · exact twoOfDistinct (x := 2) (y := 4) (u := 4) (v := 8)
      (by decide) (by decide) (by norm_num; omega) hm.symm
      (by decide) (by decide) (by norm_num; omega) he.symm (Or.inl (by decide))
  · have hf : n % 8 = 4 := by omega
    exact twoOfDistinct (x := 2) (y := 8) (u := 6) (v := 8)
      (by decide) (by decide) (by norm_num; omega) hf.symm
      (by decide) (by decide) (by norm_num; omega) hf.symm (Or.inl (by decide))

end A393710NearSquares
