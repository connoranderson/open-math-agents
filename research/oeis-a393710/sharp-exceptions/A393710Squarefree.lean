import A393710NearSquares

namespace A393710Squarefree

open OMA.S_oeis_a393710 A393710NearSquares

private theorem small_even_roots : ∀ k : Fin 5, ∃ q : Fin 8,
    q.val.Prime ∧ 3 ≤ q.val ∧ ∃ x : Fin q.val,
      0 < x.val ∧ x.val^2 ≡ 4*k.val+2 [MOD q.val] := by decide +kernel

private theorem lifted_root {p m q x : ℕ} (hq : q.Prime) (q3 : 3≤q)
    (qp : ¬q ∣ p) (qx : ¬q ∣ x) (bound : 2*q^2≤p^2*m)
    (hm : x^2 ≡ m [MOD q]) : 2≤a (p^2*m) := by
  apply twoOfShortOddModulus (s:=p*x) (d:=q) (hq.odd_of_ne_two (by omega))
  · exact fun dvd => (hq.dvd_mul.mp dvd).elim qp qx
  · exact bound
  · simpa [mul_pow] using hm.mul_left (p^2)

private theorem small_cofactor {p m : ℕ} (hp : p.Prime) (hpar : m%4=2)
    (hm : m≤20) (large : 20000 < p^2*m) : 2≤a (p^2*m) := by
  have pbig : 7 < p := by
    by_contra! h
    have upper := Nat.mul_le_mul (Nat.pow_le_pow_left h 2) hm
    norm_num at upper
    omega
  have mk : 4 * (m/4) + 2 = m := by omega
  obtain ⟨q,hq,q3,x,hx,mod⟩ := small_even_roots ⟨m/4, by omega⟩
  change x.val^2 ≡ 4*(m/4)+2 [MOD q.val] at mod
  rw [mk] at mod
  have qbound : q.val≤7 := by have := q.isLt; omega
  apply lifted_root hq q3 _ _ _ mod
  · intro h
    rcases hp.eq_one_or_self_of_dvd q.val h with h|h <;> omega
  · intro h
    have := Nat.le_of_dvd hx h
    have := x.isLt
    omega
  · have := Nat.pow_le_pow_left qbound 2
    omega

private theorem candidate {p m t k : ℕ} (hp : p.Prime) (ht : 1<t)
    (odd : Odd t) (kt : k=2 ∨ k=4) (hm : m=k^2+2*t)
    (pt : ¬p ∣ t) (short : m<2*p^2) : 2≤a (p^2*m) := by
  let q := t.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have qt : q ∣ t := Nat.minFac_dvd t
  have qsmall : q ≤ t := Nat.le_of_dvd (by omega) qt
  have q3 : 3≤q := by
    have := hq.two_le
    have hodd := Odd.of_dvd_nat odd qt
    have := Nat.odd_iff.mp hodd
    omega
  apply lifted_root (x:=k) hq q3
  · intro h
    rcases hp.eq_one_or_self_of_dvd q h with h|h
    · omega
    · exact pt (h ▸ qt)
  · intro h
    rcases kt with rfl|rfl
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · have h2 : q ∣ 2 := (hq.dvd_mul.mp (show q ∣ 2*2 from h)).elim id id
      have := Nat.le_of_dvd (by decide : 0 < 2) h2
      omega
  · have twice : 2*q ≤ m := by omega
    have := Nat.mul_le_mul twice (show q ≤ p^2 by omega)
    nlinarith
  · rw [hm]
    exact (Nat.modEq_iff_dvd' (by omega : k^2≤k^2+2*t)).mpr
      (by simpa using dvd_mul_of_dvd_right qt 2)

/-- Every sufficiently large even input with a square factor has two ordered triples. -/
theorem even_nonsquarefree (n : ℕ) (large : 20000<n) (hpar : n%4=2)
    (hs : ¬ Squarefree n) : 2≤a n := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,m,e⟩ := hs
  have mp : m%4=2 := by
    rw [e, Nat.mul_mod, Nat.mul_mod p p 4] at hpar
    have pr := Nat.mod_lt p (by decide : 0<4)
    have mr := Nat.mod_lt m (by decide : 0<4)
    interval_cases p%4 <;> interval_cases m%4 <;> norm_num at *
  have p2 : p≠2 := by
    rintro rfl
    rw [e] at hpar
    omega
  have po := hp.odd_of_ne_two p2
  have eq : n=p^2*m := by simpa only [pow_two] using e
  rw [eq] at large ⊢
  by_cases big : 2*p^2 ≤ m
  · apply twoOfShortOddModulus (s:=p) (d:=p^2) (po.pow)
    · intro h
      have le := Nat.le_of_dvd hp.pos h
      have pbig := hp.two_le
      nlinarith
    · have := Nat.mul_le_mul_left (p^2) big
      nlinarith
    · simp [Nat.ModEq]
  by_cases small : m≤20
  · exact small_cofactor hp mp small large
  have pbig : 6<p := by
    by_contra! h
    have pow := Nat.pow_le_pow_left h 2
    have ml : m≤71 := by omega
    have := Nat.mul_le_mul pow ml
    omega
  let u := m/2-2
  let v := m/2-8
  have eu : m=2^2+2*u := by dsimp [u]; omega
  have ev : m=4^2+2*v := by dsimp [v]; omega
  have hu : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  have hv : Odd v := Nat.odd_iff.mpr (by dsimp [v]; omega)
  by_cases pu : p ∣ u
  · have pv : ¬p ∣ v := by
      intro h
      have delta : u-v=6 := by dsimp [u,v]; omega
      have dvd : p ∣ 6 := delta ▸ Nat.dvd_sub pu h
      have := Nat.le_of_dvd (by decide : 0<6) dvd
      omega
    exact candidate hp (by dsimp [v]; omega) hv (Or.inr rfl) ev pv (by omega)
  · exact candidate hp (by dsimp [u]; omega) hu (Or.inl rfl) eu pu (by omega)

end A393710Squarefree

#print axioms A393710Squarefree.even_nonsquarefree
