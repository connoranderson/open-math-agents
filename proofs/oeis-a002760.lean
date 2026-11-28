import OMAStatements.S_oeis_a002760

/-!
The sequence comment includes the exceptional consecutive members 0 and 1.
We also prove the full classification of consecutive squares and cubes.
The cube-below-square case uses Euler's descent as presented by Keith Conrad,
https://kconrad.math.uconn.edu/blurbs/ugradnumthy/descentbyeuler.pdf .
The other mixed case uses unique factorization in the Gaussian integers.
-/

namespace OMA.S_oeis_a002760

private theorem even_square_base (x y : ℕ) (h : x^2 + 1 = y^3) : x = 2*(x/2) := by
  have h4 : (x : ZMod 4)^2 + 1 = (y : ZMod 4)^3 := by exact_mod_cast congrArg (Nat.cast (R := ZMod 4)) h
  have ht : ∀ a b : ZMod 4, a^2+1=b^3 → a=0 ∨ a=2 := by decide
  rcases ht _ _ h4 with hx | hx
  · have h' := congrArg ZMod.val hx
    change x%4=0 at h'
    omega
  · have h' := congrArg ZMod.val hx
    change x%4=2 at h'
    omega

private theorem gaussian_unit_fourth (u : GaussianIntˣ) : (u : GaussianInt)^4 = 1 := by
  have h := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) _).mpr u.isUnit
  generalize (↑u : GaussianInt) = z at h ⊢
  obtain ⟨a,b⟩ := z
  change a*a - (-1)*b*b = 1 at h
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> by_contra! hh <;> nlinarith [sq_nonneg b, sq_nonneg (a-1), sq_nonneg (a+1)]
  have hb : -1 ≤ b ∧ b ≤ 1 := by
    constructor <;> by_contra! hh <;> nlinarith [sq_nonneg a, sq_nonneg (b-1), sq_nonneg (b+1)]
  obtain ⟨ha,ha'⟩ := ha
  obtain ⟨hb,hb'⟩ := hb
  interval_cases a <;> interval_cases b <;> first | decide | norm_num at h

private theorem imaginary_one_cube {x : ℤ} {z : GaussianInt}
    (hz : z^3 = (⟨x,1⟩ : GaussianInt)) : x=0 := by
  obtain ⟨a,b⟩ := z
  have hi := congrArg Zsqrtd.im hz
  have hr := congrArg Zsqrtd.re hz
  simp [pow_succ, Zsqrtd.im_mul, Zsqrtd.re_mul] at hi hr
  have him : b*(3*a^2 - b^2) = 1 := by nlinarith only [hi]
  have bunit : IsUnit b := isUnit_iff_dvd_one.mpr ⟨_, him.symm⟩
  rcases Int.isUnit_iff.mp bunit with rfl | rfl
  · have : 3*a^2=2 := by nlinarith only [him]
    omega
  · have : a=0 := by nlinarith only [him, sq_nonneg (a+1), sq_nonneg (a-1)]
    simp_all

/-- The only natural square one below a cube is zero. -/
theorem square_add_one_eq_cube (x y : ℕ) (h : x^2 + 1 = y^3) : x=0 ∧ y=1 := by
  let t : ℤ := (x/2 : ℕ)
  have hx : (x:ℤ)=2*t := by dsimp [t]; exact_mod_cast even_square_base x y h
  let A : GaussianInt := ⟨x,1⟩
  let B : GaussianInt := ⟨x,-1⟩
  have hc : IsCoprime A B := by
    refine ⟨(⟨t,-1⟩ : GaussianInt), (⟨-t,0⟩ : GaussianInt), ?_⟩
    ext <;> simp [A, B, Zsqrtd.re_mul, Zsqrtd.im_mul, hx]
    ring
  have hab : A*B = (y:GaussianInt)^3 := by
    have hn : (x:ℤ)^2+1=(y:ℤ)^3 := by exact_mod_cast h
    ext <;> simp [A,B,pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]
    nlinarith
  obtain ⟨z,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hc hab
  have huc : ((u:GaussianInt)^3)^3 = u := by
    calc
      _ = ((u:GaussianInt)^4)^2*u := by ring
      _ = _ := by rw [gaussian_unit_fourth]; simp
  have heq : (z*(u:GaussianInt)^3)^3 = A := by rw [mul_pow, huc]; exact hu
  have hx0 : x=0 := by exact_mod_cast imaginary_one_cube heq
  refine ⟨hx0, Nat.eq_one_of_dvd_one ?_⟩
  have he : y^3 = 1 := by simpa [hx0] using h.symm
  rw [← he]
  exact dvd_pow_self y (by decide : 3 ≠ 0)

end OMA.S_oeis_a002760

namespace OMA.S_oeis_a002760

private theorem reduce_fraction (a b : ℤ) (hb : b≠0) :
    ∃ m n : ℤ, 0<n ∧ IsCoprime m n ∧ m*b=a*n ∧ m∣a ∧ n∣b := by
  let q : ℚ := a/b
  have hn : 0 < (q.den : ℤ) := by exact_mod_cast q.den_pos
  have hc : IsCoprime q.num (q.den : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using q.reduced
  have hq := q.num_div_den
  change (q.num : ℚ) / q.den = (a:ℚ)/b at hq
  have he : q.num*b=a*q.den := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast hn.ne') (by exact_mod_cast hb)).mp hq
  refine ⟨q.num,q.den,hn,hc,he,?_,?_⟩
  · apply hc.dvd_of_dvd_mul_right
    rw [← he]
    exact dvd_mul_right _ _
  · apply hc.symm.dvd_of_dvd_mul_left
    rw [he]
    exact dvd_mul_left _ _

private theorem choose_sign (a b : ℤ) (ha : ¬(3:ℤ)∣a) :
    ∃ c : ℤ, c^2=b^2 ∧ ¬(3:ℤ)∣(c-a) := by
  by_cases h : (3:ℤ)∣(b-a)
  · exact ⟨-b, by ring, by omega⟩
  · exact ⟨b,rfl,h⟩

private theorem param_coprime {m n : ℤ} (h : IsCoprime m n) (hm : ¬(3:ℤ)∣m) :
    IsCoprime (m^2-3*n^2) (n*(2*m+3*n)) := by
  have h3 : IsCoprime m 3 := (Int.prime_three.irreducible.coprime_iff_not_dvd.mpr hm).symm
  obtain ⟨s,t,ht⟩ := (h.pow_left (m:=2))
  obtain ⟨c,d,hd⟩ := h3.pow_left.mul_right ((h.pow_left (m:=2)).pow_right (n:=2))
  apply IsCoprime.mul_right
  · exact ⟨s,t+3*s*n, by linear_combination ht⟩
  · exact ⟨c-4*(c+d),(c+d)*(2*m-3*n), by linear_combination hd⟩

private theorem primitive_pair {u v a b : ℤ} (huv : IsCoprime u v) (hab : IsCoprime a b)
    (hv : v ≠ 0) (he : u*b=v*a) : (u=a ∧ v=b) ∨ (u= -a ∧ v= -b) := by
  have h₁ : v ∣ b := huv.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_right v a)
  have h₂ : b ∣ v := hab.symm.dvd_of_dvd_mul_right (he ▸ dvd_mul_left b u)
  rcases Int.associated_iff.mp (associated_of_dvd_dvd h₁ h₂) with hh | hh
  · left
    refine ⟨?_,hh⟩
    rw [← hh] at he
    nlinarith only [mul_eq_zero.mp (show (u-a)*v=0 by linear_combination he) |>.resolve_right hv]
  · right
    refine ⟨?_,hh⟩
    have hw : b = -v := by omega
    rw [hw] at he
    linear_combination (mul_eq_zero.mp (show (u+a)*v=0 by linear_combination -he) |>.resolve_right hv)

private theorem square_mod_three (x m n : ℤ) (hm : ¬(3:ℤ)∣m) : x^2 ≠ -(m^2-3*n^2) := by
  intro he
  have hne : (m : ZMod 3) ≠ 0 := by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hm
  have he' := congrArg (Int.cast (R:=ZMod 3)) he
  push_cast at he'
  have hcheck : ∀ a b c : ZMod 3, b ≠ 0 → a^2 ≠ -(b^2-3*c^2) := by decide
  exact hcheck _ _ _ hne he'

/-- First of Euler's two rational parametrizations of the quartic. -/
theorem euler_param_one {u v w : ℤ} (hv : 0<v) (hc : IsCoprime u v) (hu3 : ¬(3:ℤ)∣u)
    (hsq : ∃ x : ℤ, u=x^2) (h : w^2=u^2-3*u*v+3*v^2) :
    ∃ m n : ℤ, 0<n ∧ IsCoprime m n ∧ ¬(3:ℤ)∣m ∧
      u=m^2-3*n^2 ∧ v= -n*(2*m+3*n) ∧ n∣v := by
  obtain ⟨W,hW,hW3⟩ := choose_sign u w hu3
  obtain ⟨m,n,hn,hmn,heq,hmD,hnD⟩ := reduce_fraction (W-u) v hv.ne'
  have hm3 : ¬(3:ℤ)∣m := fun h3 => hW3 (h3.trans hmD)
  have hEq : (W*n)^2 = (u*n+m*v)^2 := by
    congr 1
    linear_combination -heq
  have hCross : u*(-(n*(2*m+3*n))) = v*(m^2-3*n^2) := by
    apply (mul_left_cancel₀ hv.ne')
    linear_combination hEq - n^2*(hW+h)
  have hpair := primitive_pair hc ((param_coprime hmn hm3).neg_right) hv.ne' hCross
  rcases hpair with ⟨hu,hv'⟩ | ⟨hu,hv'⟩
  · exact ⟨m,n,hn,hmn,hm3,hu,by linear_combination hv',hnD⟩
  · obtain ⟨x,hx⟩ := hsq
    exact False.elim (square_mod_three x m n hm3 (hx ▸ hu))

/-- The second parametrization. Its new denominator divides the previous one. -/
theorem euler_param_two {u v m n : ℤ} (hn : 0<n) (hm3 : ¬(3:ℤ)∣m)
    (hu : u=m^2-3*n^2) (hv : v= -n*(2*m+3*n)) (hsq : ∃ x : ℤ, u=x^2) :
    ∃ p q k : ℤ, 0<q ∧ IsCoprime p q ∧ ¬(3:ℤ)∣p ∧ p*n=(k-m)*q ∧
      k^2=m^2-3*n^2 ∧ q∣n ∧ v*(p*q) = n^2*(p^2-3*p*q+3*q^2) := by
  obtain ⟨x,hx⟩ := hsq
  obtain ⟨k,hk,hk3⟩ := choose_sign m x hm3
  obtain ⟨p,q,hq,hpq,he,hpD,hqD⟩ := reduce_fraction (k-m) n hn.ne'
  have hk' : k^2=m^2-3*n^2 := by linear_combination hk-hx+hu
  have hr : (k*q)^2=(m*q+p*n)^2 := by
    congr 1
    linear_combination -he
  have hcross : 2*m*p*q= -(p^2+3*q^2)*n := by
    apply (mul_left_cancel₀ hn.ne')
    linear_combination q^2*hk'-hr
  exact ⟨p,q,k,hq,hpq,fun hh => hk3 (hh.trans hpD),he,hk',hqD,by
    linear_combination p*q*hv - n*hcross⟩

end OMA.S_oeis_a002760

namespace OMA.S_oeis_a002760

private theorem coprime_add_multiple {x y : ℤ} (h : IsCoprime x y) (m : ℤ) :
    IsCoprime x (y + m*x) := by
  obtain ⟨a,b,hab⟩ := h
  exact ⟨a-b*m,b,by linear_combination hab⟩

theorem descent_factor_coprime (u v : ℤ) (hc : IsCoprime u v)
    (h3 : ¬ (3 : ℤ) ∣ u) : IsCoprime (u*v) (u^2-3*u*v+3*v^2) := by
  have hpu := ((show Prime (3:ℤ) by decide).coprime_iff_not_dvd.mpr h3).symm
  apply IsCoprime.mul_left
  · convert coprime_add_multiple (hpu.mul_right (hc.pow_right (n := 2))) (u-3*v) using 1 <;> ring
  · convert coprime_add_multiple (hc.symm.pow_right (n := 2)) (3*v-3*u) using 1 <;> ring

private theorem square_of_positive_factor {a b c : ℤ} (ha : 0 ≤ a) (hc : IsCoprime a b)
    (hs : a*b = c^2) : ∃ d : ℤ, a=d^2 := by
  obtain ⟨d,unit,hu⟩ := exists_associated_pow_of_mul_eq_pow' hc hs
  use d
  rcases Int.isUnit_iff.mp unit.isUnit with h|h <;> rw [h] at hu <;> nlinarith [sq_nonneg d]

theorem descent_square_extraction (u v n s : ℤ) (hv : 0<v) (hn : 0<n)
    (hc : IsCoprime u v) (h3 : ¬ (3:ℤ) ∣ u)
    (h : s^2*(u*v)=n^2*(u^2-3*u*v+3*v^2)) :
    0<u ∧ (∃ i:ℤ, u=i^2) ∧ (∃ j:ℤ, v=j^2) ∧ (∃ k:ℤ, u^2-3*u*v+3*v^2=k^2) := by
  let A := u*v
  let B := u^2-3*u*v+3*v^2
  have hB : 0<B := by dsimp [B]; nlinarith [sq_nonneg (2*u-3*v),sq_pos_of_pos hv]
  have hab : s^2*A=n^2*B := h
  have hA : 0<A := by
    by_contra! hbad
    have hleft := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) hbad
    have hright := mul_pos (sq_pos_of_pos hn) hB
    omega
  have hu : 0<u := pos_of_mul_pos_left hA hv.le
  have hrat : (s:ℚ)^2*(A:ℚ)=(n:ℚ)^2*(B:ℚ) := by exact_mod_cast hab
  have hs : IsSquare (A*B) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨(s:ℚ)*A/n,?_⟩
    push_cast
    field_simp [show (n:ℚ)≠0 by exact_mod_cast hn.ne']
    linear_combination -hrat
  obtain ⟨d,hd⟩ := hs
  have hf : IsCoprime A B := descent_factor_coprime u v hc h3
  have hs' : A*B=d^2 := by simpa [pow_two] using hd
  obtain ⟨a,ha⟩ := square_of_positive_factor hA.le hf hs'
  exact ⟨hu,square_of_positive_factor hu.le hc ha,
    square_of_positive_factor hv.le hc.symm (by rw [mul_comm]; exact ha),
    square_of_positive_factor hB.le hf.symm (by rw [mul_comm]; exact hs')⟩

end OMA.S_oeis_a002760

namespace OMA.S_oeis_a002760

/-- Euler's descent for primitive square inputs, as expounded by Keith Conrad in
"An Example of Descent by Euler", https://kconrad.math.uconn.edu/blurbs/ugradnumthy/descentbyeuler.pdf . -/
theorem euler_quartic_descent
    (extract : ∀ p q n s : ℤ, 0<q → 0<n → IsCoprime p q → ¬(3:ℤ)∣p →
      s^2*(p*q)=n^2*(p^2-3*p*q+3*q^2) →
      0<p ∧ (∃ i : ℤ, p=i^2) ∧ (∃ j : ℤ, q=j^2) ∧ (∃ k : ℤ, p^2-3*p*q+3*q^2=k^2))
    (coprime_poly : ∀ p q : ℤ, IsCoprime p q → ¬(3:ℤ)∣p →
      IsCoprime (p*q) (p^2-3*p*q+3*q^2))
    (N : ℕ) :
    ∀ u v : ℤ, v.toNat=N → 0<v → IsCoprime u v → ¬(3:ℤ)∣u →
      (∃ i : ℤ, u=i^2) → (∃ j : ℤ, v=j^2) → (∃ k : ℤ, u^2-3*u*v+3*v^2=k^2) →
      u=1 ∧ v=1 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro u v hN hv hc hu3 hsu hsv hsf
    obtain ⟨w,hw⟩ := hsf
    obtain ⟨m,n,hn,hmn,hm3,hu,hv',hnD⟩ := euler_param_one hv hc hu3 hsu hw.symm
    obtain ⟨p,q,k,hq,hpq,hp3,hkm,hk,hqD,he⟩ := euler_param_two hn hm3 hu hv' hsu
    obtain ⟨s,hs⟩ := hsv
    have ⟨hp,hsp,hsq,hsf⟩ := extract p q n s hq hn hpq hp3 (hs ▸ he)
    have hqn := Int.le_of_dvd hn hqD
    have hnv := Int.le_of_dvd hv hnD
    have hnew : p=1 ∧ q=1 := by
      by_cases hlt : q<v
      · exact ih q.toNat (by omega) p q rfl hq hpq hp3 hsp hsq hsf
      · have heq : q=n := by omega
        have hev : v=n := by omega
        subst q
        rw [hev] at he hv'
        have hf : p=p^2-3*p*n+3*n^2 := by
          apply (mul_left_cancel₀ (pow_ne_zero 2 hn.ne'))
          linear_combination he
        have hcop := (coprime_poly p n hpq hp3).of_mul_left_left
        rw [← hf] at hcop
        have hpu := Int.isUnit_iff.mp (isCoprime_self.mp hcop)
        have hp1 : p=1 := by omega
        subst p
        have hkn : k=m+1 := by
          apply (mul_left_cancel₀ hn.ne')
          linear_combination -hkm
        have hm : 2*m+3*n= -1 := by
          apply (mul_left_cancel₀ hn.ne')
          linear_combination hv'
        rw [hkn] at hk
        have hn1 : n=1 := by nlinarith [sq_nonneg (n-1)]
        exact ⟨rfl,hn1⟩
    obtain ⟨rfl,rfl⟩ := hnew
    have hkn : k=m+n := by linear_combination -hkm
    rw [hkn] at hk
    have hm : m= -2*n := by
      apply (mul_left_cancel₀ (show (2:ℤ)*n≠0 by positivity))
      linear_combination hk
    have hunit : IsUnit n := hmn.isUnit_of_dvd' (hm ▸ dvd_mul_left n (-2)) dvd_rfl
    have hor := Int.isUnit_iff.mp hunit
    have hn1 : n=1 := by omega
    rw [hm,hn1] at hu hv'
    exact ⟨by norm_num at hu; exact hu, by norm_num at hv'; exact hv'⟩

end OMA.S_oeis_a002760

namespace OMA.S_oeis_a002760

/-- The natural solutions of Euler's quartic have first coordinate zero or one. -/
theorem quartic_bound (a b : ℕ) (h : 3*a^4+1=b^2+3*a^2) : a ≤ 1 := by
  by_cases ha : a=0
  · omega
  have ha' : 0<(a:ℤ) := by exact_mod_cast Nat.zero_lt_of_ne_zero ha
  have hb : 3*(a:ℤ)^4+1=(b:ℤ)^2+3*(a:ℤ)^2 := by exact_mod_cast h
  have he := euler_quartic_descent descent_square_extraction descent_factor_coprime
    ((a:ℤ)^2).toNat 1 ((a:ℤ)^2) rfl (sq_pos_of_pos ha') ⟨1,0,by ring⟩ (by decide)
    ⟨1,by decide⟩ ⟨a,rfl⟩ ⟨b,by linear_combination hb⟩
  have hh := he.2
  exact_mod_cast (show (a:ℤ) ≤ 1 by nlinarith [sq_nonneg ((a:ℤ)-1)])

end OMA.S_oeis_a002760

namespace OMA.S_oeis_a002760

/-- A nontrivial cube immediately below a square yields a square value of the Euler quartic. -/
theorem cube_add_one_eq_square_of_quartic
    (quartic : ∀ a b : ℕ, 3*a^4 + 1 = b^2 + 3*a^2 → a ≤ 1)
    (x y : ℕ) (h : x^3 + 1 = y^2) : x = 0 ∨ x = 2 := by
  rcases x with _ | x
  · exact Or.inl rfl
  rcases x with _ | t
  · norm_num at h
    rcases le_or_gt y 1 with hy | hy
    · interval_cases y <;> contradiction
    · nlinarith
  right
  change (t+2)^3 + 1 = y^2 at h
  change t + 2 = 2
  have hf : (t+3)*(3+t*(t+3))=y^2 := by nlinarith only [h]
  by_cases ht : 3 ∣ t
  · obtain ⟨k,rfl⟩ := ht
    have hy : 3 ∣ y^2 := ⟨(k+1)*(3+3*k*(3*k+3)), by nlinarith only [hf]⟩
    obtain ⟨v,rfl⟩ := Nat.prime_three.dvd_of_dvd_pow hy
    have hprod : (k+1)*(1+3*k*(k+1))=v^2 := by nlinarith only [hf]
    have hc : Nat.Coprime (k+1) (1+3*k*(k+1)) :=
      (Nat.coprime_add_mul_right_right _ _ _).mpr (by simp)
    obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc) hprod
    obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm) (by rw [mul_comm]; exact hprod)
    have hh : 3*a^4+1=b^2+3*a^2 := by
      rw [show a^4=(a^2)^2 by ring, ← ha, ← hb]
      ring
    have ha1 := quartic a b hh
    interval_cases a <;> omega
  · have h3 : ¬ 3 ∣ t+3 := by omega
    have hc : Nat.Coprime (t+3) (3+t*(t+3)) :=
      (Nat.coprime_add_mul_right_right _ _ _).mpr
        (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
    obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm) (by rw [mul_comm]; exact hf)
    rcases le_or_gt b (t+1) with hbt | hbt
    · have := Nat.pow_le_pow_left hbt 2
      nlinarith only [this,hb]
    · have := Nat.pow_le_pow_left (show t+2 ≤ b by omega) 2
      nlinarith only [this,hb]

end OMA.S_oeis_a002760

namespace OMA.S_oeis_a002760

private theorem consecutive_equal_powers (x y k : ℕ) (hk : k=2 ∨ k=3)
    (h : x^k+1=y^k) : x=0 := by
  have hxy : x<y := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh k
    omega
  have hle := Nat.pow_le_pow_left hxy k
  change (x+1)^k ≤ y^k at hle
  rcases hk with rfl|rfl <;> nlinarith only [hle,h,Nat.zero_le (x^2)]

/-- The exact classification of consecutive terms, conditional only on Euler's quartic. -/
theorem classify_from_quartic
    (quartic : ∀ a b : ℕ, 3*a^4+1=b^2+3*a^2 → a≤1) (n : ℕ) :
    (squareOrCube n ∧ squareOrCube (n+1)) ↔ n=0 ∨ n=8 := by
  constructor
  · rintro ⟨h1,h2⟩
    rcases h1 with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases h2 with ⟨y,h⟩|⟨y,h⟩
    · simp [consecutive_equal_powers x y 2 (by decide) h]
    · simp [(square_add_one_eq_cube x y h).1]
    · rcases cube_add_one_eq_square_of_quartic quartic x y h with rfl|rfl <;> decide
    · simp [consecutive_equal_powers x y 3 (by decide) h]
  · rintro (rfl|rfl)
    · exact ⟨Or.inl ⟨0,rfl⟩, Or.inl ⟨1,rfl⟩⟩
    · exact ⟨Or.inr ⟨2,rfl⟩, Or.inl ⟨3,rfl⟩⟩

end OMA.S_oeis_a002760

/-- Consecutive numbers in the full square-and-cube sequence start at 0 or at 8. -/
theorem OMA.S_oeis_a002760.consecutive_pairs (n : ℕ) :
    (squareOrCube n ∧ squareOrCube (n+1)) ↔ n=0 ∨ n=8 :=
  classify_from_quartic quartic_bound n

/-- A002760 begins with both zero and one. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a002760.main) := by
  intro h
  have := (h 0).mp ⟨Or.inl ⟨0,rfl⟩, Or.inl ⟨1,rfl⟩⟩
  omega
