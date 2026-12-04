import Mathlib

namespace A063535Density
open Finset

noncomputable abbrev p (k : ℕ) := Nat.nth Nat.Prime k
def geometric : Set ℕ := {q | ∃ k : ℕ, q=p k ∧ p (k+1)^2<p k*p (k+2)}
def arithmetic : Set ℕ := {q | ∃ k : ℕ, q=p k ∧ (0:ℤ)<(p (k+2):ℤ)-2*p (k+1)+p k}

private theorem mono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
private theorem prime (k : ℕ) : (p k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

theorem forward : geometric⊆arithmetic := by
  rintro q ⟨k,rfl,h⟩
  refine ⟨k,rfl,?_⟩
  have h' : (p (k+1):ℤ)^2<(p k:ℤ)*p (k+2) := by exact_mod_cast h
  by_contra! bad
  have hp : 0≤(p k:ℤ) := by positivity
  nlinarith only [h',mul_nonpos_of_nonneg_of_nonpos hp bad,sq_nonneg ((p (k+1):ℤ)-p k)]

private theorem witness {x : ℕ} (hx : x∈arithmetic \ geometric) :
    ∃ k, x=p k ∧ x≤(p (k+1)-x)^2 := by
  obtain ⟨⟨k,rfl,h⟩,hg⟩ := hx
  refine ⟨k,rfl,?_⟩
  have no : p k*p (k+2)≤p (k+1)^2 := by
    by_contra! le
    exact hg ⟨k,rfl,le⟩
  have le := (mono (Nat.lt_succ_self k)).le
  have hi : (p k:ℤ)*(p (k+2):ℤ)≤(p (k+1):ℤ)^2 := by exact_mod_cast no
  have diff : (1:ℤ)≤(p (k+2):ℤ)-2*p (k+1)+p k := by omega
  have mult := mul_le_mul_of_nonneg_left diff (by positivity : (0:ℤ)≤p k)
  zify [le]
  nlinarith only [hi,mult]

/-- An exceptional starting prime is followed by a gap strictly exceeding
its integer square root. No other starting prime can lie in the open gap. -/
theorem separation {x y : ℕ} (hx : x∈arithmetic \ geometric) (hy : y∈arithmetic)
    (lt : x<y) : x+x.sqrt<y := by
  obtain ⟨k,rfl,big⟩ := witness hx
  obtain ⟨j,rfl,_⟩ := hy
  have kj := mono.lt_iff_lt.mp lt
  have next := mono.monotone (show k+1≤j by omega)
  have noSq : (p k).sqrt^2≠p k := by
    intro eq
    exact Nat.Prime.not_prime_pow (by decide : 2≤2) (eq ▸ prime k)
  have ls : (p k).sqrt^2<p k := lt_of_le_of_ne (Nat.sqrt_le' _) noSq
  have gap : (p k).sqrt < p (k+1)-p k := by
    by_contra! wrong
    have := Nat.pow_le_pow_left wrong 2
    omega
  omega

private def bin (x : ℕ) : ℕ×Bool := (x.sqrt,decide (x≤x.sqrt^2+x.sqrt))

private theorem collide {x y : ℕ} (he : bin x=bin y) : y≤x+x.sqrt := by
  have s : x.sqrt=y.sqrt := congrArg Prod.fst he
  have side : decide (x≤x.sqrt^2+x.sqrt)=decide (y≤y.sqrt^2+y.sqrt) := congrArg Prod.snd he
  have bd := (Nat.eq_sqrt'.mp (rfl : y.sqrt=y.sqrt)).2
  have low := Nat.sqrt_le' x
  rw [←s] at side bd
  by_cases h : x≤x.sqrt^2+x.sqrt
  · simp [h] at side
    omega
  · simp [h] at side
    nlinarith only [bd,h]

noncomputable def exceptions (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter (fun x => x∈arithmetic \ geometric)

/-- At most two possible failures per square block; a quantitative estimate
for the difference of the sets in the proposed equivalence. -/
theorem exceptions_through (X : ℕ) : (exceptions X).card≤2*(X.sqrt+1) := by
  classical
  let target := range (X.sqrt+1) ×ˢ (univ : Finset Bool)
  have into (x : ℕ) (hx : x∈exceptions X) : bin x∈target := by
    obtain ⟨le,_⟩ := mem_filter.mp hx
    have h := Nat.sqrt_le_sqrt (show x≤X by have := mem_range.mp le; omega)
    exact mem_product.mpr ⟨mem_range.mpr (by change x.sqrt<X.sqrt+1; omega),mem_univ _⟩
  have inj : Set.InjOn bin (exceptions X : Set ℕ) := by
    intro x hx y hy he
    have ex := (mem_filter.mp hx).2
    have ey := (mem_filter.mp hy).2
    obtain lt|eq|lt := lt_trichotomy x y
    · exact False.elim ((separation ex ey.1 lt).not_ge (collide he))
    · exact eq
    · exact False.elim ((separation ey ex.1 lt).not_ge (collide he.symm))
  calc
    _ ≤ target.card := Finset.card_le_card_of_injOn bin into inj
    _ = _ := by simp [target,Nat.mul_comm]

open Filter
open scoped Topology

theorem relative_bound (n : ℕ) (hn : 128≤n) :
    ((exceptions n).card : ℝ)/(Nat.primeCounting n:ℝ)≤16*Real.log (n:ℝ)/Real.sqrt n := by
  have h128 : (128:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have logpos := Real.log_pos (show (1:ℝ)<n by linarith)
  have top : Real.sqrt ((n:ℝ)+1)≤(n:ℝ)/8 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr h128) (show 0≤(n:ℝ)+1 by positivity),h128]
  have l := Real.log_le_rpow_div (show 0≤(n:ℝ)+1 by positivity) (by norm_num : (0:ℝ)<1/2)
  rw [← Real.sqrt_eq_rpow] at l
  have lb := (div_le_iff₀ logpos).mp (Chebyshev.pi_ge n)
  have lo : (n:ℝ)≤4*(Nat.primeCounting n:ℝ)*Real.log n := by
    have g := mul_le_mul_of_nonneg_left (show (1:ℝ)/2≤Real.log 2 by linarith [Real.log_two_gt_d9]) hn0.le
    linarith only [lb,l,top,g]
  have primePos : (0:ℝ)<Nat.primeCounting n := by
    by_contra! bad
    have aux := mul_nonpos_of_nonpos_of_nonneg bad logpos.le
    nlinarith only [aux,lo,hn0]
  have hs := Real.sqrt_pos.mpr hn0
  have h1 : 1≤Real.sqrt (n:ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn0.le]
    linarith
  have count : ((exceptions n).card:ℝ)≤4*Real.sqrt n := by
    have bound : ((exceptions n).card:ℝ)≤2*((n.sqrt:ℝ)+1) := by exact_mod_cast exceptions_through n
    linarith only [bound,Real.nat_sqrt_le_real_sqrt (a:=n),h1]
  apply (div_le_div_iff₀ primePos hs).mpr
  have sq := Real.sq_sqrt hn0.le
  nlinarith only [mul_le_mul_of_nonneg_right count hs.le,lo,sq]

/-- Among the primes up to X, the proportion on which the two tests disagree
tends to zero. This does not assume any uniform prime-gap conjecture. -/
theorem relative_density_zero : Tendsto
    (fun n : ℕ => ((exceptions n).card:ℝ)/(Nat.primeCounting n:ℝ)) atTop (𝓝 0) := by
  have loglim := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  have lim : Tendsto (fun n : ℕ => 16*Real.log (n:ℝ)/Real.sqrt n) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow,mul_div_assoc] using
      (show Tendsto (fun n : ℕ => (16:ℝ)*(Real.log (n:ℝ)/(n:ℝ)^(1/2:ℝ))) atTop (𝓝 (16*0:ℝ))
       from tendsto_const_nhds.mul (loglim.comp tendsto_natCast_atTop_atTop))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Filter.Eventually.of_forall (fun n => by positivity)) ((eventually_ge_atTop 128).mono (fun n hn => relative_bound n hn))

end A063535Density
#print axioms A063535Density.forward
#print axioms A063535Density.separation
#print axioms A063535Density.exceptions_through
#print axioms A063535Density.relative_density_zero
