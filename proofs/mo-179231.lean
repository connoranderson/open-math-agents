import OMAStatements.S_mo_179231

/-!
# The Vahlen–Capelli criterion over ℂ[Y]

Question by r_l, https://mathoverflow.net/questions/179231 (CC BY-SA 3.0).
Vesselin Dimitrov identified the criterion in the original discussion.
Credit: @connoranderson.

For a monic degree-d divisor of X^m−g, take the algebra norm of X in
the quotient ring over ℂ[Y] to obtain c^m=g^d. If 0<d<m, counting roots
shows that a prime divisor of m divides every root multiplicity of g.
The leading coefficient also has a p-th root over ℂ. Conversely a p-th
power gives a proper binomial divisor by the difference-of-powers identity.
-/

namespace PlaneBinomial
open Polynomial
open scoped Polynomial

private lemma norm_identity {R : Type*} [CommRing R] [IsDomain R] {f : R[X]} (hf : f.Monic)
    {g : R} {m : ℕ} (hd : f ∣ X^m-C g) : ∃ c : R, c^m=g^f.natDegree := by
  let _ := hf.free_adjoinRoot
  let _ := hf.finite_adjoinRoot
  have e : (AdjoinRoot.root f)^m = algebraMap R (AdjoinRoot f) g := by
    have h := (AdjoinRoot.mk_eq_zero.mpr hd)
    rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_eq_zero] at h
    exact h
  refine ⟨Algebra.norm R (AdjoinRoot.root f),?_⟩
  have he := congrArg (Algebra.norm R) e
  rw [map_pow,Algebra.norm_algebraMap,(AdjoinRoot.powerBasis' hf).finrank] at he
  exact he

private lemma pow_of_multiplicities {g : ℂ[X]} {p : ℕ} (hp : 0<p)
    (h : ∀ a, p ∣ g.roots.count a) : ∃ b : ℂ[X], b^p=g := by
  classical
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq g.leadingCoeff hp
  refine ⟨C c * ∏ a ∈ g.roots.toFinset, (X-C a)^(g.roots.count a / p),?_⟩
  rw [mul_pow,← map_pow,hc,← Finset.prod_pow]
  conv_rhs => rw [(IsAlgClosed.splits g).eq_prod_roots,Finset.prod_multiset_map_count]
  congr 1
  apply Finset.prod_congr rfl
  intro a ha
  rw [← pow_mul,Nat.div_mul_cancel (h a)]

private lemma power_of_norm_identity {c g : ℂ[X]} {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hsmall : d < m)
    (e : c^m=g^d) : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ∃ b : ℂ[X], b^p=g := by
  classical
  let s := m.gcd d
  have hs : 0<s := Nat.gcd_pos_of_pos_left _ hm
  have sm : s∣m := Nat.gcd_dvd_left _ _
  have sd : s∣d := Nat.gcd_dvd_right _ _
  have ms : m/s*s=m := Nat.div_mul_cancel sm
  have ds : d/s*s=d := Nat.div_mul_cancel sd
  have hcop : Nat.Coprime (m/s) (d/s) := Nat.coprime_div_gcd_div_gcd hs
  have big : 1 < m/s := by
    have sdle := Nat.le_of_dvd hd sd
    by_contra! hh
    nlinarith [Nat.mul_le_mul_right s hh]
  let p := (m/s).minFac
  have prime : p.Prime := Nat.minFac_prime (by omega)
  have pd : p∣m/s := Nat.minFac_dvd _
  refine ⟨p,prime,pd.trans ⟨s,ms.symm⟩,pow_of_multiplicities prime.pos ?_⟩
  intro a
  have roots := congrArg (fun q : ℂ[X] => q.roots.count a) e
  simp only [roots_pow,Multiset.count_nsmul] at roots
  have cancel : (m/s)*c.roots.count a = (d/s)*g.roots.count a := by
    apply Nat.eq_of_mul_eq_mul_right hs
    simpa only [Nat.mul_right_comm,ms,ds] using roots
  exact pd.trans (hcop.dvd_of_dvd_mul_left ⟨c.roots.count a,cancel.symm⟩)

end PlaneBinomial

namespace PlaneBinomial
open Polynomial
open scoped Polynomial

theorem binomial_irreducible_iff (m : ℕ) (hm : 2 ≤ m) (g : ℂ[X]) :
    Irreducible (X ^ m - C g) ↔ ∀ p : ℕ, p.Prime → p ∣ m → ∀ b : ℂ[X], b ^ p ≠ g := by
  have hn : m≠0 := by omega
  constructor
  · intro hir p hprime hpm b he
    obtain ⟨k,hk⟩ := hpm
    have hk0 : k≠0 := fun e => hn (by simp [e] at hk; omega)
    let A : (ℂ[X])[X] := X^k-C b
    have hd : A ∣ X^m-C g := by
      have e := sub_dvd_pow_sub_pow (X^k : (ℂ[X])[X]) (C b) p
      simpa only [A,← pow_mul,← map_pow,he,show k*p=m by rw [hk,Nat.mul_comm]] using e
    rcases hir.dvd_iff.mp hd with hu|ha
    · exact hk0 (by simpa [A,natDegree_X_pow_sub_C] using natDegree_eq_zero_of_isUnit hu)
    · have ha' : (X^m-C g).natDegree ≤ A.natDegree :=
        natDegree_le_of_dvd ha.dvd (monic_X_pow_sub_C b hk0).ne_zero
      simp [A] at ha'
      nlinarith [Nat.mul_le_mul_right k hprime.two_le]
  · intro h
    apply (monic_X_pow_sub_C g hn).irreducible_iff_natDegree.mpr
    constructor
    · intro e
      have d := congrArg natDegree e
      simp [hn] at d
    · intro f q hf hq eqf
      have ds := congrArg natDegree eqf
      rw [hf.natDegree_mul hq,natDegree_X_pow_sub_C] at ds
      by_contra! hnz
      have fd : f∣X^m-C g := ⟨q,eqf.symm⟩
      obtain ⟨c,e⟩ := norm_identity hf fd
      obtain ⟨p,prime,dvd,b,hb⟩ := power_of_norm_identity (by omega) (by omega) (by omega) e
      exact h p prime dvd b hb
end PlaneBinomial

theorem OMA.solution : type_of% @OMA.S_mo_179231.main := PlaneBinomial.binomial_irreducible_iff
