import OMAStatements.S_mo_294123

/-! A left null vector would yield two low-degree polynomials and a
certificate vanishing at the squared parameters and their conjugates.
Overlapping nodes contribute twice, which forces the certificate to vanish. -/


namespace OMA.S_mo_294123
open Polynomial

noncomputable def certificate (A B : ℂ[X]) : ℂ[X] :=
  A*A.map (starRingEnd ℂ) - X*(B*B.map (starRingEnd ℂ))

lemma cert_zero (A B : ℂ[X]) (h : certificate A B=0) : A=0 ∧ B=0 := by
  change A*A.map (starRingEnd ℂ) - X*(B*B.map (starRingEnd ℂ))=0 at h
  rw [sub_eq_zero] at h
  by_cases hA : A=0
  · refine ⟨hA,?_⟩
    simpa [hA] using h.symm
  by_cases hB : B=0
  · simp [hB,hA] at h
  have hAm : A.map (starRingEnd ℂ)≠0 := by simpa using hA
  have hBm : B.map (starRingEnd ℂ)≠0 := by simpa using hB
  have hd := congrArg natDegree h
  rw [natDegree_mul hA hAm,natDegree_mul X_ne_zero (mul_ne_zero hB hBm),
    natDegree_mul hB hBm,natDegree_X,natDegree_map_eq_of_injective (starRingEnd ℂ).injective,
    natDegree_map_eq_of_injective (starRingEnd ℂ).injective] at hd
  omega

lemma cert_degree {n : ℕ} (A B : ℂ[X]) (hA : A.degree<n) (hB : B.degree<n) :
    (certificate A B).degree < ↑(2*n) := by
  apply (degree_sub_le ..).trans_lt
  apply max_lt
  · by_cases h : A=0
    · simp only [h,Polynomial.map_zero,mul_zero,degree_zero]
      exact WithBot.bot_lt_coe _
    have hn := (natDegree_lt_iff_degree_lt h).mpr hA
    rw [degree_mul,degree_map_eq_of_injective (starRingEnd ℂ).injective,degree_eq_natDegree h,
      ← Nat.cast_add]
    exact_mod_cast (by omega : A.natDegree+A.natDegree<2*n)
  · by_cases h : B=0
    · simp only [h,Polynomial.map_zero,mul_zero,degree_zero]
      exact WithBot.bot_lt_coe _
    have hn := (natDegree_lt_iff_degree_lt h).mpr hB
    rw [degree_mul,degree_mul,degree_X,degree_map_eq_of_injective (starRingEnd ℂ).injective,
      degree_eq_natDegree h,← Nat.cast_add]
    exact_mod_cast (by omega : 1+(B.natDegree+B.natDegree)<2*n)

end OMA.S_mo_294123

namespace OMA.S_mo_294123
open Polynomial

lemma many_roots {n : ℕ} (t : Fin n → ℂ) (ht : Function.Injective t)
    (P : ℂ[X]) (hP : P ≠ 0) (h₁ : ∀ i, P.IsRoot (t i))
    (h₂ : ∀ i, P.IsRoot (star (t i)))
    (h₃ : ∀ i j, t i = star (t j) → 2 ≤ P.rootMultiplicity (t i)) :
    2*n ≤ P.natDegree := by
  classical
  let a := Finset.univ.map (⟨t,ht⟩ : Fin n ↪ ℂ)
  let b := Finset.univ.map (⟨fun i => star (t i),star_injective.comp ht⟩ : Fin n ↪ ℂ)
  have h : a.val+b.val ≤ P.roots := by
    apply Multiset.le_iff_count.mpr
    intro z
    rw [Multiset.count_add, Polynomial.count_roots]
    by_cases ha : z ∈ a
    · rw [Multiset.count_eq_one_of_mem a.nodup ha]
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
      change 1+b.val.count (t i) ≤ P.rootMultiplicity (t i)
      by_cases hb : t i ∈ b
      · rw [Multiset.count_eq_one_of_mem b.nodup hb]
        obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hb
        exact h₃ i j hj.symm
      · rw [Multiset.count_eq_zero.mpr hb, add_zero]
        exact Polynomial.rootMultiplicity_pos'.mpr ⟨hP,h₁ i⟩
    · rw [Multiset.count_eq_zero.mpr ha, zero_add]
      by_cases hb : z ∈ b
      · rw [Multiset.count_eq_one_of_mem b.nodup hb]
        obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hb
        exact Polynomial.rootMultiplicity_pos'.mpr ⟨hP,h₂ j⟩
      · rw [Multiset.count_eq_zero.mpr hb]
        exact Nat.zero_le _
  have hc := (Multiset.card_le_card h).trans (Polynomial.card_roots' P)
  simpa [a,b, ← Finset.card_def, two_mul] using hc

end OMA.S_mo_294123

namespace OMA.S_mo_294123

open Polynomial

private lemma eval_conjugated (A : ℂ[X]) (t : ℂ) :
    (A.map (starRingEnd ℂ)).eval t = star (A.eval (star t)) := by
  simpa using (Polynomial.eval_map_apply (p:=A) (starRingEnd ℂ) (star t))

private lemma cert_val (A B : ℂ[X]) (t : ℂ) :
    (certificate A B).eval t =
      A.eval t * star (A.eval (star t)) - t * (B.eval t * star (B.eval (star t))) := by
  simp [certificate,eval_conjugated]

private lemma cert_symm (A B : ℂ[X]) (t : ℂ) :
    (certificate A B).eval (star t) = star ((certificate A B).eval t) := by
  rw [cert_val,cert_val]
  simp only [star_star,star_sub,star_mul]
  ring

private lemma det_zero (a b d e z C S : ℂ) (hcs : C^2-S^2=1)
    (h₁ : a*C + b*z*S = 0) (h₂ : d*S+e*z*C = 0) : a*d-z^2*(b*e)=0 := by
  have hC : (a*d-z^2*(b*e))*C=0 := by linear_combination d*h₁ - (b*z)*h₂
  have hS : (a*d-z^2*(b*e))*S=0 := by linear_combination a*h₂ - (e*z)*h₁
  by_contra hn
  obtain rfl := (mul_eq_zero.mp hC).resolve_left hn
  obtain rfl := (mul_eq_zero.mp hS).resolve_left hn
  norm_num at hcs

private lemma change_sign (a b z w : ℂ) (x : ℝ) (h : z^2=w^2)
    (hs : a*Complex.sinh (w*x)+b*w*Complex.cosh (w*x)=0) :
    a*Complex.sinh (z*x)+b*z*Complex.cosh (z*x)=0 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
  · rwa [he]
  · rw [he,neg_mul,Complex.sinh_neg,Complex.cosh_neg]
    linear_combination -hs

private lemma both_zero (a b z : ℂ) (x : ℝ) (hz : z ≠ 0)
    (hc : a*Complex.cosh (z*x)+b*z*Complex.sinh (z*x)=0)
    (hs : a*Complex.sinh (z*x)+b*z*Complex.cosh (z*x)=0) : a=0 ∧ b=0 := by
  let C := Complex.cosh (z*x)
  let S := Complex.sinh (z*x)
  have hcs : C^2-S^2=1 := Complex.cosh_sq_sub_sinh_sq _
  change a*C+b*z*S=0 at hc
  change a*S+b*z*C=0 at hs
  have h₁ : a*(C^2-S^2)=0 := by linear_combination C*hc-S*hs
  have h₂ : b*z*(C^2-S^2)=0 := by linear_combination C*hs-S*hc
  rw [hcs,mul_one] at h₁ h₂
  exact ⟨h₁,(mul_eq_zero.mp h₂).resolve_right hz⟩

private lemma conjugate_sinh (z : ℂ) (x : ℝ) :
    star (Complex.sinh (star z*x))=Complex.sinh (z*x) := by
  change (starRingEnd ℂ) (Complex.sinh ((starRingEnd ℂ) z*x))=_
  rw [← Complex.sinh_conj]
  simp

private lemma conjugate_cosh (z : ℂ) (x : ℝ) :
    star (Complex.cosh (star z*x))=Complex.cosh (z*x) := by
  change (starRingEnd ℂ) (Complex.cosh ((starRingEnd ℂ) z*x))=_
  rw [← Complex.cosh_conj]
  simp

lemma no_kernel {n : ℕ} (k : Fin n → ℂ) (x : ℝ) (hk : ∀ i, k i ≠ 0)
    (hi : Function.Injective (fun i => k i ^ 2)) (A B : ℂ[X])
    (hA : A.degree < n) (hB : B.degree < n)
    (hc : ∀ i, A.eval (k i^2)*Complex.cosh (k i*x) + B.eval (k i^2)*k i*Complex.sinh (k i*x)=0)
    (hs : ∀ i, A.eval ((star (k i))^2)*Complex.sinh (star (k i)*x) +
      B.eval ((star (k i))^2)*star (k i)*Complex.cosh (star (k i)*x)=0) :
    A=0 ∧ B=0 := by
  apply cert_zero
  by_contra hP
  have h₁ (i : Fin n) : (certificate A B).IsRoot (k i^2) := by
    change (certificate A B).eval _=0
    rw [cert_val,star_pow]
    have he := congrArg star (hs i)
    simp only [star_add,star_mul,star_star,star_zero,conjugate_sinh,conjugate_cosh] at he
    apply det_zero _ _ _ _ _ _ _ (Complex.cosh_sq_sub_sinh_sq _) (hc i)
    linear_combination he
  have h₂ (i : Fin n) : (certificate A B).IsRoot (star (k i^2)) := by
    change (certificate A B).eval _=0
    rw [cert_symm,show (certificate A B).eval (k i^2)=0 from h₁ i,star_zero]
  have both (i j : Fin n) (he : k i^2=star (k j^2)) :
      A.eval (k i^2)=0 ∧ B.eval (k i^2)=0 := by
    rw [star_pow] at he
    apply both_zero _ _ _ x (hk i) (hc i)
    apply change_sign _ _ _ _ x he
    simpa only [he] using hs j
  have h₃ (i j : Fin n) (he : k i^2=star (k j^2)) :
      2 ≤ (certificate A B).rootMultiplicity (k i^2) := by
    obtain ⟨ha,hb⟩ := both i j he
    have he' : k j^2=star (k i^2) := by rw [he,star_star]
    obtain ⟨ha',hb'⟩ := both j i he'
    let D := X-C (k i^2)
    have da : D ∣ A := dvd_iff_isRoot.mpr ha
    have db : D ∣ B := dvd_iff_isRoot.mpr hb
    have da' : D ∣ A.map (starRingEnd ℂ) := by
      apply dvd_iff_isRoot.mpr
      change (A.map _).eval (k i^2)=0
      rw [eval_conjugated,← he',ha',star_zero]
    have db' : D ∣ B.map (starRingEnd ℂ) := by
      apply dvd_iff_isRoot.mpr
      change (B.map _).eval (k i^2)=0
      rw [eval_conjugated,← he',hb',star_zero]
    apply (le_rootMultiplicity_iff hP).mpr
    change D^2 ∣ A*A.map (starRingEnd ℂ)-X*(B*B.map (starRingEnd ℂ))
    rw [sq]
    exact dvd_sub (mul_dvd_mul da da') ((mul_dvd_mul db db').trans (dvd_mul_left _ _))
  have hh := many_roots (fun i => k i^2) hi (certificate A B) hP h₁ h₂ h₃
  have hd := cert_degree A B hA hB
  rw [degree_eq_natDegree hP] at hd
  exact (not_lt_of_ge hh) (WithBot.coe_lt_coe.mp hd)

end OMA.S_mo_294123

namespace OMA.S_mo_294123
open Polynomial Matrix
open scoped Matrix

lemma matrix_iff {n : ℕ} (k : Fin n → ℂ) (x : ℝ) (hk : ∀ i, k i ≠ 0) :
    (wronskian k x).det ≠ 0 ↔ Function.Injective (fun i => k i ^ 2) := by
  classical
  constructor
  · intro hdet i j heq
    by_contra hij
    apply hdet
    apply Matrix.det_zero_of_column_eq (i:=Sum.inl i) (j:=Sum.inl j) (by simpa using hij)
    intro r
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with e|e
    · cases r <;> simp [wronskian,e]
    · cases r <;> simp [wronskian,e,neg_mul]
  · intro hinj hdet
    obtain ⟨v,hv,hzero⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    let A := ofFn n (fun i => v (Sum.inl i))
    let B := ofFn n (fun i => v (Sum.inr i))
    have E (z a b : ℂ) : A.eval z*a+B.eval z*b =
        (∑ j : Fin n, v (Sum.inl j)*(z^j.val*a)) +
        ∑ j : Fin n, v (Sum.inr j)*(z^j.val*b) := by
      simp [A,B,ofFn_eq_sum_monomial,eval_finsetSum,eval_monomial,Finset.sum_mul,mul_assoc]
    have H (j : Fin n ⊕ Fin n) := congrFun hzero j
    simp only [Matrix.vecMul_apply_eq_sum,Fintype.sum_sum_type,Pi.zero_apply] at H
    have hc (i : Fin n) : A.eval (k i^2)*Complex.cosh (k i*x)+
        B.eval (k i^2)*k i*Complex.sinh (k i*x)=0 := by
      rw [mul_assoc (B.eval _),E]
      simpa only [wronskian,mul_assoc] using H (Sum.inl i)
    have hs (i : Fin n) : A.eval ((star (k i))^2)*Complex.sinh (star (k i)*x)+
        B.eval ((star (k i))^2)*star (k i)*Complex.cosh (star (k i)*x)=0 := by
      rw [mul_assoc (B.eval _),E]
      simpa only [wronskian,mul_assoc] using H (Sum.inr i)
    obtain ⟨hA,hB⟩ := no_kernel k x hk hinj A B (ofFn_degree_lt _) (ofFn_degree_lt _) hc hs
    apply hv
    funext j
    cases j with
    | inl i =>
      have h := congrArg (fun P : ℂ[X] => P.coeff i) hA
      simpa [A,i.isLt] using h
    | inr i =>
      have h := congrArg (fun P : ℂ[X] => P.coeff i) hB
      simpa [B,i.isLt] using h

end OMA.S_mo_294123

theorem OMA.solution : type_of% @OMA.S_mo_294123.main := by
  intro n _ k hk x
  apply OMA.S_mo_294123.matrix_iff k x
  intro i hi
  exact (hk i).1 (by simp [hi])
