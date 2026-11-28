import OMAStatements.S_mo_219517

/-! Sharp digit bound stated by Vesselin Dimitrov in the source comments.
Scaled Hasse derivatives preserve the support and have pairwise distinct
orders of vanishing at the chosen nonzero point. -/

namespace OMA.S_mo_219517
open Polynomial Finset

lemma support_rank {K : Type*} [Field K] {ι : Type*} [Fintype ι] (c : K)
    (v : ι → K[X]) (s : Finset ℕ) (hv : ∀ i, v i ≠ 0)
    (hinj : Function.Injective (fun i => (v i).rootMultiplicity c))
    (hs : ∀ i, (v i).support ⊆ s) : Fintype.card ι ≤ s.card := by
  classical
  let r (i : ι) := (v i).rootMultiplicity c
  let coords (i : ι) (j : s) : K := (v i).coeff j
  have hlin : LinearIndependent K coords := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hsum j
    by_contra hn
    let active := univ.filter (fun i : ι => w i ≠ 0)
    have hj : j ∈ active := by simp [active,hn]
    obtain ⟨i,hi,hmin⟩ := active.exists_min_image r ⟨j,hj⟩
    have hwi : w i ≠ 0 := (mem_filter.mp hi).2
    have hzero : ∑ l : ι, C (w l)*v l=0 := by
      ext k
      simp only [finsetSum_coeff,coeff_C_mul,coeff_zero]
      by_cases hk : k∈s
      · simpa [coords,Finset.sum_apply] using congrFun hsum (⟨k,hk⟩ : s)
      · apply sum_eq_zero
        intro l _
        have hnot : k ∉ (v l).support := fun h => hk (hs l h)
        simp [notMem_support_iff.mp hnot]
    let d := (X-C c)^(r i+1)
    have hdiv : d ∣ ∑ l ∈ univ.erase i, C (w l)*v l := by
      apply Finset.dvd_sum
      intro l hl
      by_cases hlw : w l=0
      · simp [hlw]
      have hli : l ≠ i := (mem_erase.mp hl).1
      have hr : r i < r l := (hmin l (by simp [active,hlw])).lt_of_ne
        (fun h => hli (hinj h).symm)
      exact dvd_mul_of_dvd_right ((le_rootMultiplicity_iff (hv l)).mp hr) _
    have htotal := sum_erase_add (s:=univ) (fun l => C (w l)*v l) (mem_univ i)
    rw [hzero] at htotal
    have hterm : d ∣ C (w i)*v i := by
      rw [show C (w i)*v i = -(∑ l ∈ univ.erase i,C (w l)*v l) by linear_combination htotal]
      exact dvd_neg.mpr hdiv
    have hp : d ∣ C ((w i)⁻¹)*(C (w i)*v i) := dvd_mul_of_dvd_right hterm _
    rw [←mul_assoc,←C_mul,inv_mul_cancel₀ hwi,map_one,one_mul] at hp
    exact (pow_rootMultiplicity_not_dvd (hv i) c) hp
  simpa [Module.finrank_pi] using hlin.fintype_card_le_finrank

end OMA.S_mo_219517

namespace OMA.S_mo_219517

open Polynomial

private lemma translated_derivative {K : Type*} [Field K] (c : K) (f : K[X]) (j k : ℕ) :
    (taylor c (hasseDeriv j f)).coeff k =
      ((k+j).choose j : K) * (taylor c f).coeff (k+j) := by
  have h := DFunLike.congr_fun (hasseDeriv_comp (R:=K) k j) f
  rw [LinearMap.comp_apply] at h
  rw [taylor_coeff,h,taylor_coeff]
  simp [Nat.choose_symm_add (a:=k) (b:=j),nsmul_eq_mul]

private lemma hasse_order {K : Type*} [Field K] (c : K) (f : K[X]) (hf : f ≠ 0)
    (j m : ℕ) (hm : f.rootMultiplicity c = m) (hj : j ≤ m) (hb : (m.choose j : K) ≠ 0) :
    hasseDeriv j f ≠ 0 ∧ (hasseDeriv j f).rootMultiplicity c = m-j := by
  have ht : (taylor c f).natTrailingDegree = m := by
    change (f.comp (X+C c)).natTrailingDegree = m
    rwa [← rootMultiplicity_eq_natTrailingDegree]
  have hcoef : (taylor c f).coeff m ≠ 0 := by
    rw [← ht,coeff_natTrailingDegree_ne_zero]
    exact (taylor_eq_zero c f).not.mpr hf
  have hlead : (taylor c (hasseDeriv j f)).coeff (m-j) ≠ 0 := by
    rw [translated_derivative,Nat.sub_add_cancel hj]
    exact mul_ne_zero hb hcoef
  have hn : taylor c (hasseDeriv j f) ≠ 0 := by
    intro he
    exact hlead (by rw [he,coeff_zero])
  refine ⟨(taylor_eq_zero c _).not.mp hn, ?_⟩
  rw [rootMultiplicity_eq_natTrailingDegree,← taylor_apply]
  apply le_antisymm (natTrailingDegree_le_of_ne_zero hlead)
  apply le_natTrailingDegree hn
  intro k hk
  rw [translated_derivative,coeff_eq_zero_of_lt_natTrailingDegree (show k+j < (taylor c f).natTrailingDegree by omega),mul_zero]

private lemma lifted_support {K : Type*} [Field K] (f : K[X]) (j : ℕ) :
    ((X:K[X])^j * hasseDeriv j f).support ⊆ f.support := by
  intro k hk
  rw [mem_support_iff] at hk ⊢
  contrapose! hk
  rw [coeff_X_pow_mul']
  split_ifs with hj
  · rw [hasseDeriv_coeff,Nat.sub_add_cancel hj,hk,mul_zero]
  · rfl

lemma choose_bound {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (c : K) (hc : c ≠ 0) (f : K[X]) (hf : f ≠ 0) :
    ((Finset.range (f.rootMultiplicity c+1)).filter
      (fun j => ¬ p ∣ (f.rootMultiplicity c).choose j)).card ≤ f.support.card := by
  classical
  let m := f.rootMultiplicity c
  let s := (Finset.range (m+1)).filter (fun j => ¬ p ∣ m.choose j)
  let v (j : ↥s) := (X:K[X])^(j:ℕ) * hasseDeriv (j:ℕ) f
  have h (j : ↥s) : v j ≠ 0 ∧ (v j).rootMultiplicity c = m-j := by
    obtain ⟨hj, hb⟩ := Finset.mem_filter.mp j.property
    have hj' : (j:ℕ) ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcast := (CharP.cast_eq_zero_iff K p _).not.mpr hb
    obtain ⟨hne,ho⟩ := hasse_order c f hf j m rfl hj' hcast
    have hx : (X:K[X])^(j:ℕ) ≠ 0 := pow_ne_zero _ X_ne_zero
    have hroot : ¬((X:K[X])^(j:ℕ)).IsRoot c := by simpa [IsRoot] using pow_ne_zero (j:ℕ) hc
    exact ⟨mul_ne_zero hx hne, by
      dsimp only [v]
      rw [rootMultiplicity_mul (mul_ne_zero hx hne),rootMultiplicity_eq_zero hroot,zero_add,ho]⟩
  have hinj : Function.Injective (fun j : ↥s => (v j).rootMultiplicity c) := by
    intro i j he
    change (v i).rootMultiplicity c = (v j).rootMultiplicity c at he
    rw [(h i).2,(h j).2] at he
    have hi := Finset.mem_range.mp (Finset.mem_filter.mp i.property).1
    have hj := Finset.mem_range.mp (Finset.mem_filter.mp j.property).1
    apply Subtype.ext
    omega
  simpa [s,m] using support_rank c v f.support (fun j => (h j).1) hinj (fun j => lifted_support f j)

end OMA.S_mo_219517

namespace OMA.S_mo_219517
open Finset

private lemma small_digit (p a b : ℕ) (hp : p.Prime) (ha : a<p) :
    (¬ p ∣ a.choose b) ↔ b ≤ a := by
  by_cases hb : b ≤ a
  · simp only [hb, iff_true]
    intro h
    have hf : p ∣ a.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial hb]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    exact (not_le.mpr ha) (hp.dvd_factorial.mp hf)
  · simp [hb, Nat.choose_eq_zero_of_lt (by omega : a<b)]

private lemma digit_split (p m j : ℕ) [Fact p.Prime] :
    (¬ p ∣ m.choose j) ↔ j%p ≤ m%p ∧ ¬ p ∣ (m/p).choose (j/p) := by
  have hp : p.Prime := Fact.out
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=m) (k:=j)
  have e : p ∣ m.choose j ↔ p ∣ (m%p).choose (j%p) * (m/p).choose (j/p) := by
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨h.symm.trans, h.trans⟩
  rw [e, hp.dvd_mul, not_or, small_digit p _ _ hp (Nat.mod_lt _ hp.pos)]

private def good (p m : ℕ) : Finset ℕ := (range (m+1)).filter (fun j => ¬ p ∣ m.choose j)

private lemma card_step (p m : ℕ) [Fact p.Prime] :
    (good p m).card = (m%p+1)*(good p (m/p)).card := by
  have hp : p.Prime := Fact.out
  rw [← card_range (m%p+1), ← card_product]
  apply card_nbij' (fun j : ℕ => (j%p,j/p)) (fun x : ℕ×ℕ => x.1+p*x.2)
  · intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_filter.mp hj
    obtain ⟨h₁,h₂⟩ := (digit_split p m j).mp hj₂
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h₁),mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp hj₁)))), h₂⟩⟩
  · rintro ⟨a,b⟩ hh
    obtain ⟨ha,hb⟩ := mem_product.mp hh
    obtain ⟨hb₀,hb'⟩ := mem_filter.mp hb
    have h₁ : a ≤ m%p := Nat.le_of_lt_succ (mem_range.mp ha)
    have h₂ : b ≤ m/p := Nat.le_of_lt_succ (mem_range.mp hb₀)
    have hap := h₁.trans_lt (Nat.mod_lt m hp.pos)
    have hle : a+p*b ≤ m := by
      calc _ ≤ m%p+p*(m/p) := Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)
           _ = _ := Nat.mod_add_div _ _
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by dsimp; omega), (digit_split _ _ _).mpr ?_⟩
    simpa [Nat.add_mul_mod_self_left, Nat.add_mul_div_left, hp.pos, Nat.mod_eq_of_lt hap,
      Nat.div_eq_of_lt hap] using And.intro h₁ hb'
  · intro j _; exact Nat.mod_add_div _ _
  · rintro ⟨a,b⟩ hh
    have ha := mem_range.mp (mem_product.mp hh).1
    have hap : a<p := lt_of_lt_of_le ha (Nat.mod_lt _ hp.pos)
    simp [Nat.add_mul_mod_self_left, Nat.add_mul_div_left, hp.pos, Nat.mod_eq_of_lt hap,
      Nat.div_eq_of_lt hap]

lemma choose_count (p m : ℕ) [Fact p.Prime] :
    ((Finset.range (m+1)).filter (fun j => ¬ p ∣ m.choose j)).card =
      ((Nat.digits p m).map (fun d => d+1)).prod := by
  change (good p m).card = _
  have hp : p.Prime := Fact.out
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m=0
    · subst m; simp [good, Finset.filter_singleton, hp.not_dvd_one]
    · rw [card_step, Nat.digits_eq_cons_digits_div hp.one_lt hm,
        ih (m/p) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) hp.one_lt)]
      rfl

end OMA.S_mo_219517


namespace OMA.S_mo_219517
open Polynomial

lemma sharp_count {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (m : ℕ) (c : K) (hc : c ≠ 0) : ((X-C c)^m).support.card =
    ((Finset.range (m+1)).filter (fun j => ¬ p ∣ m.choose j)).card := by
  classical
  apply congrArg Finset.card
  ext j
  rw [mem_support_iff,sub_eq_add_neg,← C_neg,coeff_X_add_C_pow]
  by_cases hj : j ≤ m
  · simp [Finset.mem_range, hj,hc,CharP.cast_eq_zero_iff K p]
  · simp [Finset.mem_range,hj,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)]

end OMA.S_mo_219517

theorem OMA.solution : type_of% @OMA.S_mo_219517.main := by
  intro p hp K hK hchar c hc
  constructor
  · intro f hf
    rw [OMA.S_mo_219517.digitBound,← OMA.S_mo_219517.choose_count]
    exact OMA.S_mo_219517.choose_bound p c hc f hf
  · intro m
    refine ⟨Polynomial.rootMultiplicity_X_sub_C_pow c m,?_⟩
    rw [OMA.S_mo_219517.sharp_count p m c hc,OMA.S_mo_219517.choose_count]
    rfl
