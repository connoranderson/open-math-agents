import OMAStatements.S_mo_235585

namespace OMA.S_mo_235585
open Finset
open scoped ENNReal

private lemma advance_comm {n : ℕ} (x : Quota n) (A B : Finset (Fin n)) :
    advance (advance x A) B = advance (advance x B) A := by
  funext i
  simp only [advance,Nat.sub_sub,add_comm]

private lemma trans_comm {n : ℕ} (v w : Law n) : Function.Commute (trans v) (trans w) := by
  intro f
  funext x
  change (∑ A,v A*∑ B,w B*f (advance (advance x A) B)) =
    ∑ B,w B*∑ A,v A*f (advance (advance x B) A)
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  apply sum_congr rfl
  intro A _
  rw [advance_comm]; ring

private lemma trans_mono {n : ℕ} {w : Law n} (h : ∀ A,0 ≤ w A) :
    Monotone (trans w) := by
  intro f g hfg x
  exact sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hfg _) (h _)

private lemma survival_nonneg {n : ℕ} {w : Law n} (hw : ∀ A,0 ≤ w A)
    (t : ℕ) (x : Quota n) : 0 ≤ survival w t x := by
  have h : (0 : Quota n → ℝ) ≤ miss := by intro y; simp [miss]; split <;> norm_num
  have h0 : trans w 0=0 := by ext; simp [trans]
  have H := ((trans_mono hw).iterate t h) x
  simpa [survival,Function.iterate_fixed h0] using H

private lemma tail_le {n : ℕ} {v w : Law n} (hv : ∀ A,0 ≤ v A) (hw : ∀ A,0 ≤ w A)
    (h : trans v miss ≤ trans w miss) (t : ℕ) :
    survival v t ≤ survival w t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    have h1 := trans_mono hv ih
    change (trans v)^[t+1] miss ≤ (trans w)^[t+1] miss
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply]
    refine h1.trans ?_
    change trans v ((trans w)^[t] miss) ≤ _
    rw [((trans_comm v w).iterate_right t) miss]
    exact (trans_mono hw).iterate t h

private lemma thin_prob {n : ℕ} {w : Law n} (hw : probability w)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : probability (thin p w) := by
  constructor
  · intro A
    unfold thin
    split_ifs <;> nlinarith [mul_nonneg hp (hw.1 A)]
  · simp [thin,sum_add_distrib,← mul_sum,hw.2]

private lemma failure_coverage {n : ℕ} (x : Quota n) (w : Law n) (hw : probability w)
    (h : ∀ i, x i ≤ 1) :
    trans w miss x = 1-coverage w (univ.filter (fun i => 0 < x i)) := by
  let D := univ.filter (fun i => 0 < x i)
  have hc (A : Finset (Fin n)) : advance x A=0 ↔ D⊆A := by
    constructor
    · intro H i hi
      have he := congrFun H i
      simp only [advance,Pi.zero_apply] at he
      have hx := (mem_filter.mp hi).2
      by_contra hn
      simp [hn] at he
      omega
    · intro HH
      funext i
      have hi := h i
      change x i - (if i∈A then 1 else 0)=0
      by_cases ha : i∈A
      · simp [ha]; omega
      · have hn : ¬ 0 < x i := fun hh => ha (HH (mem_filter.mpr ⟨mem_univ _,hh⟩))
        simp [ha]; omega
  change trans w miss x=1-coverage w D
  apply eq_sub_of_add_eq
  rw [← hw.2,trans,coverage,sum_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro A _
  simp only [miss,hc]
  split_ifs <;> ring

private lemma cash_test {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {v w : Law n} (hv : probability v) (hw : probability w)
    (h : ∀ D : Finset (Fin n), D.Nonempty → coverage w D ≤ p*coverage v D) :
    trans (thin p v) miss ≤ trans w miss := by
  intro x
  by_cases bound : ∀ i,x i ≤ 1
  · rw [failure_coverage x _ (thin_prob hv hp hp1) bound,failure_coverage x w hw bound]
    apply sub_le_sub_left
    let D := univ.filter (fun i => 0 < x i)
    change coverage w D ≤ coverage (thin p v) D
    rcases D.eq_empty_or_nonempty with hD|hD
    · rw [hD]; simp [coverage,hw.2,(thin_prob hv hp hp1).2]
    · have hh : ¬D⊆∅ := by simpa using hD.ne_empty
      simpa [coverage,thin,sum_add_distrib,← mul_sum,hh] using h D hD
  · push Not at bound
    obtain ⟨i,hi⟩ := bound
    have hno (A : Finset (Fin n)) : advance x A ≠ 0 := by
      intro hh
      have h := congrFun hh i
      simp only [advance,Pi.zero_apply] at h
      split at h <;> omega
    simp [trans,miss,hno,hw.2,(thin_prob hv hp hp1).2]

private lemma ksets {n k : ℕ} :
    (univ.filter (fun A : Finset (Fin n) => A.card=k)) = (univ : Finset (Fin n)).powersetCard k := by
  ext A
  simp

private lemma uniform_prob {n k : ℕ} (hk : k ≤ n) : probability (uniform n k) := by
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  refine ⟨fun A => by unfold uniform; split_ifs <;> positivity,?_⟩
  unfold uniform
  rw [← sum_filter,ksets]
  simp [hc.ne']

private lemma uniform_coverage {n k : ℕ} (D : Finset (Fin n)) (hk : k ≤ n) :
    coverage (uniform n k) D = (k.choose D.card : ℝ)/(n.choose D.card : ℝ) := by
  have hd : D.card ≤ n := by simpa using card_le_univ D
  have hn : (0:ℝ) < n.choose D.card := by exact_mod_cast Nat.choose_pos hd
  have hk' : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  unfold coverage uniform
  rw [← sum_filter,filter_filter]
  have he : (univ.filter (fun A : Finset (Fin n) => D⊆A ∧ A.card=k)) =
      ((univ : Finset (Fin n)).powersetCard k).filter (D⊆·) := by ext A; simp [and_comm]
  rw [he]
  by_cases h : D.card ≤ k
  · rw [sum_const,card_filter_powersetCard_subset D univ k (subset_univ _) h]
    simp only [card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div]
    apply (div_eq_div_iff hk'.ne' hn.ne').2
    have hh := (Nat.choose_mul (n := n) h).symm
    exact_mod_cast (by simpa only [mul_comm] using hh : (n-D.card).choose (k-D.card)*n.choose D.card = k.choose D.card*n.choose k)
  · have he' : ((univ : Finset (Fin n)).powersetCard k).filter (D⊆·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A HA
      have H := mem_filter.mp HA
      have hh := card_le_card H.2
      rw [(mem_powersetCard.mp H.1).2] at hh
      exact h hh
    rw [he',sum_empty,Nat.choose_eq_zero_of_lt (by omega : k < D.card)]
    simp

private lemma coverage_bound {n k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) (hl : l ≤ n)
    (D : Finset (Fin n)) (hD : D.Nonempty) :
    coverage (uniform n k) D ≤ ((k:ℝ)/l)*coverage (uniform n l) D := by
  have hd := card_pos.mpr hD
  obtain ⟨d,he⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (lt_of_lt_of_le hk hkl).ne'
  rw [uniform_coverage D (hkl.trans hl),uniform_coverage D hl,he]
  have h1 := Nat.add_one_mul_choose_eq a d
  have h2 := Nat.add_one_mul_choose_eq b d
  have hm := Nat.choose_le_choose d (show a≤b by omega)
  have hh : (b+1)*(a+1).choose (d+1) ≤ (a+1)*(b+1).choose (d+1) := by
    refine Nat.le_of_mul_le_mul_left (c := d+1) ?_ (by omega)
    calc
      (d+1)*((b+1)*(a+1).choose (d+1)) = (b+1)*((a+1)*a.choose d) := by rw [h1]; ring
      _ ≤ (a+1)*((b+1)*b.choose d) := by simpa only [mul_left_comm] using Nat.mul_le_mul_left (b+1) (Nat.mul_le_mul_left (a+1) hm)
      _ = (d+1)*((a+1)*(b+1).choose (d+1)) := by rw [h2]; ring
  have hb : (0:ℝ) < b+1 := by positivity
  simp only [Nat.cast_succ]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  exact_mod_cast (by simpa only [mul_comm ((a+1).choose (d+1)) _] using hh : (a+1).choose (d+1)*(b+1) ≤ (a+1)*(b+1).choose (d+1))

private noncomputable def transition {n : ℕ} (w : Law n) : Module.End ℝ (Quota n → ℝ) where
  toFun := trans w
  map_add' f g := by ext x; simp [trans,mul_add,sum_add_distrib]
  map_smul' r f := by ext x; simp [trans,Finset.mul_sum,mul_left_comm]

private lemma thin_transition {n : ℕ} (p : ℝ) (w : Law n) :
    transition (thin p w) = p • transition w + (1-p) • 1 := by
  ext f x
  change (∑ A,((if A=∅ then 1-p else 0)+p*w A)*f (advance x A)) = p*trans w f x+(1-p)*f x
  have h : advance x ∅=x := by ext; simp [advance]
  simp [add_mul,sum_add_distrib,ite_mul,h,trans,mul_sum,add_comm,mul_assoc]

private def mass (p : ℝ) (t j : ℕ) := (t.choose j:ℝ)*p^j*(1-p)^(t-j)

private lemma mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (t j : ℕ) :
    0 ≤ mass p t j := by unfold mass; positivity

private lemma thin_expansion {n : ℕ} (w : Law n) (p : ℝ) (t : ℕ) (x : Quota n) :
    survival (thin p w) t x = ∑ j ∈ range (t+1), mass p t j * survival w j x := by
  have comm := ((Commute.one_right (transition w)).smul_left p).smul_right (1-p)
  unfold survival
  change ((⇑(transition (thin p w)))^[t] miss) x = _
  rw [← Module.End.pow_apply]
  rw [thin_transition,comm.add_pow,LinearMap.sum_apply,Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  rw [← (Nat.cast_commute (t.choose j) _).eq,smul_pow,smul_pow,one_pow]
  simp [Module.End.mul_apply,Module.End.pow_apply,transition,mass,mul_comm,mul_left_comm,mul_assoc]

private lemma mass_column {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (j : ℕ) :
    (∑' t : ℕ, ENNReal.ofReal (mass p t j)) = ENNReal.ofReal p⁻¹ := by
  have hn : ‖1-p‖ < 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)]; linarith
  have hs := (hasSum_choose_mul_geometric_of_norm_lt_one j hn).mul_right (p^j)
  have he : HasSum (fun t : ℕ => mass p (t+j) j) p⁻¹ := by
    have heq : 1/(1-(1-p))^(j+1)*p^j=p⁻¹ := by rw [sub_sub_cancel,pow_succ]; field_simp
    rw [heq] at hs
    apply hs.congr_fun
    intro t
    simp [mass]; ring
  have hz : (∑ t ∈ range j, mass p t j)=0 := by
    apply sum_eq_zero
    intro t ht
    simp [mass,Nat.choose_eq_zero_of_lt (mem_range.mp ht)]
  have hall : HasSum (fun t : ℕ => mass p t j) p⁻¹ := by
    apply (hasSum_nat_add_iff' j).mp
    simpa [hz] using he
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => mass_nonneg hp.le hp1 t j) hall.summable,hall.tsum_eq]

private lemma thin_series {n : ℕ} {w : Law n} (hw : probability w) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (x : Quota n) :
    (∑' t : ℕ, ENNReal.ofReal (survival (thin p w) t x)) =
    ENNReal.ofReal p⁻¹ * ∑' j : ℕ, ENNReal.ofReal (survival w j x) := by
  let F (t j : ℕ) := ENNReal.ofReal (mass p t j)*ENNReal.ofReal (survival w j x)
  have row (t : ℕ) : ENNReal.ofReal (survival (thin p w) t x) = ∑' j : ℕ, F t j := by
    rw [tsum_eq_sum (s := range (t+1)) (fun j hj => by
      have hh : t < j := by have := mem_range.not.mp hj; omega
      simp [F,mass,Nat.choose_eq_zero_of_lt hh])]
    rw [thin_expansion,ENNReal.ofReal_sum_of_nonneg
      (fun j _ => mul_nonneg (mass_nonneg hp.le hp1 t j) (survival_nonneg hw.1 j x))]
    exact sum_congr rfl fun j _ => ENNReal.ofReal_mul (mass_nonneg hp.le hp1 t j)
  simp_rw [row]
  rw [ENNReal.tsum_comm]
  simp only [F,ENNReal.tsum_mul_right,mass_column hp hp1,ENNReal.tsum_mul_left]

private def amount {n : ℕ} (x : Quota n) : ℝ := ∑ i,(x i:ℝ)

private lemma advance_amount {n : ℕ} (x : Quota n) (i : Fin n) (hi : 0 < x i) (A : Finset (Fin n)) :
    amount (advance x A)+(if i∈A then 1 else 0) ≤ amount x := by
  have h (j : Fin n) : ((advance x A j:ℕ):ℝ) + (if j=i then if i∈A then 1 else 0 else 0) ≤ x j := by
    by_cases hji : j=i
    · subst j
      by_cases hA : i∈A <;> simp [advance,hA,Nat.cast_sub (Nat.succ_le_of_lt hi)]
    · simp only [if_neg hji,add_zero]
      exact_mod_cast Nat.sub_le (x j) _
  simpa [amount,sum_add_distrib] using sum_le_sum (s := univ) (fun j _ => h j)

private lemma uniform_drift {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (x : Quota n) :
    (k:ℝ)*miss x + trans (uniform n k) (fun y => (n:ℝ)*amount y) x ≤ (n:ℝ)*amount x := by
  have hw := uniform_prob hkn
  have hn : (0:ℝ) < n := by exact_mod_cast hk.trans_le hkn
  by_cases hx : x=0
  · subst x
    simp [miss,trans,advance,amount]
  · have hi : ∃ i, 0 < x i := by
      by_contra! hh
      exact hx (funext fun i => Nat.eq_zero_of_le_zero (hh i))
    obtain ⟨i,hi⟩ := hi
    have hs : (∑ A,uniform n k A*(if i∈A then 1 else 0)) = (k:ℝ)/n := by
      have h := uniform_coverage (k := k) ({i}:Finset (Fin n)) hkn
      simpa [coverage,sum_filter,mul_ite] using h
    have h := sum_le_sum (s := univ) (fun A _ => mul_le_mul_of_nonneg_left (advance_amount x i hi A) (hw.1 A))
    simp only [mul_add,sum_add_distrib,hs,← sum_mul,hw.2,one_mul] at h
    have hh := mul_le_mul_of_nonneg_left h hn.le
    have hc : (n:ℝ)*((k:ℝ)/n)=k := by field_simp
    simp only [trans,miss,if_neg hx,mul_one]
    rw [show (∑ A,uniform n k A*((n:ℝ)*amount (advance x A))) =
      n*(∑ A,uniform n k A*amount (advance x A)) by simp [mul_sum,mul_left_comm]]
    linarith

private lemma finite_paid {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (x : Quota n) :
    paid (uniform n k) k x ≤ ENNReal.ofReal ((n:ℝ)*∑ i,(x i:ℝ)) := by
  let w := uniform n k
  have hw := uniform_prob hkn
  have bound (h : ℕ) (y : Quota n) : (∑ t ∈ range h,(k:ℝ)*survival w t y) ≤ (n:ℝ)*amount y := by
    induction h generalizing y with
    | zero => simp [amount]; positivity
    | succ h ih =>
      rw [sum_range_succ']
      have hh : (∑ t ∈ range h,(k:ℝ)*survival w (t+1) y) =
          trans w (fun z => ∑ t ∈ range h,(k:ℝ)*survival w t z) y := by
        simp only [survival,Function.iterate_succ_apply',trans,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro A _
        apply sum_congr rfl
        intro t _
        ring
      rw [hh]
      rw [add_comm]
      calc
        _ ≤ (k:ℝ)*miss y + trans w (fun z => (n:ℝ)*amount z) y := by
          apply add_le_add_right
          exact (trans_mono hw.1 ih) y
        _ ≤ _ := uniform_drift hk hkn y
  unfold paid
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_of_sum_range_le
  intro h
  have hk0 : 0≤(k:ℝ) := by positivity
  simp_rw [← ENNReal.ofReal_mul hk0]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg hk0 (survival_nonneg hw.1 t x))]
  exact ENNReal.ofReal_le_ofReal (bound h x)

private lemma price_compare {n : ℕ} {v w : Law n} (hv : probability v) (hw : probability w)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ D : Finset (Fin n), D.Nonempty → coverage w D ≤ (a/b)*coverage v D)
    (x : Quota n) : paid v b x ≤ paid w a x := by
  have hb := ha.trans_le hab
  have hp : 0 < a/b := div_pos ha hb
  have hp1 : a/b ≤ 1 := (div_le_one hb).mpr hab
  have ht := tail_le (thin_prob hv hp.le hp1).1 hw.1 (cash_test hp.le hp1 hv hw h)
  have hh : (∑' t : ℕ, ENNReal.ofReal (survival (thin (a/b) v) t x)) ≤
      ∑' t : ℕ, ENNReal.ofReal (survival w t x) :=
    ENNReal.tsum_le_tsum fun t => ENNReal.ofReal_le_ofReal (ht t x)
  rw [thin_series hv hp hp1] at hh
  have hl := mul_le_mul_of_nonneg_left hh (show 0 ≤ ENNReal.ofReal a from zero_le)
  rw [← mul_assoc,← ENNReal.ofReal_mul ha.le] at hl
  have e : a*(a/b)⁻¹ = b := by field_simp
  rwa [e] at hl

private def want {n : ℕ} (D : Finset (Fin n)) (x : Quota n) : ℝ :=
  if ∀ i∈D, 0 < x i then 1 else 0

private noncomputable def avoidance {n : ℕ} (w : Law n) (D : Finset (Fin n)) : ℝ :=
  ∑ A ∈ univ.filter (Disjoint D),w A

private lemma want_step {n : ℕ} (w : Law n) (D : Finset (Fin n)) (x : Quota n)
    (hx : ∀ i,x i≤1) : trans w (want D) x = avoidance w D * want D x := by
  unfold trans avoidance
  rw [sum_mul,sum_filter]
  apply sum_congr rfl
  intro A _
  rw [want,want]
  have he : (∀ i∈D,0 < advance x A i) ↔ Disjoint D A ∧ ∀ i∈D,0 < x i := by
    simp only [Finset.disjoint_left]
    constructor
    · intro h
      constructor
      · intro i hi hA
        have hh := h i hi
        simp [advance,hA,Nat.sub_eq_zero_of_le (hx i)] at hh
      · intro i hi
        exact (h i hi).trans_le (Nat.sub_le _ _)
    · rintro ⟨hd,hs⟩ i hi
      simpa [advance,hd hi] using hs i hi
  simp only [he]
  split_ifs <;> simp_all

private lemma truncated (n : ℕ) (i j : Fin n) (w : Law n) (t : ℕ) (x : Quota n)
    (hb : ∀ a,x a≤1) (hs : ∀ a,a≠i → a≠j → x a=0) :
    survival w t x = avoidance w {i}^t * want {i} x + avoidance w {j}^t * want {j} x -
      avoidance w {i,j}^t * want {i,j} x := by
  induction t generalizing x with
  | zero =>
    simp only [survival,Function.iterate_zero,pow_zero,one_mul,id_eq]
    have h0 : x=0 ↔ x i=0 ∧ x j=0 := by
      constructor
      · rintro rfl; simp
      · rintro ⟨h1,h2⟩
        funext a
        by_cases h : a=i
        · simpa [h] using h1
        by_cases h' : a=j
        · simpa [h'] using h2
        exact hs a h h'
    by_cases hi : 0 < x i <;> by_cases hj : 0 < x j <;>
      simp_all [miss,want,Nat.pos_iff_ne_zero]
  | succ t ih =>
    rw [survival,Function.iterate_succ_apply']
    change (∑ A,w A*survival w t (advance x A)) = _
    have H (A) := ih (advance x A) (fun a => (Nat.sub_le _ _).trans (hb a))
      (fun a h1 h2 => by simp [advance,hs a h1 h2])
    simp_rw [H,mul_sub,mul_add]
    rw [sum_sub_distrib,sum_add_distrib]
    have factor (c : ℝ) (D : Finset (Fin n)) :
        (∑ A,w A*(c*want D (advance x A))) = c*(avoidance w D*want D x) := by
      rw [← want_step _ _ _ hb,trans,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [factor,factor,factor]
    ring

private lemma uniform_avoids {n k : ℕ} (D : Finset (Fin n)) :
    avoidance (uniform n k) D = ((n-D.card).choose k:ℝ)/(n.choose k:ℝ) := by
  unfold avoidance uniform
  rw [← sum_filter,filter_filter]
  have he : (univ.filter (fun A : Finset (Fin n) => Disjoint D A ∧ A.card=k)) = Dᶜ.powersetCard k := by
    ext A
    simp [subset_compl_iff_disjoint_left]
  rw [he,sum_const,card_powersetCard,card_compl]
  simp [div_eq_mul_inv]

private lemma uniform_size {n k : ℕ} (hk : k≤n) : meanSize (uniform n k) = k := by
  rw [meanSize]
  calc
    _ = ∑ A,uniform n k A*(k:ℝ) := by
      apply sum_congr rfl
      intro A _
      by_cases h : A.card=k <;> simp [uniform,h]
    _ = _ := by rw [← sum_mul,(uniform_prob hk).2,one_mul]

private lemma mix_avoid (s : ℕ) (D : Finset (Fin 4)) :
    avoidance (mixedFour s) D =
    (((4-D.card).choose s:ℝ)/((4:ℕ).choose s:ℝ) + ((4-D.card).choose 4:ℝ)/((4:ℕ).choose 4:ℝ))/2 := by
  rw [← uniform_avoids D,← uniform_avoids D]
  simp [mixedFour,avoidance,← sum_div,sum_add_distrib]

private lemma mix_prob {s : ℕ} (hs : s≤4) : probability (mixedFour s) := by
  refine ⟨fun A => div_nonneg (add_nonneg ((uniform_prob hs).1 A) ((uniform_prob le_rfl).1 A)) (by norm_num),?_⟩
  simp [mixedFour,← sum_div,sum_add_distrib,(uniform_prob hs).2,(uniform_prob (le_rfl : 4≤4)).2]

private lemma mix_size {s : ℕ} (hs : s≤4) : meanSize (mixedFour s) = ((s:ℝ)+4)/2 := by
  simp only [meanSize,mixedFour,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]
  change (meanSize (uniform 4 s)+meanSize (uniform 4 4))/2 = _
  rw [uniform_size hs,uniform_size (le_rfl : 4≤4)]
  norm_num

private lemma finite_series {n : ℕ} (w : Law n) (hw : probability w) (x : Quota n)
    (c z : ℝ) (hc : 0≤c) (h : HasSum (fun t => survival w t x) z) :
    paid w c x = ENNReal.ofReal (c*z) := by
  rw [paid,← ENNReal.ofReal_tsum_of_nonneg (fun t => survival_nonneg hw.1 t x) h.summable,
    h.tsum_eq,ENNReal.ofReal_mul hc]

private lemma random_price (s : ℕ) (hs : s=1 ∨ s=2) :
    paid (mixedFour s) (meanSize (mixedFour s)) pairRequest =
    ENNReal.ofReal (if s=1 then 14/3 else 52/11) := by
  have H (t : ℕ) := truncated 4 0 1 (mixedFour s) t pairRequest
    (fun a => by simp [pairRequest]; split <;> omega)
    (fun a h h' => by simp [pairRequest,h,h'])
  have hh (t : ℕ) : survival (mixedFour s) t pairRequest =
      (if s=1 then (3/8:ℝ) else 1/4)^t+(if s=1 then (3/8:ℝ) else 1/4)^t-
      (if s=1 then (1/4:ℝ) else 1/12)^t := by
    rcases hs with rfl|rfl <;>
      norm_num [mix_avoid,want,pairRequest,Finset.forall_mem_insert,Nat.choose] at H ⊢ <;> exact H t
  rcases hs with rfl|rfl
  · have h := ((hasSum_geometric_of_lt_one (r := (3/8:ℝ)) (by norm_num) (by norm_num)).add
      (hasSum_geometric_of_lt_one (r := (3/8:ℝ)) (by norm_num) (by norm_num))).sub
      (hasSum_geometric_of_lt_one (r := (1/4:ℝ)) (by norm_num) (by norm_num))
    have h' : HasSum (fun t => survival (mixedFour 1) t pairRequest) (28/15) := by
      simp_rw [hh]; norm_num at h ⊢; exact h
    rw [mix_size (by decide : 1≤4),finite_series _ (mix_prob (by decide)) _ _ _ (by norm_num) h']
    norm_num
  · have h := ((hasSum_geometric_of_lt_one (r := (1/4:ℝ)) (by norm_num) (by norm_num)).add
      (hasSum_geometric_of_lt_one (r := (1/4:ℝ)) (by norm_num) (by norm_num))).sub
      (hasSum_geometric_of_lt_one (r := (1/12:ℝ)) (by norm_num) (by norm_num))
    have h' : HasSum (fun t => survival (mixedFour 2) t pairRequest) (52/33) := by
      simp_rw [hh]; norm_num at h ⊢; exact h
    rw [mix_size (by decide : 2≤4),finite_series _ (mix_prob (by decide)) _ _ _ (by norm_num) h']
    norm_num

private lemma bias_prob : probability biasedSingle := by
  refine ⟨fun A => by unfold biasedSingle; split_ifs <;> norm_num,?_⟩
  norm_num [biasedSingle,sum_add_distrib]

private lemma bias_size : meanSize biasedSingle=1 := by
  norm_num [meanSize,biasedSingle,add_mul,sum_add_distrib,ite_mul]

private lemma bias_avoid : avoidance biasedSingle ({0} : Finset (Fin 2))=1/4 := by
  norm_num [avoidance,biasedSingle,sum_add_distrib,Finset.disjoint_left]

private lemma target_price {w : Law 2} (hw : probability w) (c z : ℝ) (hc : 0≤c) (hz : 0≤z)
    (hz' : z<1) (he : avoidance w {0}=z) :
    paid w c firstRequest = ENNReal.ofReal (c*(1-z)⁻¹) := by
  apply finite_series w hw _ _ _ hc
  apply (hasSum_geometric_of_lt_one hz hz').congr_fun
  intro t
  have h := truncated 2 0 1 w t firstRequest
    (fun a => by simp [firstRequest]; split <;> omega)
    (fun a h _ => by simp [firstRequest,h])
  simpa [want,firstRequest,he,Finset.forall_mem_insert] using h

private lemma bias_price : paid biasedSingle (meanSize biasedSingle) firstRequest = ENNReal.ofReal (4/3) ∧
    paid (uniform 2 2) 2 firstRequest = ENNReal.ofReal 2 := by
  rw [bias_size,target_price bias_prob _ (1/4) (by norm_num) (by norm_num) (by norm_num) bias_avoid,
    target_price (uniform_prob (le_rfl : 2≤2)) _ 0 (by norm_num) le_rfl (by norm_num)
      (by norm_num [uniform_avoids,Nat.choose])]
  norm_num

end OMA.S_mo_235585
open OMA.S_mo_235585 in
theorem OMA.solution : type_of% @OMA.S_mo_235585.main := by
  refine ⟨?_,?_,?_,bias_price⟩
  · intro n k l hk hkl hl x
    exact ⟨price_compare (uniform_prob hl) (uniform_prob (hkl.trans hl)) (by exact_mod_cast hk)
      (by exact_mod_cast hkl) (coverage_bound hk hkl hl) x,finite_paid hk (hkl.trans hl) x⟩
  · intro n v w hv hw a b ha hab h x
    have hp := div_pos ha (ha.trans_le hab)
    have h1 := (div_le_one (ha.trans_le hab)).mpr hab
    exact ⟨price_compare hv hw ha hab h x,fun t => tail_le (thin_prob hv hp.le h1).1 hw.1
      (cash_test hp.le h1 hv hw h) t x⟩
  · exact ⟨by simpa using random_price 1 (Or.inl rfl),by simpa using random_price 2 (Or.inr rfl)⟩
