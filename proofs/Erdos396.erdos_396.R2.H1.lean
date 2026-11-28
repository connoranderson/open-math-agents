import OMAReductions.R_Erdos396_erdos_396_R2
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pomerance proved the single-shift governor comparison in Theorem 4 of
Divisors of the middle binomial coefficient, and small-prime concentration in
Lemma 2: https://math.dartmouth.edu/~carlp/catalan4.pdf . Justin Dehorty
formalized the small-prime barrier for witness searches in
https://github.com/jdehorty/erdos396 . This proof treats the product jointly
and gives an elementary digit-block estimate for fixed prime powers. -/

namespace Erdos396Window
open Nat

abbrev v (p a : ℕ) := a.factorization p

private theorem val_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (p : ℕ) :
    v p (x*y) = v p x+v p y := by
  simp [v,Nat.factorization_mul hx hy]

private theorem val_step (m p : ℕ) :
    v p (m+1) + v p (centralBinom (m+1)) =
      v p (2*(2*m+1)) + v p (centralBinom m) := by
  have eq := congrArg (v p) (Nat.succ_mul_centralBinom_succ m)
  simpa only [val_mul (Nat.succ_ne_zero m) (Nat.centralBinom_pos _).ne',
    val_mul (show 2*(2*m+1)≠0 by positivity) (Nat.centralBinom_pos _).ne'] using eq

/-- Prime divisors above twice the window length have unchanged central-binomial
valuation when one moves from their unique block multiple to the endpoint. -/
theorem large_stable {p k t : ℕ} (hp : p.Prime) (hk : 2*k < p) (ht : p ∣ t) (i : ℕ)
    (hi : i ≤ k) : v p (centralBinom (t+i)) = v p (centralBinom t) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hp₂ : ¬p ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    have hl₁ : ¬p ∣ (t+i)+1 := by
      intro h
      rw [Nat.add_assoc] at h
      have := Nat.le_of_dvd (by omega : 0 < i+1) ((Nat.dvd_add_iff_right ht).mpr h)
      omega
    have hl₂ : ¬p ∣ 2*(2*(t+i)+1) := by
      intro h
      rcases hp.dvd_mul.mp h with h|h
      · exact hp₂ h
      · have h' : p ∣ 2*t+(2*i+1) := by convert h using 1; omega
        have := Nat.le_of_dvd (by omega : 0 < 2*i+1)
          ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right ht 2)).mpr h')
        omega
    have eq := val_step (t+i) p
    rw [show v p (t+i+1)=0 from Nat.factorization_eq_zero_of_not_dvd hl₁,
      show v p (2*(2*(t+i)+1))=0 from Nat.factorization_eq_zero_of_not_dvd hl₂,
      zero_add,zero_add] at eq
    exact eq.trans (ih (by omega))

private theorem unique_large {n k p i j : ℕ} (hk : k < n) (hp : k < p)
    (hi : i ≤ k) (hj : j ≤ k) (h₁ : p ∣ n-i) (h₂ : p ∣ n-j) : i=j := by
  have directed (a b : ℕ) (ha : a ≤ k) (hb : b ≤ k) (lt : a < b) (h₁ : p ∣ n-a) (h₂ : p ∣ n-b) : False := by
    have diff : p ∣ b-a := by
      convert Nat.dvd_sub h₁ h₂ using 1; omega
    have := Nat.le_of_dvd (by omega : 0 < b-a) diff
    omega
  exact le_antisymm (le_of_not_gt (fun h => directed j i hj hi h h₂ h₁))
    (le_of_not_gt (fun h => directed i j hi hj h h₁ h₂))

theorem val_window {n k : ℕ} (hn : k < n) (p : ℕ) :
    v p (n.descFactorial (k+1)) = ∑ i ∈ Finset.range (k+1), v p (n-i) := by
  simp only [v,Nat.descFactorial_eq_prod_range]
  rw [Nat.factorization_prod (fun i hi => by
    have := Finset.mem_range.mp hi
    omega)]
  simp

theorem large_target {n k p : ℕ} (hn : k < n) (hp : p.Prime) (hbig : 2*k < p) :
    v p (n.descFactorial (k+1)) ≤ v p (centralBinom n) ↔
      ∀ i ≤ k, v p (n-i) ≤ v p (centralBinom (n-i)) := by
  by_cases h : ∃ i ≤ k, p ∣ n-i
  · obtain ⟨i,hi,hpdiv⟩ := h
    have hother (j : ℕ) (hj : j ≤ k) (hne : j≠i) : v p (n-j)=0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hjd => hne (unique_large hn (by omega) hj hi hjd hpdiv))
    have eqw : v p (n.descFactorial (k+1)) = v p (n-i) := by
      rw [val_window hn,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
      intro j hj hne
      exact hother j (by have := Finset.mem_range.mp hj; omega) hne
    have hstable := large_stable hp hbig hpdiv i hi
    rw [Nat.sub_add_cancel (by omega)] at hstable
    rw [eqw,hstable]
    exact ⟨fun h j hj => by by_cases eq : j=i; · simpa [eq] using h
                            · rw [hother j hj eq]; exact Nat.zero_le _, fun h => h i hi⟩
  · have hzero (j : ℕ) (hj : j ≤ k) : v p (n-j)=0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hdiv => h ⟨j,hj,hdiv⟩)
    rw [val_window hn,Finset.sum_eq_zero (fun j hj => hzero j (by have := Finset.mem_range.mp hj; omega))]
    exact ⟨fun _ j hj => by rw [hzero j hj]; exact Nat.zero_le _,fun _ => Nat.zero_le _⟩


end Erdos396Window

namespace Erdos396Window
open Finset

private theorem remainder_last {s t : ℕ} (hs : 0 < s) (ht : s ∣ t+1) : t%s=s-1 := by
  have h := Nat.mod_eq_zero_of_dvd ht
  rw [Nat.add_mod] at h
  by_cases eq : s=1
  · simp [eq,Nat.mod_one]
  have hrem := Nat.mod_lt t hs
  have h₁ : 1 % s=1 := Nat.mod_eq_of_lt (by omega)
  rw [h₁] at h
  by_contra! hne
  rw [Nat.mod_eq_of_lt (by omega)] at h
  omega

/-- A complete run of r maximal base-p digits, at any position, forces r
separate carries when the number is doubled. -/
theorem carries_of_ones {n p r j : ℕ} (hp : p.Prime)
    (h : p^r ∣ n/(p^r)^j+1) : r ≤ n.centralBinom.factorization p := by
  let a := r*j
  let B := max (Nat.log p (n+n)) (a+r)+1
  have hx : (p^r)^j = p^a := by simp [a,pow_mul]
  rw [hx] at h
  have term (i : ℕ) (hi : 0 < i) (hr : i ≤ r) :
      p^(a+i) ≤ n%p^(a+i) + n%p^(a+i) := by
    have d := (pow_dvd_pow p hr).trans h
    have rem := remainder_last (pow_pos hp.pos i) d
    have two : 2 ≤ p^i := (hp.two_le.trans (Nat.le_self_pow (by omega) _))
    have scale : p^a*p^i ≤ p^a*((p^i-1)+(p^i-1)) := Nat.mul_le_mul_left _ (by omega)
    rw [pow_add,Nat.mod_mul,rem]
    rw [Nat.mul_add] at scale
    exact scale.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  have incl : Ico (a+1) (a+r+1) ⊆ (Ico 1 B).filter (fun i => p^i ≤ n%p^i+n%p^i) := by
    intro i hi
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hi
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨by omega,by dsimp [B]; omega⟩,?_⟩
    have := term (i-a) (by omega) (by omega)
    simpa only [Nat.add_sub_of_le (by omega : a ≤ i)] using this
  have hcard := Finset.card_le_card incl
  rw [Nat.card_Ico] at hcard
  have hr : a+r+1-(a+1)=r := by omega
  rw [hr] at hcard
  have hbound : Nat.log p (n+n) < B := by dsimp [B]; omega
  simpa only [Nat.centralBinom,two_mul,Nat.factorization_choose' hp hbound] using hcard

/-- Integers whose lowest L radix-b blocks avoid the maximal block. -/
private def allowed (b : ℕ) (tops : Finset ℕ) : ℕ → Finset ℕ
  | 0 => tops
  | L+1 => ((allowed b tops L) ×ˢ range (b-1)).image (fun t => b*t.1+t.2)

private theorem allowed_card (b L : ℕ) (tops : Finset ℕ) :
    (allowed b tops L).card ≤ tops.card*(b-1)^L := by
  induction L with
  | zero => simp [allowed]
  | succ L ih =>
    calc
      _ ≤ ((allowed b tops L) ×ˢ range (b-1)).card := card_image_le
      _ = (allowed b tops L).card*(b-1) := by simp
      _ ≤ _ := by rw [pow_succ,←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ih

private theorem allowed_mem {b : ℕ} (hb : 0 < b) (L n : ℕ) (tops : Finset ℕ)
    (ht : n/b^L ∈ tops) (havoid : ∀ j < L, ¬b ∣ n/b^j+1) : n ∈ allowed b tops L := by
  induction L generalizing n with
  | zero => simpa [allowed] using ht
  | succ L ih =>
    have hrem : n%b < b-1 := by
      have hmax := Nat.mod_lt n hb
      by_contra! h
      have bad := havoid 0 (by omega)
      simp only [pow_zero,Nat.div_one] at bad
      apply bad
      have eq : n%b+1=b := by omega
      apply Nat.dvd_of_mod_eq_zero
      rw [←Nat.mod_add_mod,eq,Nat.mod_self]
    have hq : n/b ∈ allowed b tops L := by
      apply ih
      · simpa only [Nat.div_div_eq_div_mul,←pow_succ'] using ht
      · intro j hj
        simpa only [Nat.div_div_eq_div_mul,←pow_succ'] using havoid (j+1) (by omega)
    apply mem_image.mpr
    exact ⟨(n/b,n%b),mem_product.mpr ⟨hq,mem_range.mpr hrem⟩,Nat.div_add_mod _ _⟩

/-- An explicit finite upper bound for failure of any fixed prime power to
divide the central binomial coefficient, using constant-size digit blocks. -/
theorem low_valuation_count (p r L N : ℕ) (hp : p.Prime) :
    ((range N).filter (fun n => n.centralBinom.factorization p < r)).card ≤
      (N/(p^r)^L+1)*(p^r-1)^L := by
  let tops := range (N/(p^r)^L+1)
  calc
    _ ≤ (allowed (p^r) tops L).card := by
      apply card_le_card
      intro n hn
      obtain ⟨hn,hlow⟩ := mem_filter.mp hn
      apply allowed_mem (pow_pos hp.pos _) L n tops
      · apply mem_range.mpr
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (mem_range.mp hn)))
      · intro j hj good
        exact Nat.not_le_of_lt hlow (carries_of_ones hp good)
    _ ≤ tops.card*(p^r-1)^L := allowed_card _ _ _
    _ = _ := by simp [tops]
end Erdos396Window
namespace Erdos396Window
open Finset Nat

noncomputable def count (P : ℕ → Prop) (N : ℕ) : ℕ := by
  classical exact ((range N).filter P).card

/-- A natural-number formulation of zero asymptotic density. -/
def Sparse (P : ℕ → Prop) : Prop :=
  ∀ C : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, C * count P N ≤ N

private theorem binomial_growth (d j : ℕ) : (d+j)*d^j ≤ d*(d+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ ≤ ((d+j)*d^j)*(d+1) := by rw [pow_succ]; nlinarith [Nat.zero_le (j*d^j)]
      _ ≤ (d*(d+1)^j)*(d+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ,Nat.mul_assoc]

private theorem block_decay (b C : ℕ) (hb : 2 ≤ b) :
    2*C*(b-1)^(2*C*(b-1)) ≤ b^(2*C*(b-1)) := by
  let d := b-1
  let L := 2*C*d
  have hd : 0 < d := by dsimp [d]; omega
  have h := binomial_growth d L
  have h' : d*(2*C*d^L) ≤ d*(d+1)^L := by
    calc
      _ = L*d^L := by dsimp [L]; ring
      _ ≤ (d+L)*d^L := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
      _ ≤ _ := h
  have eq : b=d+1 := by dsimp [d]; omega
  simpa only [←eq] using Nat.le_of_mul_le_mul_left h' hd

/-- For each fixed prime power, failing its divisibility test for the central
binomial coefficient is a set of natural density zero. -/
theorem sparse_low (p r : ℕ) (hp : p.Prime) :
    Sparse (fun n => n.centralBinom.factorization p < r) := by
  classical
  intro C
  by_cases hr : r=0
  · subst r
    exact ⟨0,fun N _ => by simp [count]⟩
  let b := p^r
  have hb : 2 ≤ b := hp.two_le.trans (Nat.le_self_pow (by omega) _)
  let L := 2*C*(b-1)
  let M := b^L
  have hM : 0 < M := pow_pos (by omega : 0 < b) _
  refine ⟨M,?_⟩
  intro N hN
  let Q := N/M
  have hQ : 1 ≤ Q := (Nat.le_div_iff_mul_le hM).mpr (by simpa using hN)
  have hc := low_valuation_count p r L N hp
  have hcount : count (fun n => n.centralBinom.factorization p < r) N ≤ (Q+1)*(b-1)^L := by
    unfold count
    convert hc
  have hA : 2*C*(b-1)^L ≤ M := block_decay b C hb
  calc
    _ ≤ C*((Q+1)*(b-1)^L) := Nat.mul_le_mul_left _ hcount
    _ ≤ C*((Q+Q)*(b-1)^L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = Q*(2*C*(b-1)^L) := by ring
    _ ≤ Q*M := Nat.mul_le_mul_left _ hA
    _ ≤ N := Nat.div_mul_le_self _ _

end Erdos396Window
namespace Erdos396Window
open Finset Nat

theorem count_eq (P : ℕ→Prop) [DecidablePred P] (N : ℕ) :
    count P N = ((range N).filter P).card := congrArg Finset.card (filter_congr_decidable _ _ _)

private def rate (C : ℕ) (P : ℕ → Prop) := ∃ N₀ : ℕ, ∀ N ≥ N₀, C*count P N ≤ N

private theorem count_mono {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) (N : ℕ) :
    count P N ≤ count Q N := by
  classical
  apply card_le_card
  intro n hn
  obtain ⟨hn,hp⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hn,h n hp⟩

private theorem count_union {P Q : ℕ → Prop} (N : ℕ) :
    count (fun n => P n ∨ Q n) N ≤ count P N + count Q N := by
  classical
  rw [count_eq (fun n => P n ∨ Q n),count_eq P,count_eq Q]
  apply le_trans _ (card_union_le ((range N).filter P) ((range N).filter Q))
  apply card_le_card
  intro n hn
  obtain ⟨hn,hpq⟩ := mem_filter.mp hn
  exact mem_union.mpr (hpq.elim (fun h => Or.inl (mem_filter.mpr ⟨hn,h⟩)) (fun h => Or.inr (mem_filter.mpr ⟨hn,h⟩)))

private theorem rate_or {P Q : ℕ → Prop} {C : ℕ} (hp : rate (2*C) P) (hq : rate (2*C) Q) :
    rate C (fun n => P n ∨ Q n) := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  refine ⟨max a b,fun n hn => ?_⟩
  have e₁ := ha n (by omega)
  have e₂ := hb n (by omega)
  have h := Nat.mul_le_mul_left C (count_union (P:=P) (Q:=Q) n)
  rw [Nat.mul_add] at h
  rw [Nat.mul_assoc] at e₁ e₂
  omega

private theorem rate_mono {P Q : ℕ→Prop} {C : ℕ} (h : ∀ n, P n → Q n) (rq : rate C Q) :
    rate C P := by
  obtain ⟨a,ha⟩ := rq
  exact ⟨a,fun n hn => (Nat.mul_le_mul_left C (count_mono h n)).trans (ha n hn)⟩

private theorem count_shift (P : ℕ→Prop) (i N : ℕ) :
    count (fun n => P (n-i)) N ≤ i + count P N := by
  classical
  let src := (range N).filter P
  have h : ((range N).filter (fun n => P (n-i))) ⊆ range i ∪ src.image (fun x => x+i) := by
    intro n hn
    obtain ⟨hn,hP⟩ := mem_filter.mp hn
    apply mem_union.mpr
    by_cases hi : n < i
    · exact Or.inl (mem_range.mpr hi)
    · exact Or.inr (mem_image.mpr ⟨n-i,mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hn; omega),hP⟩,by omega⟩)
  calc
    _ ≤ _ := card_le_card h
    _ ≤ (range i).card+(src.image (fun x => x+i)).card := card_union_le _ _
    _ ≤ _ := by rw [card_range]; exact Nat.add_le_add_left card_image_le _

private theorem rate_shift {P : ℕ → Prop} (i C : ℕ) (hp : rate (2*C) P) :
    rate C (fun n => P (n-i)) := by
  obtain ⟨a,ha⟩ := hp
  refine ⟨max a (2*C*i),fun N hN => ?_⟩
  have h := Nat.mul_le_mul_left C (count_shift P i N)
  rw [Nat.mul_add] at h
  have bound := ha N (by omega)
  have hi : 2*C*i ≤ N := by omega
  rw [Nat.mul_assoc] at hi bound
  omega

private theorem count_dvd (d N : ℕ) :
    count (fun n => d ∣ n) N ≤ N/d+1 := by
  classical
  rw [count_eq]
  let T := range (N/d+1)
  have h : ((range N).filter (fun n => d ∣ n)) ⊆ T.image (fun q => q*d) := by
    intro n hn
    obtain ⟨hn,dn⟩ := mem_filter.mp hn
    exact mem_image.mpr ⟨n/d,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (mem_range.mp hn)))),
      Nat.div_mul_cancel dn⟩
  calc
    _ ≤ (T.image (fun q => q*d)).card := card_le_card h
    _ ≤ T.card := card_image_le
    _ = _ := card_range _

private theorem rate_multiples {d C : ℕ} (hd : 0 < d) (hC : 2*C ≤ d) : rate C (fun n => d ∣ n) := by
  refine ⟨d,fun N hN => ?_⟩
  have hq : 1 ≤ N/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hN)
  calc
    _ ≤ C*(N/d+1) := Nat.mul_le_mul_left _ (count_dvd d N)
    _ ≤ C*(N/d+N/d) := Nat.mul_le_mul_left _ (by omega)
    _ = (N/d)*(2*C) := by ring
    _ ≤ (N/d)*d := Nat.mul_le_mul_left _ hC
    _ ≤ N := Nat.div_mul_le_self _ _

/-- The scaled p-valuation of any fixed translate of n exceeds that of a
central binomial coefficient at any other fixed translate on a zero-density set. -/
theorem sparse_local_compare (p A i j : ℕ) (hp : p.Prime) :
    Sparse (fun n => v p (centralBinom (n-j)) < A * v p (n-i)) := by
  intro C
  let T := 8*C+1
  have hpow : 8*C ≤ p^T := (show 8*C ≤ 2^T by have := Nat.lt_two_pow_self (n:=T); dsimp [T] at *; omega).trans
    (Nat.pow_le_pow_left hp.two_le _)
  have high : rate (2*C) (fun n => p^T ∣ n-i) :=
    rate_shift i _ (rate_multiples (pow_pos hp.pos _) (by omega))
  have low : rate (2*C) (fun n => v p (centralBinom (n-j)) < A*T) :=
    rate_shift j _ (sparse_low p (A*T) hp _)
  apply rate_mono (Q:=fun n => p^T ∣ n-i ∨ v p (centralBinom (n-j)) < A*T) _ (rate_or high low)
  intro n h
  by_cases div : p^T ∣ n-i
  · exact Or.inl div
  · have hn : n-i ≠ 0 := fun e => div (e ▸ dvd_zero _)
    have hv : v p (n-i) < T := lt_of_not_ge (fun h => div ((hp.pow_dvd_iff_le_factorization hn).mpr h))
    exact Or.inr (lt_of_lt_of_le h (Nat.mul_le_mul_left A hv.le))

private theorem sparse_mono {P Q : ℕ→Prop} (h : ∀n, P n → Q n) (hQ : Sparse Q) : Sparse P :=
  fun C => rate_mono h (hQ C)

private theorem sparse_union {P Q : ℕ→Prop} (hP : Sparse P) (hQ : Sparse Q) :
    Sparse (fun n => P n ∨ Q n) := fun C => rate_or (hP (2*C)) (hQ (2*C))

private theorem sparse_bounded (k : ℕ) : Sparse (fun n => n ≤ k) := by
  classical
  intro C
  refine ⟨C*(k+1),fun N hN => ?_⟩
  have b : count (fun t => t ≤ k) N ≤ (range (k+1)).card := by
    rw [count_eq]
    apply card_le_card
    intro t ht
    exact mem_range.mpr (by have := (mem_filter.mp ht).2; omega)
  rw [card_range] at b
  exact (Nat.mul_le_mul_left _ b).trans hN

private theorem sparse_finset {α : Type*} (S : Finset α) (P : α → ℕ → Prop)
    (h : ∀ a ∈ S, Sparse (P a)) : Sparse (fun n => ∃ a ∈ S, P a n) := by
  classical
  induction S using Finset.induction_on with
  | empty => apply sparse_mono (Q:=fun n => n ≤ 0) _ (sparse_bounded 0); simp
  | @insert a S ha ih =>
    have h₁ := h a (mem_insert_self _ _)
    have h₂ := ih (fun i hi => h i (mem_insert_of_mem hi))
    apply sparse_mono _ (sparse_union h₁ h₂)
    intro n hmem
    obtain ⟨i,hi,hit⟩ := hmem
    rcases mem_insert.mp hi with rfl|hi
    · exact Or.inl hit
    · exact Or.inr ⟨i,hi,hit⟩

private theorem window_of_comparison {n k : ℕ} (hn : k < n)
    (h : ∀ p ≤ 2*k, p.Prime → ∀ i ≤ k, ∀ j ≤ k,
      (k+1)*v p (n-i) ≤ v p (centralBinom (n-j))) :
    n.descFactorial (k+1) ∣ n.centralBinom ↔ ∀i ≤ k, n-i ∣ (n-i).centralBinom := by
  have e (p : ℕ) (hp : p.Prime) :
      v p (n.descFactorial (k+1)) ≤ v p (centralBinom n) ↔
        ∀ i ≤ k, v p (n-i) ≤ v p (centralBinom (n-i)) := by
    by_cases hle : p ≤ 2*k
    · have hsmall := h p hle hp
      have all (i : ℕ) (hi : i ≤ k) : v p (n-i) ≤ v p (centralBinom (n-i)) :=
        (Nat.le_mul_of_pos_left _ (by omega : 0 < k+1)).trans (hsmall i hi i hi)
      have multi : (k+1)*v p (n.descFactorial (k+1)) ≤ (k+1)*v p (centralBinom n) := by
        rw [val_window hn,Finset.mul_sum]
        calc
          _ ≤ ∑ _i ∈ range (k+1), v p (centralBinom n) := by
            apply sum_le_sum
            intro i hi
            simpa using hsmall i (by have := mem_range.mp hi; omega) 0 (Nat.zero_le _)
          _ = _ := by simp
      exact ⟨fun _ => all, fun _ => Nat.le_of_mul_le_mul_left multi (by omega)⟩
    · exact large_target hn hp (by omega)
  have hw : n.descFactorial (k+1)≠0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
  constructor
  · intro hd i hi
    apply (Nat.factorization_le_iff_dvd (by omega) (centralBinom_pos _).ne').mp
    intro p
    by_cases hp : p.Prime
    · exact (e p hp).mp ((Nat.factorization_le_iff_dvd hw (centralBinom_pos _).ne').mpr hd p) i hi
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
  · intro hg
    apply (Nat.factorization_le_iff_dvd hw (centralBinom_pos _).ne').mp
    intro p
    by_cases hp : p.Prime
    · exact (e p hp).mpr (fun i hi => (Nat.factorization_le_iff_dvd (by omega) (centralBinom_pos _).ne').mpr (hg i hi) p)
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

/-- The full descending-window test and the run of individual governor numbers
disagree on a set of asymptotic density zero, for every fixed window length. -/
theorem sparse_governor_disagreement (k : ℕ) :
    Sparse (fun n => ¬(n.descFactorial (k+1) ∣ n.centralBinom ↔ ∀i ≤ k,n-i ∣ (n-i).centralBinom)) := by
  classical
  let S := (range (2*k+1)).filter Nat.Prime
  let I := range (k+1)
  let B := fun p i j n => v p (centralBinom (n-j)) < (k+1)*v p (n-i)
  have bad : Sparse (fun n => ∃ p ∈ S, ∃ i ∈ I, ∃ j ∈ I, B p i j n) := by
    apply sparse_finset
    intro p hp
    apply sparse_finset
    intro i _
    apply sparse_finset
    intro j _
    exact sparse_local_compare p (k+1) i j (mem_filter.mp hp).2
  apply sparse_mono _ (sparse_union (sparse_bounded k) bad)
  intro n h
  by_cases hn : n ≤ k
  · exact Or.inl hn
  · apply Or.inr
    by_contra! hlocal
    apply h
    apply window_of_comparison (by omega)
    intro p hp hp' i hi j hj
    exact le_of_not_gt (hlocal p (mem_filter.mpr ⟨mem_range.mpr (by omega),hp'⟩) i (mem_range.mpr (by omega)) j (mem_range.mpr (by omega)))

end Erdos396Window

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2.H1 := by
  classical
  intro k C
  obtain ⟨N₀,h⟩ := Erdos396Window.sparse_governor_disagreement k C
  refine ⟨N₀,fun N hN => ?_⟩
  have bound := h N hN
  rw [Erdos396Window.count_eq] at bound
  exact bound
