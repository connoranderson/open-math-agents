import Mathlib
import FormalConjectures.ErdosProblems.«142»
import SharpOrderedModels

/-!
# A weighted interval comparison for arbitrary finite supports

For any n-element set of integers, a k-AP-free template of t labels among
0,...,n-1, and any nonnegative real weights, some k-AP-free subset carries
at least 7t/(32n) of the weight when n is positive. The theorem is stated
without division, including n=0. The argument chooses a random affine map
to a large prime field, puts guarded bins at the chosen labels, and keeps
a maximum-weight representative of each occupied bin. Two exactly uniform
marginals suffice. The labels preserve every equal pair sum.

Consequently the worst n-point independence number G and the interval
extremal function r satisfy 7*r ≤ 32*G and G ≤ r for each k ≥ 2. Their
admissible four-versus-three exponents coincide. The existence of an
exponent above one half for the event's comparison remains open.

The qualitative comparison is due to Komlós, Sulyok and Szemerédi (1975).
Abbott (1990) and O'Bryant (2013) discuss explicit constants. Semchankau
(arXiv:2010.04490, Theorem 1) obtains 1/4+o(1) on a dense subsequence.
The rounding method is related to Ruzsa's modeling argument and Pach and
Zakharov (Combinatorica, 2025, Proposition 2). This file formalizes the
given finite constant and its weighted form. The real-coordinate extension
uses the companion SharpOrderedModels file. Three interval adapter lemmas
are from Halldon's merged lower.R2 reduction, project PR 3320.
-/

namespace Sparse142.IntervalAdapter
open Erdos142
theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩


lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)


lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  let c : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hnon : c.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprogression
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hprogression)).elim
  have hbound : BddAbove c := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩


end Sparse142.IntervalAdapter

/- Weighted bin occupancy for the two-parameter affine family over a prime field. -/

namespace Sparse142

open Finset

/-- Weight of the heaviest sampled index mapped into the bin, with value zero for an empty bin. -/
def score {n p : ℕ} (w : Fin n → ℕ) (X : Fin n → ZMod p) (B : Finset (ZMod p))
    (u : ZMod p × ZMod p) : ℕ :=
  (Finset.univ.filter (fun i => u.1 * X i + u.2 ∈ B)).sup w

private theorem weighted_bin {ι : Type*} [DecidableEq ι] (H : Finset ι) (w : ι → ℕ) :
    2 * (∑ i ∈ H, w i) ≤ 2 * H.sup w + ∑ i ∈ H, ∑ _j ∈ H.erase i, w i := by
  have pairs : (∑ i ∈ H, ∑ _j ∈ H.erase i, w i) = (H.card-1)*(∑ i ∈ H, w i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    simp [card_erase_of_mem hi]
  rw [pairs]
  have hmax : (∑ i ∈ H, w i) ≤ H.card * H.sup w := by
    simpa using (sum_le_card_nsmul H w (H.sup w) fun i hi => le_sup hi)
  by_cases hlarge : 3 ≤ H.card
  · have hl := Nat.mul_le_mul_right (∑ i ∈ H, w i) (show 2 ≤ H.card-1 by omega)
    omega
  by_cases htwo : H.card = 2
  · rw [htwo] at hmax ⊢
    omega
  · have hsmall : H.card ≤ 1 := by omega
    have hs := hmax.trans (Nat.mul_le_mul_right (H.sup w) hsmall)
    omega

/-- The two images at distinct arguments determine the affine map, including
constant maps when the two prescribed images agree. -/
def affinePairEquiv {F : Type*} [Field F] (x y : F) (h : x ≠ y) : F × F ≃ F × F where
  toFun u := (u.1*x+u.2,u.1*y+u.2)
  invFun v := ((v.1-v.2)/(x-y), v.1-((v.1-v.2)/(x-y))*x)
  left_inv := by
    rintro ⟨a,b⟩
    have hz := sub_ne_zero.mpr h
    apply Prod.ext <;> dsimp <;> field_simp <;> ring
  right_inv := by
    rintro ⟨a,b⟩
    have hz := sub_ne_zero.mpr h
    apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem affine_one_weight {p : ℕ} [Fact p.Prime] (x : ZMod p) (B : Finset (ZMod p))
    (w : ℕ) :
    (∑ u : ZMod p × ZMod p, if u.1*x+u.2 ∈ B then w else 0) = p*B.card*w := by
  have inner (a : ZMod p) : (∑ b : ZMod p, if a*x+b ∈ B then w else 0) = B.card*w := by
    calc
      _ = ∑ b : ZMod p, if b∈B then w else 0 :=
        Equiv.sum_comp (Equiv.addLeft (a*x)) (fun b => if b∈B then w else 0)
      _ = _ := by simp
  rw [Fintype.sum_prod_type]
  simp only [inner, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_id]
  ring

theorem affine_pair_weight {p : ℕ} [Fact p.Prime] (x y : ZMod p) (h : x ≠ y)
    (B : Finset (ZMod p)) (w : ℕ) :
    (∑ u : ZMod p × ZMod p, if u.1*x+u.2 ∈ B ∧ u.1*y+u.2 ∈ B then w else 0) =
      B.card^2*w := by
  calc
    _ = ∑ v : ZMod p × ZMod p, if v.1∈B ∧ v.2∈B then w else 0 :=
      (affinePairEquiv x y h).sum_comp (fun v => if v.1∈B ∧ v.2∈B then w else 0)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      have hi (a : ZMod p) : (∑ b : ZMod p, if a∈B ∧ b∈B then w else 0) =
          if a∈B then B.card*w else 0 := by
        by_cases ha : a∈B <;> simp [ha]
      simp only [hi]
      simp [pow_two, Nat.mul_assoc]

/-- An affine family samples each point p times per bin member and each ordered
pair once per ordered pair of bin members. The heaviest hit retains the mass
which these pair collisions fail to pay for. -/
theorem affine_occupancy {n p : ℕ} [Fact p.Prime] (w : Fin n → ℕ) (X : Fin n → ZMod p)
    (hinj : Function.Injective X) (B : Finset (ZMod p)) :
    2 * p * B.card * (∑ i, w i) ≤ 2 * (∑ u, score w X B u) +
      (n-1) * B.card^2 * (∑ i, w i) := by
  let H (u : ZMod p × ZMod p) := univ.filter (fun i => u.1*X i+u.2∈B)
  let mass (u : ZMod p × ZMod p) := ∑ i ∈ H u, w i
  let pairs (u : ZMod p × ZMod p) := ∑ i : Fin n, ∑ j ∈ univ.erase i,
    if u.1*X i+u.2 ∈ B ∧ u.1*X j+u.2 ∈ B then w i else 0
  have localBound (u) : 2 * mass u ≤ 2 * score w X B u + pairs u := by
    have hp : (∑ i ∈ H u, ∑ _j ∈ (H u).erase i, w i) = pairs u := by
      unfold pairs
      rw [show H u = univ.filter (fun i => u.1*X i+u.2∈B) from rfl, sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : u.1*X i+u.2 ∈ B
      · simp only [hi, if_true, true_and]
        rw [← sum_filter]
        congr 1
        ext j
        simp [and_comm]
      · simp [hi]
    simpa only [mass, score, ← hp] using weighted_bin (H u) w
  have massTotal : (∑ u, mass u) = p*B.card*(∑ i, w i) := by
    unfold mass H
    simp only [sum_filter]
    rw [sum_comm, mul_sum]
    exact sum_congr rfl (fun i _ => affine_one_weight (X i) B (w i))
  have pairTotal : (∑ u, pairs u) = (n-1)*B.card^2*(∑ i, w i) := by
    unfold pairs
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    calc
      _ = ∑ _j ∈ univ.erase i, B.card^2*w i := by
        apply sum_congr rfl
        intro j hj
        exact affine_pair_weight _ _ (fun he => (ne_of_mem_erase hj) (hinj he).symm) B _
      _ = _ := by simp [Nat.mul_assoc]
  have hs := sum_le_sum (s := univ) (fun u _ => localBound u)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, massTotal, pairTotal] at hs
  simpa only [Nat.mul_assoc] using hs

end Sparse142

/- Guard intervals separate both a residue's bin and the sum of two bin indices. -/

namespace Sparse142

def bin (p m j : ℕ) : Finset (ZMod p) :=
  (Finset.range m).image (fun e => ((2*m*j+e : ℕ) : ZMod p))

private theorem coord_lt {m n j e : ℕ} (hj : j < n) (he : e < m) :
    2*m*j+e < 2*m*n := by
  have h := Nat.mul_le_mul_left (2*m) (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ] at h
  omega

private theorem guard_bound {p n m : ℕ} (hp : 4*n*m ≤ p) : 2*m*n + 2*m*n ≤ p := by
  convert hp using 1
  ring

theorem bin_card {p n m j : ℕ} (_hm : 0 < m) (hp : 4*n*m ≤ p) (hj : j < n) :
    (bin p m j).card = m := by
  unfold bin
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb he
  have ha' := coord_lt hj (Finset.mem_range.mp ha)
  have hb' := coord_lt hj (Finset.mem_range.mp hb)
  have hc := guard_bound hp
  have he' := congrArg ZMod.val he
  change ((2*m*j+a : ℕ) : ZMod p).val = ((2*m*j+b : ℕ) : ZMod p).val at he'
  rw [ZMod.val_natCast_of_lt (by omega : 2*m*j+a < p),
    ZMod.val_natCast_of_lt (by omega : 2*m*j+b < p)] at he'
  omega

theorem bin_index {p n m j : ℕ} {v : ZMod p} (hm : 0 < m) (hp : 4*n*m ≤ p)
    (hj : j < n) (hv : v ∈ bin p m j) : v.val / (2*m) = j := by
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
  have he' := Finset.mem_range.mp he
  have hl := coord_lt hj he'
  have hc := guard_bound hp
  rw [ZMod.val_natCast_of_lt (by omega : 2*m*j+e < p), Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt (by omega : e < 2*m), Nat.add_zero]

theorem bin_disjoint {p n m j k : ℕ} (hm : 0 < m) (hp : 4*n*m ≤ p)
    (hj : j < n) (hk : k < n) (hne : j ≠ k) : Disjoint (bin p m j) (bin p m k) := by
  exact Finset.disjoint_left.mpr fun _ hv hw =>
    hne ((bin_index hm hp hj hv).symm.trans (bin_index hm hp hk hw))

theorem bin_sum_index {p n m j k : ℕ} {u v : ZMod p} (hm : 0 < m) (hp : 4*n*m ≤ p)
    (hj : j < n) (hk : k < n) (hu : u ∈ bin p m j) (hv : v ∈ bin p m k) :
    (u+v).val / (2*m) = j+k := by
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hv
  have he' := Finset.mem_range.mp he
  have hf' := Finset.mem_range.mp hf
  have h₁ := coord_lt hj he'
  have h₂ := coord_lt hk hf'
  have hc := guard_bound hp
  have hadd : 2*m*j+e+(2*m*k+f) = 2*m*(j+k)+(e+f) := by ring
  rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega : 2*m*j+e+(2*m*k+f) < p), hadd,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : e+f < 2*m), Nat.add_zero]

theorem bin_add_indices {p n m j₁ j₂ j₃ j₄ : ℕ} {v₁ v₂ v₃ v₄ : ZMod p}
    (hm : 0 < m) (hp : 4*n*m ≤ p) (hj₁ : j₁ < n) (hj₂ : j₂ < n)
    (hj₃ : j₃ < n) (hj₄ : j₄ < n) (hv₁ : v₁ ∈ bin p m j₁) (hv₂ : v₂ ∈ bin p m j₂)
    (hv₃ : v₃ ∈ bin p m j₃) (hv₄ : v₄ ∈ bin p m j₄) (heq : v₁+v₂ = v₃+v₄) :
    j₁+j₂ = j₃+j₄ := by
  rw [← bin_sum_index hm hp hj₁ hj₂ hv₁ hv₂, heq, bin_sum_index hm hp hj₃ hj₄ hv₃ hv₄]

end Sparse142

namespace Sparse142

/-- Select one representative of maximum weight from each nonempty fibre. -/
theorem select_maxima {n : ℕ} (w : Fin n → ℕ) (T : Finset ℕ)
    (C : ℕ → Finset (Fin n))
    (hd : ∀ j ∈ T, ∀ l ∈ T, j ≠ l → Disjoint (C j) (C l)) :
    ∃ S : Finset (Fin n), ∃ label : Fin n → ℕ,
      Set.InjOn label (S : Set (Fin n)) ∧
      (∀ i ∈ S, label i ∈ T ∧ i ∈ C (label i)) ∧
      (∑ i ∈ S, w i) = ∑ j ∈ T, (C j).sup w := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨∅, fun _ => 0, by simp [Set.InjOn], by simp, by simp⟩
  | @insert j T hj ih =>
    have hd' : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (C a) (C b) :=
      fun a ha b hb => hd a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    obtain ⟨S, f, hi, hf, hs⟩ := ih hd'
    by_cases he : (C j).Nonempty
    · obtain ⟨x, hx, hmax⟩ := Finset.exists_mem_eq_sup (C j) he w
      have hxS : x ∉ S := by
        intro h
        obtain ⟨hl, hc⟩ := hf x h
        exact Finset.disjoint_left.mp
          (hd j (Finset.mem_insert_self ..) (f x) (Finset.mem_insert_of_mem hl)
            (fun e => hj (e ▸ hl))) hx hc
      let g (y : Fin n) := if y = x then j else f y
      have h_old {y : Fin n} (hy : y ∈ S) : g y = f y :=
        if_neg (fun e : y = x => hxS (e ▸ hy))
      have h_new : g x = j := if_pos rfl
      refine ⟨insert x S, g, ?_, ?_, ?_⟩
      · intro y hy z hz heq
        by_cases yx : y = x
        · subst y
          by_cases zx : z = x
          · exact zx.symm
          · have hzS := (Finset.mem_insert.mp hz).resolve_left zx
            rw [h_new, h_old hzS] at heq
            exact (hj (heq ▸ (hf z hzS).1)).elim
        · have hyS := (Finset.mem_insert.mp hy).resolve_left yx
          by_cases zx : z = x
          · subst z
            rw [h_old hyS, h_new] at heq
            exact (hj (heq ▸ (hf y hyS).1)).elim
          · have hzS := (Finset.mem_insert.mp hz).resolve_left zx
            exact hi hyS hzS ((h_old hyS).symm.trans (heq.trans (h_old hzS)))
      · intro y hy
        rcases Finset.mem_insert.mp hy with hxy | hyS
        · subst y
          rw [h_new]
          exact ⟨Finset.mem_insert_self .., hx⟩
        · rw [h_old hyS]
          exact ⟨Finset.mem_insert_of_mem (hf y hyS).1, (hf y hyS).2⟩
      · rw [Finset.sum_insert hxS, Finset.sum_insert hj, hs, hmax]
    · refine ⟨S, f, hi, fun y hy => ⟨Finset.mem_insert_of_mem (hf y hy).1, (hf y hy).2⟩, ?_⟩
      simpa [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_insert hj] using hs

end Sparse142

namespace Sparse142

/-- A length-`k` progression in `S`, in either orientation, with nonzero step. -/
def HasAP (k : ℕ) (S : Set ℤ) : Prop :=
  ∃ a d : ℤ, d ≠ 0 ∧ ∀ i : Fin k, a + i.val * d ∈ S

/-- An injective map preserving additive quadruples sends genuine arithmetic
progressions to genuine arithmetic progressions of the same length. -/
theorem hasAP_image {k : ℕ} (hk : 2 ≤ k) (S : Finset ℤ) (f : ℤ → ℤ)
    (hinj : Set.InjOn f (S : Set ℤ))
    (hadd : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a + b = c + d → f a + f b = f c + f d) :
    HasAP k (S : Set ℤ) → HasAP k (f '' (S : Set ℤ)) := by
  rintro ⟨a, d, hd, h⟩
  have h0 : a ∈ S := by simpa using h ⟨0, by omega⟩
  have h1 : a + d ∈ S := by simpa using h ⟨1, by omega⟩
  let e := f (a + d) - f a
  have he : e ≠ 0 := by
    intro hh
    have eq : f (a + d) = f a := sub_eq_zero.mp hh
    exact hd (by have := hinj h1 h0 eq; omega)
  have image_term (j : ℕ) (hj : j < k) :
      f (a + (j : ℤ) * d) = f a + (j : ℤ) * e := by
    induction j with
    | zero => simp
    | succ i ih =>
      have hi : i < k := by omega
      have hsum := hadd _ (h ⟨i+1,hj⟩) _ h0 _ (h ⟨i,hi⟩) _ h1 (by push_cast; ring)
      change f (a + ((i+1 : ℕ) : ℤ)*d) + f a = f (a+(i:ℤ)*d) + f (a+d) at hsum
      rw [ih hi] at hsum
      push_cast
      dsimp [e] at *
      linarith
  exact ⟨f a, e, he, fun i => ⟨a+i.val*d, h i, image_term i.val i.isLt⟩⟩

end Sparse142

namespace Sparse142

/-- Pull progression-freeness of the integer labels back to the original support. -/
theorem noAP_support_of_labels {n k : ℕ} (hk : 2 ≤ k)
    (X : Fin n → ℤ) (hX : Function.Injective X) (S : Finset (Fin n))
    (ℓ : Fin n → ℕ) (T : Finset ℕ) (hℓ : Set.InjOn ℓ (S : Set (Fin n)))
    (hT : ∀ i ∈ S, ℓ i ∈ T)
    (heq : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      X a + X b = X c + X d → ℓ a + ℓ b = ℓ c + ℓ d) :
    ¬ HasAP k ((fun j : ℕ => (j : ℤ)) '' (T : Set ℕ)) →
      ¬ HasAP k ((S.image X : Finset ℤ) : Set ℤ) := by
  classical
  let f (z : ℤ) : ℤ := if h : ∃ i, X i = z then (ℓ h.choose : ℤ) else 0
  have hf (i : Fin n) : f (X i) = (ℓ i : ℤ) := by
    have hi : ∃ j, X j = X i := ⟨i,rfl⟩
    simp only [f, dif_pos hi, hX hi.choose_spec]
  have hinj : Set.InjOn f (((S.image X) : Finset ℤ) : Set ℤ) := by
    intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    rw [hf, hf] at hxy
    exact congrArg X (hℓ hi hj (Int.ofNat_inj.mp hxy))
  have hadd : ∀ a ∈ S.image X, ∀ b ∈ S.image X, ∀ c ∈ S.image X, ∀ d ∈ S.image X,
      a + b = c + d → f a + f b = f c + f d := by
    intro a ha b hb c hc d hd h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hd
    simp only [hf]
    exact_mod_cast heq i hi j hj l hl m hm h
  intro hfree hap
  obtain ⟨a,d,hd,hh⟩ := hasAP_image hk (S.image X) f hinj hadd hap
  apply hfree
  refine ⟨a,d,hd,?_⟩
  intro i
  obtain ⟨z,hz,he⟩ := hh i
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
  exact ⟨ℓ j,hT j hj,(hf j).symm.trans he⟩

/-- Enumerate a finite integer support without repetitions, including the empty support. -/
theorem enumerate_support {n : ℕ} (A : Finset ℤ) (hn : A.card = n) :
    ∃ X : Fin n → ℤ, Function.Injective X ∧ Finset.univ.image X = A := by
  classical
  let e : Fin n ≃ A := (Finset.equivFinOfCardEq hn).symm
  refine ⟨fun i => (e i : ℤ), Subtype.val_injective.comp e.injective, ?_⟩
  ext z
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (e i).property
  · intro h
    let a : A := ⟨z,h⟩
    exact Finset.mem_image.mpr ⟨e.symm a, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply a)⟩

end Sparse142

namespace Sparse142
open Finset

/-- An arbitrarily large prime separates every pair of distinct integer positions. -/
theorem faithful_prime {n : ℕ} (X : Fin n → ℤ) (hX : Function.Injective X) (bound : ℕ) :
    ∃ p : ℕ, p.Prime ∧ bound ≤ p ∧ Function.Injective (fun i => (X i : ZMod p)) := by
  let D := (univ : Finset (Fin n × Fin n)).sup (fun u => (X u.2 - X u.1).natAbs)
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max bound (D+1))
  refine ⟨p,hprime,(le_max_left _ _).trans hp,?_⟩
  intro i j eq
  have hd : (X j - X i).natAbs ≤ D := Finset.le_sup (s:=univ)
    (f:=fun u : Fin n × Fin n => (X u.2-X u.1).natAbs) (b:=(i,j)) (mem_univ _)
  have hlt : (X j-X i).natAbs < p := lt_of_le_of_lt hd (by have := (le_max_right _ _).trans hp; omega)
  have div := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp eq
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div (by simpa using hlt)
  exact hX (sub_eq_zero.mp hz).symm

private theorem scalar_real {x y z : ℝ} (hx : 1 ≤ x) (hy : 32*x^2 ≤ y) (hz : 0 ≤ z)
    (hlo : 4*x*z ≤ y) (hhi : y ≤ 4*x*z+4*x) :
    7*y^2 + 16*x*(x-1)*z^2 ≤ 32*x*y*z := by
  have hx' : 0 < x := by linarith
  have hy' : 0 ≤ y := by nlinarith [sq_nonneg x]
  have hsq : (4*x*z)^2 ≤ y^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ y+4*x*z by positivity)
    nlinarith only [h]
  have a := mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hx)
  have b := mul_le_mul_of_nonneg_left hy hy'
  have c := mul_le_mul_of_nonneg_left hhi (show 0 ≤ 8*x*y by positivity)
  apply (mul_le_mul_iff_right₀ hx').mp
  nlinarith only [a,b,c]

/-- The finite-bin Bonferroni loss gives 7/32 at equal host and template sizes. -/
theorem scalar_seven {n p m : ℕ} (hn : 0 < n) (hp : 32*n^2 ≤ p)
    (hlo : 4*n*m ≤ p) (hhi : p ≤ 4*n*m+4*n) :
    7*p^2 + 16*n*(n-1)*m^2 ≤ 32*n*p*m := by
  have h := scalar_real (x:=(n:ℝ)) (y:=(p:ℝ)) (z:=(m:ℝ))
    (by exact_mod_cast hn) (by exact_mod_cast hp) (by positivity)
    (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  have hn' : 1 ≤ n := hn
  have he : ((n-1 : ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub hn']; norm_num
  rw [←he] at h
  exact_mod_cast h

theorem choose_scale {n p : ℕ} (hn : 0 < n) (hp : 32*n^2 ≤ p) :
    ∃ m : ℕ, 0 < m ∧ 4*n*m ≤ p ∧ p ≤ 4*n*m+4*n ∧
        7*p^2+16*n*(n-1)*m^2 ≤ 32*n*p*m := by
  let m := p/(4*n)
  have hn' : 0 < 4*n := by omega
  have hlo : 4*n*m ≤ p := by simpa [m,Nat.mul_comm] using Nat.div_mul_le_self p (4*n)
  have hhi : p ≤ 4*n*m+4*n := by
    have h := Nat.mod_add_div p (4*n)
    have hm := Nat.mod_lt p hn'
    change p ≤ 4*n*(p/(4*n))+4*n
    omega
  have hpos : 0 < m := (Nat.div_pos (by nlinarith [Nat.one_le_iff_ne_zero.mpr hn.ne']) hn')
  exact ⟨m,hpos,hlo,hhi,scalar_seven hn hp hlo hhi⟩

end Sparse142

namespace Sparse142
open Finset

/-- Add the bin occupancy bounds, choose an affine parameter attaining their
largest total, then cancel the common finite probability denominator. -/
theorem scale_average {U : Type*} [Fintype U] [Nonempty U] {n p m W : ℕ}
    (hp : 0<p) (hU : Fintype.card U=p^2) (T : Finset ℕ) (F : ℕ→U→ℕ)
    (hs : 7*p^2 + 16*n*(n-1)*m^2 ≤ 32*n*p*m)
    (h : ∀ j∈T, 2*p*m*W ≤ 2*(∑ u, F j u)+(n-1)*m^2*W) :
    ∃ u : U, 7*T.card*W ≤ 32*n*(∑j∈T, F j u) := by
  classical
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image (univ : Finset U)
    (fun v => ∑ j∈T, F j v) univ_nonempty
  let V := ∑j∈T, F j u
  have hV : ∑ j∈T, (∑ v, F j v) ≤ p^2*V := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _v : U, V := sum_le_sum fun v hv => hu v hv
      _ = _ := by simp [hU]
  have ha : T.card*(2*p*m*W) ≤ 2*(p^2*V)+T.card*((n-1)*m^2*W) := calc
    _ = ∑ _j∈T, 2*p*m*W := by simp
    _ ≤ ∑ j∈T, (2*(∑ v, F j v)+(n-1)*m^2*W) := sum_le_sum h
    _ = 2*(∑ j∈T, ∑ v, F j v)+T.card*((n-1)*m^2*W) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hV) _
  refine ⟨u,?_⟩
  change 7*T.card*W ≤ 32*n*V
  apply (mul_le_mul_iff_right₀ (pow_pos hp 2)).mp
  have h₁ := Nat.mul_le_mul_left (T.card*W) hs
  have h₂ := Nat.mul_le_mul_left (16*n) ha
  nlinarith only [h₁,h₂]

end Sparse142

namespace Sparse142
open Finset

/-- For any integer support and any choice of admissible labels, there is a
heavy subset with an injective label map preserving all equal pair sums.
All weights are allowed to vanish. No condition is imposed on the diameter. -/
theorem weighted_model {n : ℕ} (X : Fin n → ℤ) (hX : Function.Injective X)
    (T : Finset ℕ) (hT : T ⊆ range n) (w : Fin n → ℕ) :
    ∃ S : Finset (Fin n), ∃ l : Fin n → ℕ, Set.InjOn l (S : Set (Fin n)) ∧
      (∀ i ∈ S, l i∈T) ∧
      (∀ a∈S, ∀ b∈S, ∀ c∈S, ∀ d∈S, X a+X b=X c+X d → l a+l b=l c+l d) ∧
      7*T.card*(∑ i,w i) ≤ 32*n*(∑ i∈S,w i) := by
  classical
  by_cases hn : n=0
  · subst n
    refine ⟨∅,fun _ => 0,?_⟩
    simp
  obtain ⟨p,hprime,hbound,hfield⟩ := faithful_prime X hX (32*n^2)
  let _ : Fact p.Prime := ⟨hprime⟩
  obtain ⟨m,hm,hwidth,_,hs⟩ := choose_scale (Nat.pos_of_ne_zero hn) hbound
  let Y (i : Fin n) : ZMod p := (X i : ZMod p)
  let F (j : ℕ) := score w Y (bin p m j)
  have hcard : Fintype.card (ZMod p × ZMod p) = p^2 := by simp [pow_two]
  obtain ⟨u,hu⟩ := scale_average hprime.pos hcard T F hs (fun j hj => by
    have h := affine_occupancy w Y hfield (bin p m j)
    simpa only [bin_card hm hwidth (mem_range.mp (hT hj)), F] using h)
  let g (i : Fin n) : ZMod p := u.1*Y i+u.2
  let C (j : ℕ) := (univ : Finset (Fin n)).filter fun i => g i∈bin p m j
  have hc (j) (hj : j∈T) (k) (hk : k∈T) (hne : j≠k) : Disjoint (C j) (C k) := by
    apply disjoint_left.mpr
    intro i hi hj'
    exact disjoint_left.mp (bin_disjoint hm hwidth (mem_range.mp (hT hj))
      (mem_range.mp (hT hk)) hne) (mem_filter.mp hi).2 (mem_filter.mp hj').2
  obtain ⟨S,l,hl,hh,hw⟩ := select_maxima w T C hc
  have idx (i) (hi : i∈S) : l i<n := mem_range.mp (hT (hh i hi).1)
  have hb (i) (hi : i∈S) : g i∈bin p m (l i) := (mem_filter.mp (hh i hi).2).2
  refine ⟨S,l,hl,fun i hi => (hh i hi).1,?_,?_⟩
  · intro a ha b hb' c hC d hd hsum
    apply bin_add_indices hm hwidth (idx a ha) (idx b hb') (idx c hC) (idx d hd)
      (hb a ha) (hb b hb') (hb c hC) (hb d hd)
    have yh : Y a+Y b=Y c+Y d := by
      simpa only [Y,Int.cast_add] using congrArg (fun z : ℤ => (z:ZMod p)) hsum
    dsimp only [g]
    linear_combination u.1*yh
  · rw [hw]
    exact hu

end Sparse142

namespace Sparse142
open Finset

/-- Weighted transfer to any integer support. The template uses zero-based labels. -/
theorem weighted_support {k n : ℕ} (hk : 2≤k) (A : Finset ℤ) (hA : A.card=n)
    (T : Finset ℕ) (hT : T ⊆ range n)
    (hf : ¬ HasAP k ((fun j : ℕ => (j:ℤ)) '' (T : Set ℕ))) (w : ℤ→ℕ) :
    ∃ B ⊆ A, ¬ HasAP k (B : Set ℤ) ∧
      7*T.card*(∑ a∈A, w a) ≤ 32*n*(∑ b∈B, w b) := by
  classical
  obtain ⟨X,hX,full⟩ := enumerate_support A hA
  obtain ⟨S,l,hl,ht,he,hw⟩ := weighted_model X hX T hT (fun i => w (X i))
  have himg (V : Finset (Fin n)) : ∑ a∈V.image X,w a = ∑i∈V,w (X i) :=
    Finset.sum_image (fun _ _ _ _ h => hX h)
  have hall : (∑ a∈A,w a) = ∑i,w (X i) := calc
    _ = ∑ a∈univ.image X, w a := congrArg (fun Z : Finset ℤ => ∑ a∈Z,w a) full.symm
    _ = _ := himg univ
  refine ⟨S.image X,full ▸ image_subset_image (subset_univ _),?_,?_⟩
  · exact noAP_support_of_labels hk X hX S l T hl ht he hf
  · simpa only [himg,hall] using hw

end Sparse142

namespace Sparse142

/-- A uniform comparison for natural weights on a finite support holds for all
nonnegative real weights on that support, with the same constants. -/
theorem real_of_nat_weights {k c d : ℕ} (A : Finset ℤ)
    (hnat : ∀ u : ℤ → ℕ, ∃ B ⊆ A, ¬ HasAP k (B : Set ℤ) ∧
      c * (∑ a ∈ A, u a) ≤ d * (∑ b ∈ B, u b))
    (w : ℤ → ℝ) (hw : ∀ a ∈ A, 0 ≤ w a) :
    ∃ B ⊆ A, ¬ HasAP k (B : Set ℤ) ∧
      (c : ℝ) * (∑ a ∈ A, w a) ≤ (d : ℝ) * (∑ b ∈ B, w b) := by
  classical
  let candidates : Finset (Finset ℤ) := A.powerset.filter fun B : Finset ℤ => ¬ HasAP k (B : Set ℤ)
  have mem {B : Finset ℤ} : B ∈ candidates ↔ B ⊆ A ∧ ¬ HasAP k (B : Set ℤ) := by
    simp [candidates]
  obtain ⟨B₀, hBA, hfree, _⟩ := hnat (fun _ => 0)
  obtain ⟨B,hB,hmax⟩ := Finset.exists_max_image candidates (fun Z => ∑ a ∈ Z, w a)
    ⟨B₀,mem.mpr ⟨hBA,hfree⟩⟩
  refine ⟨B,(mem.mp hB).1,(mem.mp hB).2,?_⟩
  by_contra! h
  let δ := (c : ℝ) * (∑ a ∈ A, w a) - (d : ℝ) * (∑ b ∈ B, w b)
  have hδ : 0 < δ := sub_pos.mpr h
  let q : ℝ := ((c : ℝ) * A.card + 1) / δ
  have hq : 0 ≤ q := div_nonneg (by positivity) hδ.le
  have hscale : q * δ = (c : ℝ) * A.card + 1 := div_mul_cancel₀ _ hδ.ne'
  let u (a : ℤ) := ⌊q * w a⌋₊
  obtain ⟨D,hDA,hDfree,hcount⟩ := hnat u
  have hup : ∑ b ∈ D, (u b : ℝ) ≤ q * ∑ b ∈ D, w b := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b hb => Nat.floor_le (mul_nonneg hq (hw b (hDA hb)))
  have hlo : q * (∑ a ∈ A, w a) ≤ (∑ a ∈ A, (u a : ℝ)) + A.card := by
    rw [Finset.mul_sum]
    have H := Finset.sum_le_sum (s:=A) (f:=fun a => q*w a) (g:=fun a => (u a : ℝ)+1)
      (fun a _ => (Nat.lt_floor_add_one (q*w a)).le)
    simpa [Finset.sum_add_distrib] using H
  have hcast : (c : ℝ) * (∑ a ∈ A, (u a : ℝ)) ≤ (d : ℝ) * (∑ b ∈ D, (u b : ℝ)) := by
    exact_mod_cast hcount
  have hD := hmax D (mem.mpr ⟨hDA,hDfree⟩)
  have h₁ := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg c : 0 ≤ (c : ℝ))
  have h₂ := mul_le_mul_of_nonneg_left (hup.trans (mul_le_mul_of_nonneg_left hD hq))
    (Nat.cast_nonneg d : 0 ≤ (d : ℝ))
  dsimp only [δ] at hscale
  linarith only [h₁, h₂, hcast, hscale]

end Sparse142

namespace Sparse142
open Finset

/-- An AP-free template selects a subset of arbitrary nonnegative real weight. -/
theorem weighted_support_real {k n : ℕ} (hk : 2 ≤ k) (A : Finset ℤ) (hA : A.card=n)
    (T : Finset ℕ) (hT : T ⊆ range n)
    (hf : ¬ HasAP k ((fun j : ℕ => (j:ℤ)) '' (T : Set ℕ)))
    (w : ℤ→ℝ) (hw : ∀ a∈A, 0≤w a) :
    ∃ B ⊆ A, ¬HasAP k (B : Set ℤ) ∧
      7*(T.card:ℝ)*(∑ a∈A,w a) ≤ 32*(n:ℝ)*(∑ b∈B,w b) := by
  have h := real_of_nat_weights (c:=7*T.card) (d:=32*n) A
    (fun u => weighted_support hk A hA T hT hf u) w hw
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using h

end Sparse142

/- Extremal comparison for arbitrary integer supports and for intervals. -/

namespace Sparse142

open Finset Filter

/-- Largest size of a progression-free subset of the finite support A. -/
noncomputable def alpha (k : ℕ) (A : Finset ℤ) : ℕ := by
  classical
  exact (A.powerset.filter (fun S : Finset ℤ => ¬HasAP k (S : Set ℤ))).sup Finset.card

/-- Smallest progression-free independence number among all n-element subsets of ℤ. -/
noncomputable def G (k n : ℕ) : ℕ :=
  sInf {m | ∃ A : Finset ℤ, A.card=n ∧ alpha k A=m}

theorem card_le_alpha {k : ℕ} {S A : Finset ℤ} (hs : S ⊆ A) (hf : ¬HasAP k (S : Set ℤ)) :
    S.card ≤ alpha k A := by
  classical
  exact Finset.le_sup (s := A.powerset.filter (fun T : Finset ℤ => ¬HasAP k (T : Set ℤ)))
    (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hf⟩)

theorem alpha_le {k m : ℕ} {A : Finset ℤ}
    (bound : ∀ S ⊆ A, ¬HasAP k (S : Set ℤ) → S.card ≤ m) : alpha k A ≤ m := by
  classical
  unfold alpha
  apply Finset.sup_le
  intro S hs
  obtain ⟨hm, hf⟩ := Finset.mem_filter.mp hs
  exact bound S (Finset.mem_powerset.mp hm) hf

theorem alpha_le_of_bound {k : ℕ} {A : Finset ℤ} {M : ℕ}
    (h : ∀ S ⊆ A, ¬HasAP k (S : Set ℤ) → S.card ≤ M) : alpha k A ≤ M :=
  alpha_le h

theorem interval_card (n : ℕ) : ((range n).image (fun j : ℕ => (j:ℤ))).card=n := by
  rw [Finset.card_image_of_injective _ Nat.cast_injective, card_range]

theorem G_attained (k n : ℕ) : ∃ A : Finset ℤ, A.card=n ∧ alpha k A = G k n := by
  apply Nat.sInf_mem (s := {m | ∃ A : Finset ℤ, A.card=n ∧ alpha k A=m})
  exact ⟨_, (range n).image (fun j : ℕ => (j:ℤ)), interval_card n, rfl⟩

theorem G_le_alpha {k n : ℕ} {A : Finset ℤ} (hn : A.card = n) : G k n ≤ alpha k A :=
  Nat.sInf_le (s := {m | ∃ A : Finset ℤ, A.card=n ∧ alpha k A=m}) ⟨A, hn, rfl⟩

theorem extremal_bounds
    (host : ∀ k n : ℕ, 2 ≤ k → ∀ A : Finset ℤ, A.card=n →
      ∃ S ⊆ A, ¬HasAP k (S : Set ℤ) ∧ 7*Erdos142.r k n ≤ 32*S.card)
    (interval : ∀ k n : ℕ, 2 ≤ k →
      alpha k ((Finset.range n).image (fun j : ℕ => (j:ℤ))) ≤ Erdos142.r k n)
    (k n : ℕ) (hk : 2 ≤ k) :
    7*Erdos142.r k n ≤ 32*G k n ∧ G k n ≤ Erdos142.r k n := by
  constructor
  · obtain ⟨A, ha, heq⟩ := G_attained k n
    obtain ⟨S, hs, hfree, hsize⟩ := host k n hk A ha
    exact hsize.trans (Nat.mul_le_mul_left _ ((card_le_alpha hs hfree).trans_eq heq))
  · exact (G_le_alpha (interval_card n)).trans (interval k n hk)

/-- The four-versus-three estimate at a specified exponent. -/
def admitsCross (f : ℕ → ℕ → ℕ) (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (f 4 n : ℝ) ≤ C*(n:ℝ)*((f 3 n:ℝ)/(n:ℝ))^θ

/-- The finite comparison transfers each nonnegative exponent individually.
The forward change of constant is 32/7; the reverse change is (32/7)^θ. -/
theorem cross_of_extremal_bounds
    (bounds : ∀ k n : ℕ, 2 ≤ k → 7 * Erdos142.r k n ≤ 32 * G k n ∧ G k n ≤ Erdos142.r k n)
    (θ : ℝ) (hθ : 0 ≤ θ) : admitsCross G θ ↔ admitsCross Erdos142.r θ := by
  let d : ℝ := 32/7
  have hd : 0 < d := by norm_num [d]
  have sandwich (k n : ℕ) (hk : 2 ≤ k) :
      (G k n : ℝ) ≤ Erdos142.r k n ∧ (Erdos142.r k n : ℝ) ≤ d*G k n := by
    obtain ⟨hl, hu⟩ := bounds k n hk
    refine ⟨by exact_mod_cast hu, ?_⟩
    have h : 7*(Erdos142.r k n : ℝ) ≤ 32*(G k n:ℝ) := by exact_mod_cast hl
    dsimp [d]
    linarith
  constructor
  · rintro ⟨C, hC, hev⟩
    refine ⟨d*C, mul_pos hd hC, ?_⟩
    filter_upwards [hev] with n hn
    have hpow : ((G 3 n:ℝ)/n)^θ ≤ ((Erdos142.r 3 n:ℝ)/n)^θ :=
      Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (sandwich 3 n (by decide)).1 (by positivity)) hθ
    calc
      (Erdos142.r 4 n:ℝ) ≤ d * G 4 n := (sandwich 4 n (by decide)).2
      _ ≤ d * (C*n*((G 3 n:ℝ)/n)^θ) := mul_le_mul_of_nonneg_left hn hd.le
      _ ≤ d * (C*n*((Erdos142.r 3 n:ℝ)/n)^θ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) hd.le
      _ = _ := by ring
  · rintro ⟨C, hC, hev⟩
    refine ⟨C*d^θ, mul_pos hC (Real.rpow_pos_of_pos hd _), ?_⟩
    filter_upwards [hev] with n hn
    have hdiv : (Erdos142.r 3 n:ℝ)/n ≤ d*((G 3 n:ℝ)/n) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (sandwich 3 n (by decide)).2 (by positivity)
    have hpow := Real.rpow_le_rpow (show 0 ≤ (Erdos142.r 3 n:ℝ)/n by positivity) hdiv hθ
    rw [Real.mul_rpow hd.le (by positivity)] at hpow
    calc
      (G 4 n:ℝ) ≤ (Erdos142.r 4 n:ℝ) := (sandwich 4 n (by decide)).1
      _ ≤ C*n*((Erdos142.r 3 n:ℝ)/n)^θ := hn
      _ ≤ C*n*(d^θ*((G 3 n:ℝ)/n)^θ) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring

theorem cross_exponent_iff
    (host : ∀ k n : ℕ, 2 ≤ k → ∀ A : Finset ℤ, A.card=n →
      ∃ S ⊆ A, ¬HasAP k (S : Set ℤ) ∧ 7*Erdos142.r k n ≤ 32*S.card)
    (interval : ∀ k n : ℕ, 2 ≤ k →
      alpha k ((Finset.range n).image (fun j : ℕ => (j:ℤ))) ≤ Erdos142.r k n)
    (θ : ℝ) (hθ : 1/2 < θ) : admitsCross G θ ↔ admitsCross Erdos142.r θ :=
  cross_of_extremal_bounds (extremal_bounds host interval) θ (by linarith)

end Sparse142

/- The merged lower.R2 reduction supplies attainment and the cardinal bound for
the interval [1,n]. A unit translation identifies this convention with range n. -/

namespace Sparse142

open Sparse142.IntervalAdapter

theorem hasAP_iff_positive {k : ℕ} (hk : 0 < k) (S : Set ℤ) :
    HasAP k S ↔ ∃ a d : ℤ, 0 < d ∧ ∀ i : Fin k, a + i.val*d ∈ S := by
  constructor
  · rintro ⟨a,d,hd,h⟩
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · refine ⟨a + ((k-1 : ℕ) : ℤ)*d, -d, by omega, ?_⟩
      intro i
      have hi := i.isLt
      have he : ((k-1-i.val : ℕ) : ℤ) = ((k-1 : ℕ) : ℤ)-i.val :=
        Nat.cast_sub (by omega : i.val ≤ k-1)
      have h' := h ⟨k-1-i.val, by omega⟩
      change a + ((k-1-i.val : ℕ) : ℤ)*d ∈ S at h'
      rw [he] at h'
      convert h' using 1
      ring
    · exact ⟨a,d,hpos,h⟩
  · rintro ⟨a,d,hd,h⟩
    exact ⟨a,d,hd.ne',h⟩

theorem hasAP_natCast_iff {k : ℕ} (hk : 0 < k) (S : Set ℕ) :
    HasAP k ((fun i : ℕ => (i : ℤ)) '' S) ↔
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i*d ∈ S := by
  rw [hasAP_iff_positive hk]
  constructor
  · rintro ⟨a,d,hd,h⟩
    obtain ⟨x,_,hx⟩ := h ⟨0,hk⟩
    change (x : ℤ) = a + 0*d at hx
    simp only [zero_mul, add_zero] at hx
    have ha : 0 ≤ a := by omega
    refine ⟨a.toNat,d.toNat,by omega,?_⟩
    intro i hi
    obtain ⟨y,hy,hey⟩ := h ⟨i,hi⟩
    change (y : ℤ) = a + (i : ℤ)*d at hey
    have hy' : y = a.toNat + i*d.toNat := by
      exact_mod_cast (show (y : ℤ) = (a.toNat : ℤ) + (i : ℤ)*(d.toNat : ℤ) by
        simpa only [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hd.le] using hey)
    exact hy' ▸ hy
  · rintro ⟨a,d,hd,h⟩
    refine ⟨a,d,by exact_mod_cast hd,fun i => ⟨a+i.val*d,h i.val i.isLt,?_⟩⟩
    push_cast
    rfl

private theorem official_free_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i*d ∈ S := by
  refine ⟨no_positive_step (by omega),?_⟩
  rintro hn s hs ⟨a,d,hcard,he⟩
  have hin (i : ℕ) (hi : i < k) : a+i*d ∈ s := by
    rw [he]
    exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
  by_cases hd : d = 0
  · subst d
    have hone : s = {a} := by
      apply Set.Subset.antisymm
      · rw [he]
        rintro z ⟨i, -, rfl⟩
        simp
      · simpa using hin 0 (by omega)
    rw [hone] at hcard
    simpa using hcard.symm.le
  · exact (hn ⟨a,d,by omega,fun i hi => hs (hin i hi)⟩).elim

theorem official_shift_free {k : ℕ} (hk : 2 ≤ k) (T : Finset ℕ) :
    ((T.image (·+1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k ↔
      ¬ HasAP k ((fun i : ℕ => (i : ℤ)) '' (T : Set ℕ)) := by
  rw [hasAP_natCast_iff (by omega), official_free_iff hk]
  apply not_congr
  constructor
  · rintro ⟨a,d,hd,h⟩
    have h0 := h 0 (by omega)
    simp only [zero_mul, add_zero] at h0
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h0
    refine ⟨b,d,hd,fun i hi => ?_⟩
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp (h i hi)
    have hz' : z = b+i*d := by omega
    exact hz' ▸ hz
  · rintro ⟨a,d,hd,h⟩
    exact ⟨a+1,d,hd,fun i hi => Finset.mem_image.mpr ⟨a+i*d,h i hi,by omega⟩⟩

theorem official_card_le {k n : ℕ} (hk : 2 ≤ k) (T : Finset ℕ) (hT : T ⊆ Finset.range n)
    (hfree : ¬ HasAP k ((fun i : ℕ => (i : ℤ)) '' (T : Set ℕ))) :
    T.card ≤ Erdos142.r k n := by
  have hI : T.image (·+1) ⊆ Finset.Icc 1 n := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp (hT hx)⟩
  have h := card_le_maxCard hI ((official_shift_free hk T).mpr hfree)
  simpa only [Finset.card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)] using h

theorem official_extremizer {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∃ T : Finset ℕ, T ⊆ Finset.range n ∧
      (¬ HasAP k ((fun i : ℕ => (i : ℤ)) '' (T : Set ℕ))) ∧ T.card = Erdos142.r k n := by
  obtain ⟨S,hS,hsfree,hcard⟩ := extremizer (by omega : 1 < k) n
  let T := S.image (·-1)
  have hT : T ⊆ Finset.range n := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    have h := Finset.mem_Icc.mp (hS hy)
    exact Finset.mem_range.mpr (by omega)
  have hST : T.image (·+1) = S := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      have hp := (Finset.mem_Icc.mp (hS hy)).1
      simpa only [Nat.sub_add_cancel hp] using hy
    · intro hz
      have hp := (Finset.mem_Icc.mp (hS hz)).1
      exact Finset.mem_image.mpr ⟨z-1, Finset.mem_image.mpr ⟨z,hz,rfl⟩,Nat.sub_add_cancel hp⟩
  refine ⟨T,hT,(official_shift_free hk T).mp (by rw [hST]; exact hsfree),?_⟩
  calc
    T.card = (T.image (·+1)).card :=
      (Finset.card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)).symm
    _ = _ := hST ▸ hcard

end Sparse142

/- Uniform transfer of sparse-host extremal estimates to the interval problem. -/

namespace Sparse142
open Finset Filter

theorem unweighted_support (k n : ℕ) (hk : 2 ≤ k) (A : Finset ℤ) (hA : A.card=n) :
    ∃ S ⊆ A, ¬HasAP k (S : Set ℤ) ∧ 7*Erdos142.r k n ≤ 32*S.card := by
  classical
  obtain ⟨T,hT,hf,ht⟩ := official_extremizer hk n
  obtain ⟨S,hS,hs,h⟩ := weighted_support hk A hA T hT hf (fun _ => 1)
  refine ⟨S,hS,hs,?_⟩
  by_cases hn : n=0
  · have hT' : T=∅ := by simpa [hn] using hT
    rw [←ht,hT']
    simp
  · have hn' := Nat.pos_of_ne_zero hn
    simp only [Finset.sum_const,smul_eq_mul,mul_one,hA,ht] at h
    apply (mul_le_mul_iff_right₀ hn').mp
    simpa only [mul_comm,mul_left_comm,mul_assoc] using h

theorem official_interval_bound (k n : ℕ) (hk : 2≤k) :
    alpha k ((range n).image (fun j : ℕ => (j:ℤ))) ≤ Erdos142.r k n := by
  classical
  apply alpha_le_of_bound
  intro S hS hf
  let T : Finset ℕ := (range n).filter (fun j : ℕ => (j:ℤ)∈S)
  have ht : T ⊆ range n := filter_subset _ _
  have he : T.image (fun j : ℕ => (j:ℤ)) = S := by
    ext z
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (hS h)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,h⟩,rfl⟩
  have hf' : ¬HasAP k ((fun j : ℕ => (j:ℤ)) '' (T : Set ℕ)) := by
    rw [←Finset.coe_image,he]
    exact hf
  have bound := official_card_le hk T ht hf'
  rw [←he,card_image_of_injective _ Nat.cast_injective]
  exact bound

/-- An explicit all-size comparison between the interval extremal function and
the worst n-point integer support. -/
theorem uniform_KSS (k n : ℕ) (hk : 2≤k) :
    7*Erdos142.r k n ≤ 32*G k n ∧ G k n ≤ Erdos142.r k n :=
  extremal_bounds unweighted_support official_interval_bound k n hk

/-- The same exponent works in the four-versus-three comparison on the interval
exactly when it works for minimum independence over arbitrary integer supports. -/
theorem cross_equivalence (θ : ℝ) (hθ : (1:ℝ)/2<θ) :
    admitsCross G θ ↔ admitsCross Erdos142.r θ :=
  cross_exponent_iff unweighted_support official_interval_bound θ hθ

end Sparse142

/- Ordered compression transfers the weighted integer theorem to real coordinates. -/

namespace Sparse142
open Finset

theorem weighted_real_positions {n : ℕ} (X : Fin n → ℝ) (hX : StrictMono X)
    (T : Finset ℕ) (hT : T ⊆ range n) (w : Fin n → ℕ) :
    ∃ S : Finset (Fin n), ∃ l : Fin n → ℕ, Set.InjOn l (S : Set (Fin n)) ∧
      (∀ i ∈ S, l i ∈ T) ∧
      (∀ a∈S, ∀ b∈S, ∀ c∈S, ∀ d∈S, X a+X b=X c+X d → l a+l b=l c+l d) ∧
      7*T.card*(∑ i,w i) ≤ 32*n*(∑ i∈S,w i) := by
  obtain ⟨z,hz,hs⟩ : ∃ z : Fin n → ℤ, Function.Injective z ∧
      ∀ a b c d, X a+X b=X c+X d → z a+z b=z c+z d := by
    rcases n with _ | (_ | s)
    · exact ⟨fun _ => 0, fun i j _ => Subsingleton.elim i j, fun _ _ _ _ _ => rfl⟩
    · refine ⟨fun _ => 0, ?_, fun _ _ _ _ _ => rfl⟩
      intro i j _
      exact Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
    · obtain ⟨z,hz,_,_,hs⟩ := Rank142.compress_pair_sums s X hX
      exact ⟨z,hz.injective,hs⟩
  obtain ⟨S,l,hl,ht,he,hw⟩ := weighted_model z hz T hT w
  exact ⟨S,l,hl,ht,fun a ha b hb c hc d hd h =>
    he a ha b hb c hc d hd (hs a b c d h),hw⟩

end Sparse142
