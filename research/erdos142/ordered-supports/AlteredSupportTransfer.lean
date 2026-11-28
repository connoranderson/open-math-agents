import FiniteSupportTransfer

/-!
# Progression-dependent transfer by deletion

Let A be any n-point integer support, let k ≥ 2, and let T be an interval
template without a k-term progression. Some k-progression-free subset B
of A carries at least

  (1/4 - 1/(32*(k-1)^2)) * |T|/n

of any nonnegative real weighting on A, for n>0. At k=3 the factor is
31/128 and at k=4 it is 71/288. In the unweighted case this gives the
same comparison between G_k(n) and r_k(n) for every positive n.

The scale-sensitive energy_support theorem allows T to lie in any interval
of length L. Its error term counts the actual k-APs in A, each weighted
by the lightest of its terms. A random affine map sends candidate points to
the guarded bins of the companion file. Any progression among the candidates
has all terms in the same bin. Its endpoints in this bin must be congruent
modulo k-1. Deleting a lightest point of each such progression proves the bound.

The extremal unweighted progression counts are due to Green and Sisask
for triples, and Ábrego, Fernández-Merchant, Katz and Kolesnikov for
all lengths (Theorem 2 and Section 6, DOI 10.37236/4972). We use their consecutive-block argument
and sum over weight levels. The conjectural four-versus-three exponent
is unproved.
-/

namespace Sparse142
open Finset

/-- The terms of the progression with start `p.1` and difference `p.2`. -/
def framePts (k : ℕ) (p : ℤ × ℤ) : Finset ℤ :=
  (range k).image fun i : ℕ => p.1 + (i : ℤ) * p.2

/-- Frames are indexed by their first term and their strictly positive difference. -/
def frames (k : ℕ) (A : Finset ℤ) : Finset (ℤ × ℤ) :=
  (((A ×ˢ A).image fun ab => (ab.1, ab.2 - ab.1))).filter fun p =>
    0 < p.2 ∧ framePts k p ⊆ A

theorem mem_framePts {k i : ℕ} (hi : i < k) (p : ℤ × ℤ) :
    p.1 + (i : ℤ) * p.2 ∈ framePts k p := mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩

theorem mem_frames {k : ℕ} (hk : 2 ≤ k) {A : Finset ℤ} {p : ℤ × ℤ} :
    p ∈ frames k A ↔ 0 < p.2 ∧ framePts k p ⊆ A := by
  refine ⟨fun hp => (mem_filter.mp hp).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  have h0 := h.2 (mem_framePts (i := 0) (by omega : 0 < k) p)
  have h1 := h.2 (mem_framePts (i := 1) (by omega : 1 < k) p)
  exact mem_image.mpr ⟨(p.1, p.1+p.2), mem_product.mpr ⟨by simpa using h0, by simpa using h1⟩,
    by simp⟩

private theorem framePts_nonempty {k : ℕ} (hk : 0 < k) (p : ℤ × ℤ) :
    (framePts k p).Nonempty := ⟨_,mem_framePts (i:=0) hk p⟩

def frameMin (k : ℕ) (w : ℤ → ℕ) (p : ℤ × ℤ) : ℕ :=
  if hk : 0 < k then (framePts k p).inf' (framePts_nonempty hk p) w else 0

theorem exists_frameMin {k : ℕ} (hk : 0 < k) (w : ℤ → ℕ) (p : ℤ × ℤ) :
    ∃ x ∈ framePts k p, w x = frameMin k w p := by
  obtain ⟨x,hx,hm⟩ := Finset.exists_mem_eq_inf' (framePts_nonempty hk p) w
  exact ⟨x,hx,by simpa [frameMin,hk] using hm.symm⟩

theorem frameMin_le {k : ℕ} (hk : 0 < k) (w : ℤ → ℕ) {p : ℤ × ℤ} {x : ℤ}
    (hx : x ∈ framePts k p) : frameMin k w p ≤ w x := by
  rw [frameMin, dif_pos hk]
  exact Finset.inf'_le w hx

end Sparse142

/- Remove one light vertex from each marked edge, counting overlaps only once. -/

namespace Sparse142
open Finset

/-- An upper bound on the weight of some vertex of each marked edge controls the
total cost of deleting at least one vertex from each edge. -/
theorem weighted_delete {α ι : Type*} (A : Finset α) (E : Finset ι) (P : ι → Finset α)
    (w : α → ℕ) (cost : ι → ℕ) (hsub : ∀ e ∈ E, P e ⊆ A)
    (hcost : ∀ e ∈ E, ∃ a ∈ P e, w a ≤ cost e) :
    ∃ B : Finset α, B ⊆ A ∧ (∀ e ∈ E, ¬ P e ⊆ B) ∧
      ∑ a ∈ A, w a ≤ (∑ b ∈ B, w b) + ∑ e ∈ E, cost e := by
  classical
  have sel (e : E) : ∃ a ∈ P e, w a ≤ cost e := hcost e e.property
  choose pick hp hw using sel
  let D := E.attach.image pick
  have hm (e : E) : pick e ∈ D := mem_image_of_mem pick (mem_attach _ e)
  have hD : D ⊆ A := by
    intro x hx
    obtain ⟨e,_,rfl⟩ := mem_image.mp hx
    exact hsub e e.property (hp e)
  refine ⟨A \ D, sdiff_subset, ?_, ?_⟩
  · intro e he hall
    exact (mem_sdiff.mp (hall (hp ⟨e,he⟩))).2 (hm ⟨e,he⟩)
  · have hbound : ∑ a ∈ D, w a ≤ ∑ e ∈ E, cost e := calc
      _ ≤ ∑ e ∈ E.attach, w (pick e) := sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ e ∈ E.attach, cost e.val := sum_le_sum (fun e _ => hw e)
      _ = _ := E.sum_attach cost
    exact (sum_sdiff (f := w) hD).symm.le.trans (Nat.add_le_add_left hbound _)

/-- The minimum weight of a nonempty edge, extended by zero on the empty edge. -/
def edgeMin {α : Type*} (w : α → ℕ) (P : Finset α) : ℕ :=
  if h : (P.image w).Nonempty then (P.image w).min' h else 0

theorem exists_edgeMin {α : Type*} (w : α → ℕ) {P : Finset α} (hn : P.Nonempty) :
    ∃ a ∈ P, w a = edgeMin w P := by
  have hi := hn.image w
  obtain ⟨a,ha,hm⟩ := mem_image.mp (min'_mem (P.image w) hi)
  exact ⟨a,ha,by simpa [edgeMin, hi] using hm⟩

theorem edgeMin_le {α : Type*} (w : α → ℕ) {P : Finset α} {x : α} (hx : x ∈ P) :
    edgeMin w P ≤ w x := by
  have hi : (P.image w).Nonempty := ⟨w x,mem_image_of_mem w hx⟩
  simpa only [edgeMin, dif_pos hi] using (min'_le (P.image w) (w x) (mem_image_of_mem w hx))

theorem weighted_alteration {α ι : Type*} (A : Finset α) (E : Finset ι)
    (P : ι → Finset α) (w : α → ℕ) (hsub : ∀ e ∈ E, P e ⊆ A)
    (hne : ∀ e ∈ E, (P e).Nonempty) :
    ∃ B : Finset α, B ⊆ A ∧ (∀ e ∈ E, ¬ P e ⊆ B) ∧
      ∑ a ∈ A, w a ≤ (∑ b ∈ B, w b) + ∑ e ∈ E, edgeMin w (P e) := by
  apply weighted_delete A E P w (fun e => edgeMin w (P e)) hsub
  intro e he
  obtain ⟨a,ha,hm⟩ := exists_edgeMin w (hne e he)
  exact ⟨a,ha,hm.le⟩

end Sparse142

/- Destroy all progression frames by paying once for one light term per frame. -/

namespace Sparse142
open Finset

theorem hasAP_iff_frames_nonempty {k : ℕ} (hk : 2 ≤ k) (A : Finset ℤ) :
    HasAP k (A : Set ℤ) ↔ (frames k A).Nonempty := by
  rw [hasAP_iff_positive (by omega)]
  constructor
  · rintro ⟨a,d,hd,hm⟩
    refine ⟨(a,d), (mem_frames hk).mpr ⟨hd,?_⟩⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hm ⟨i,mem_range.mp hi⟩
  · rintro ⟨p,hp⟩
    obtain ⟨hd,hm⟩ := (mem_frames hk).mp hp
    exact ⟨p.1,p.2,hd,fun i => hm (mem_framePts i.isLt p)⟩

theorem frame_alteration {k : ℕ} (hk : 2 ≤ k) (A : Finset ℤ) (w : ℤ → ℕ) :
    ∃ B ⊆ A, (¬ HasAP k (B : Set ℤ)) ∧
      ∑ a ∈ A, w a ≤ (∑ b ∈ B, w b) + ∑ p ∈ frames k A, frameMin k w p := by
  have hcost (p : ℤ × ℤ) (_ : p ∈ frames k A) : ∃ a ∈ framePts k p, w a ≤ frameMin k w p := by
    obtain ⟨a,ha,he⟩ := exists_frameMin (by omega : 0 < k) w p
    exact ⟨a,ha,he.le⟩
  obtain ⟨B,hB,havoid,hw⟩ := weighted_delete A (frames k A) (framePts k) w (frameMin k w)
    (fun _ hp => ((mem_frames hk).mp hp).2) hcost
  refine ⟨B,hB,?_,hw⟩
  intro h
  obtain ⟨p,hp⟩ := (hasAP_iff_frames_nonempty hk B).mp h
  obtain ⟨hd,hm⟩ := (mem_frames hk).mp hp
  exact havoid p ((mem_frames hk).mpr ⟨hd,hm.trans hB⟩) hm

end Sparse142

/- A progression in the eligible set must lie entirely in a single guarded bin. -/

namespace Sparse142
open Finset

def eligible (A : Finset ℤ) (T : Finset ℕ) (p m : ℕ) (u : ZMod p × ZMod p) : Finset ℤ :=
  A.filter fun z => ∃ j ∈ T, u.1*(z : ZMod p)+u.2 ∈ bin p m j

theorem eligible_subset (A : Finset ℤ) (T : Finset ℕ) (p m : ℕ) (u : ZMod p × ZMod p) :
    eligible A T p m u ⊆ A := filter_subset _ _

/-- A Freiman image of an indexed progression is either constant or another progression. -/
theorem labels_constant {k : ℕ} (hk : 2 ≤ k) (T : Set ℕ)
    (hf : ¬ HasAP k ((fun j : ℕ => (j : ℤ)) '' T)) (l : Fin k → ℕ) (hl : ∀ i, l i ∈ T)
    (hs : ∀ a b c d : Fin k, a.val+b.val=c.val+d.val → l a+l b=l c+l d) :
    ∀ i, l i = l ⟨0,by omega⟩ := by
  let z : Fin k := ⟨0,by omega⟩
  let o : Fin k := ⟨1,by omega⟩
  let d : ℤ := (l o : ℤ)-l z
  have hlin (j : ℕ) (hj : j < k) : (l ⟨j,hj⟩ : ℤ) = l z + (j : ℤ)*d := by
    induction j with
    | zero => simp [z]
    | succ j ih =>
      have hj' : j < k := by omega
      have step := hs ⟨j+1,hj⟩ z ⟨j,hj'⟩ o (by simp [z,o])
      have step' : (l ⟨j+1,hj⟩ : ℤ) + l z = l ⟨j,hj'⟩ + (l o : ℤ) := by exact_mod_cast step
      have prev := ih hj'
      rw [Nat.cast_succ, add_mul, one_mul]
      dsimp only [d] at *
      linarith
  have hd : d = 0 := by
    by_contra hn
    exact hf ⟨l z,d,hn,fun i => ⟨l i,hl i,hlin i.val i.isLt⟩⟩
  intro i
  have he := hlin i.val i.isLt
  rw [hd,mul_zero,add_zero] at he
  exact_mod_cast he

theorem eligible_frame {k n p m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hcap : 4*n*m ≤ p)
    (A : Finset ℤ) (T : Finset ℕ) (hT : T ⊆ range n)
    (hf : ¬ HasAP k ((fun j : ℕ => (j : ℤ)) '' (T : Set ℕ))) (u : ZMod p × ZMod p)
    {s : ℤ × ℤ} (hs : s ∈ frames k (eligible A T p m u)) :
    s ∈ frames k A ∧ ∃ j ∈ T, ∀ i : Fin k,
      u.1*((s.1 : ZMod p)+(i.val : ZMod p)*(s.2 : ZMod p))+u.2 ∈ bin p m j := by
  obtain ⟨hd,hs⟩ := (mem_frames hk).mp hs
  refine ⟨(mem_frames hk).mpr ⟨hd,hs.trans (eligible_subset ..)⟩,?_⟩
  let g (i : Fin k) := u.1*((s.1 : ZMod p)+(i.val : ZMod p)*(s.2 : ZMod p))+u.2
  have mem (i : Fin k) : ∃ j ∈ T, g i ∈ bin p m j := by
    obtain ⟨_,ht⟩ := mem_filter.mp (hs (mem_framePts i.isLt s))
    simpa [g] using ht
  choose l hlabel hmem using mem
  have bound (i) := mem_range.mp (hT (hlabel i))
  have all_eq := labels_constant hk (T : Set ℕ) hf l hlabel (fun a b c d he => by
    apply bin_add_indices hm hcap (bound a) (bound b) (bound c) (bound d)
      (hmem a) (hmem b) (hmem c) (hmem d)
    have hcast := congrArg (fun j : ℕ => (j : ZMod p)) he
    push_cast at hcast
    dsimp only [g]
    linear_combination u.1*(s.2 : ZMod p)*hcast)
  exact ⟨l ⟨0,by omega⟩,hlabel _,fun i => all_eq i ▸ hmem i⟩

end Sparse142

/- Exact affine progression counts in a short cyclic interval. -/

namespace Sparse142

open Finset

/-- Number of affine maps which place a whole k-term progression in one guarded bin. -/
def windowCount {p : ℕ} [Fact p.Prime] (k m j : ℕ) (x d : ZMod p) : ℕ :=
  (univ.filter (fun u : ZMod p × ZMod p =>
    ∀ i : Fin k, u.1*(x + (i.val:ZMod p)*d) + u.2 ∈ bin p m j)).card

/-- Integer endpoint offsets of a progression with K steps. -/
def endpointPairs (K m : ℕ) : Finset (ℕ × ℕ) :=
  ((range m) ×ˢ (range m)).filter (fun q => q.1 % K = q.2 % K)

private def normalizeWindow {F : Type*} [Field F] (x d c : F) (hd : d ≠ 0) : F × F ≃ F × F where
  toFun u := (u.1*x+u.2-c, u.1*d)
  invFun v := (v.2/d, v.1+c-(v.2/d)*x)
  left_inv := by
    rintro ⟨a,b⟩
    apply Prod.ext
    all_goals dsimp
    all_goals field_simp
    all_goals ring
  right_inv := by
    rintro ⟨a,b⟩
    apply Prod.ext
    all_goals dsimp
    all_goals field_simp
    all_goals ring

private theorem bin_val {p m j : ℕ} [NeZero p] (hm : m ≤ p) (a : ZMod p) :
    a ∈ bin p m j ↔ (a-((2*m*j:ℕ):ZMod p)).val < m := by
  constructor
  · rintro h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    rw [Nat.cast_add, add_sub_cancel_left, ZMod.val_natCast_of_lt ((mem_range.mp he).trans_le hm)]
    exact mem_range.mp he
  · intro h
    refine mem_image.mpr ⟨_, mem_range.mpr h, ?_⟩
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    ring

/-- Canonical least residue after subtracting the initial position of the window. -/
def windowOffset {p : ℕ} [NeZero p] (r z : ZMod p) (i : ℕ) : ℕ :=
  (r+(i:ZMod p)*z).val

/-- On an interval shorter than half the period, equality of two adjacent
field differences lifts to equality of the corresponding signed integer differences. -/
theorem linear_offsets {p K m : ℕ} [NeZero p] (r z : ZMod p) (hm : 2*m ≤ p)
    (h : ∀ i ≤ K, windowOffset r z i < m) :
    ∀ i ≤ K, (windowOffset r z i : ℤ) =
      (windowOffset r z 0 : ℤ) + (i:ℤ)*((windowOffset r z 1:ℤ)-windowOffset r z 0) := by
  have mid (i : ℕ) (hi : i+2 ≤ K) :
      windowOffset r z (i+2)+windowOffset r z i = 2*windowOffset r z (i+1) := by
    have field : (((windowOffset r z (i+2)+windowOffset r z i : ℕ)):ZMod p) =
        ((2*windowOffset r z (i+1):ℕ):ZMod p) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, windowOffset, ZMod.natCast_zmod_val]
      push_cast
      ring
    have hi0 := h i (by omega)
    have hi1 := h (i+1) (by omega)
    have hi2 := h (i+2) hi
    have eq := congrArg ZMod.val field
    simpa only [ZMod.val_natCast_of_lt (by omega : windowOffset r z (i+2)+windowOffset r z i < p),
      ZMod.val_natCast_of_lt (by omega : 2*windowOffset r z (i+1) < p)] using eq
  have step (i : ℕ) (hi : i+1 ≤ K) :
      (windowOffset r z (i+1):ℤ)-windowOffset r z i = (windowOffset r z 1:ℤ)-windowOffset r z 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have he : (windowOffset r z (i+2):ℤ) + windowOffset r z i = 2*(windowOffset r z (i+1):ℤ) := by
        exact_mod_cast mid i hi
      linarith [ih (by omega)]
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hr := ih (by omega)
    have hs := step i hi
    push_cast
    linarith

private def normalized {p : ℕ} [Fact p.Prime] (K m : ℕ) : Finset (ZMod p × ZMod p) :=
  univ.filter (fun u => ∀ i : Fin (K+1), windowOffset u.1 u.2 i.val < m)

private theorem normalized_iff {p K m : ℕ} [Fact p.Prime] (u : ZMod p × ZMod p) :
    u ∈ normalized K m ↔ ∀ i ≤ K, windowOffset u.1 u.2 i < m := by
  simp only [normalized, mem_filter, mem_univ, true_and]
  exact ⟨fun h i hi => h ⟨i, by omega⟩, fun h i => h i.val (by omega)⟩

private theorem window_normalized {p : ℕ} [Fact p.Prime] (K m j : ℕ) (x d : ZMod p)
    (hm : m ≤ p) (hd : d ≠ 0) :
    windowCount (K+1) m j x d = (normalized (p:=p) K m).card := by
  apply card_equiv (normalizeWindow x d ((2*m*j:ℕ):ZMod p) hd)
  intro u
  simp only [normalized, mem_filter, mem_univ, true_and, bin_val hm]
  apply forall_congr'
  intro i
  have eq : u.1*(x+(i.val:ZMod p)*d)+u.2-((2*m*j:ℕ):ZMod p) =
      (normalizeWindow x d ((2*m*j:ℕ):ZMod p) hd u).1 +
      (i.val:ZMod p)*(normalizeWindow x d ((2*m*j:ℕ):ZMod p) hd u).2 := by
    dsimp [normalizeWindow]
    ring
  rw [windowOffset,eq]

private theorem val_integer {p : ℕ} [NeZero p] (t : ℤ) (h0 : 0 ≤ t) (hp : t < p) :
    (((t:ZMod p).val:ℤ)) = t := by
  lift t to ℕ using h0 with a
  rw [Int.cast_natCast, ZMod.val_natCast_of_lt (by exact_mod_cast hp)]

private theorem normalized_card {p K m : ℕ} [Fact p.Prime] (hK : 0<K) (hm : 2*m ≤ p) :
    (normalized (p:=p) K m).card = (endpointPairs K m).card := by
  let ends (u : ZMod p × ZMod p) := (windowOffset u.1 u.2 0, windowOffset u.1 u.2 K)
  have linear (u : ZMod p × ZMod p) (hu : u ∈ normalized K m) :=
    linear_offsets u.1 u.2 hm ((normalized_iff u).mp hu)
  apply card_nbij ends
  · intro u hu
    have h := (normalized_iff u).mp hu
    have hk := linear u hu K le_rfl
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_range.mpr (h 0 (by omega)), mem_range.mpr (h K le_rfl)⟩, ?_⟩
    apply Int.natCast_modEq_iff.mp
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(windowOffset u.1 u.2 1:ℤ)-windowOffset u.1 u.2 0, ?_⟩
    dsimp [ends]
    linarith
  · intro u hu v hv huv
    have h0 : windowOffset u.1 u.2 0 = windowOffset v.1 v.2 0 := congrArg Prod.fst huv
    have he : windowOffset u.1 u.2 K = windowOffset v.1 v.2 K := congrArg Prod.snd huv
    have hu' := linear u hu K le_rfl
    have hv' := linear v hv K le_rfl
    rw [h0, he] at hu'
    have hz : (windowOffset u.1 u.2 1:ℤ)-windowOffset v.1 v.2 0 =
        (windowOffset v.1 v.2 1:ℤ)-windowOffset v.1 v.2 0 :=
      mul_left_cancel₀ (by exact_mod_cast hK.ne' : (K:ℤ)≠0) (by linarith only [hu', hv'])
    have h1 : windowOffset u.1 u.2 1 = windowOffset v.1 v.2 1 := by omega
    apply Prod.ext
    · simpa [windowOffset] using congrArg (fun n:ℕ => (n:ZMod p)) h0
    · have H0 : u.1=v.1 := by simpa [windowOffset] using congrArg (fun n:ℕ => (n:ZMod p)) h0
      have H1 := congrArg (fun n:ℕ => (n:ZMod p)) h1
      simpa [windowOffset,H0] using H1
  · rintro ⟨a,b⟩ he
    obtain ⟨hab, hmod⟩ := mem_filter.mp he
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have ham := mem_range.mp ha
    have hbm := mem_range.mp hb
    obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr
      (show a ≡ b [MOD K] from hmod))
    have hoff (i : ℕ) (hi : i ≤ K) :
        (windowOffset (a:ZMod p) (d:ZMod p) i : ℤ) = (a:ℤ)+(i:ℤ)*d ∧
        windowOffset (a:ZMod p) (d:ZMod p) i < m := by
      have hi' : (i:ℤ) ≤ K := by exact_mod_cast hi
      have hma : (a:ℤ) < m := by exact_mod_cast ham
      have hmb : (b:ℤ) < m := by exact_mod_cast hbm
      have hadd : 0 ≤ (a:ℤ)+(i:ℤ)*d ∧ (a:ℤ)+(i:ℤ)*d < m := by
        by_cases hd0 : 0 ≤ d
        · have hmul := mul_le_mul_of_nonneg_right hi' hd0
          exact ⟨by positivity, by linarith⟩
        · have hmul := mul_le_mul_of_nonpos_right hi' (by omega : d≤0)
          have hn : (i:ℤ)*d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
          exact ⟨by linarith only [hmul, hd, Int.natCast_nonneg b], by linarith⟩
      have hh := val_integer (p:=p) ((a:ℤ)+(i:ℤ)*d) hadd.1 (by
        have hmp : (m:ℤ) ≤ p := by exact_mod_cast (show m≤p by omega)
        omega)
      push_cast at hh
      exact ⟨hh, Int.ofNat_lt.mp (hh.trans_lt hadd.2)⟩
    refine ⟨((a:ZMod p),(d:ZMod p)), (normalized_iff _).mpr (fun i hi => (hoff i hi).2), ?_⟩
    apply Prod.ext
    · change windowOffset (a:ZMod p) (d:ZMod p) 0 = a
      exact_mod_cast (by simpa using (hoff 0 (by omega)).1 : (windowOffset (a:ZMod p) (d:ZMod p) 0:ℤ) = a)
    · change windowOffset (a:ZMod p) (d:ZMod p) K = b
      exact_mod_cast (by linarith only [(hoff K le_rfl).1, hd] : (windowOffset (a:ZMod p) (d:ZMod p) K:ℤ)=b)

theorem windowCount_eq_endpoints {p : ℕ} [Fact p.Prime] (k m j : ℕ) (x d : ZMod p)
    (hk : 2≤k) (hm : 2*m≤p) (hd : d≠0) :
    windowCount k m j x d = (endpointPairs (k-1) m).card := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  simpa using (window_normalized K m j x d (by omega) hd).trans
    (normalized_card (K:=K) (by omega) hm)


/-- If m = K*q+r, r of the residue classes have q+1 offsets, and the
remaining classes have q. Ordered endpoint pairs are counted within each class. -/
theorem endpointPairs_count (K m : ℕ) (hK : 0<K) :
    (endpointPairs K m).card = (m%K)*(m/K+1)^2 + (K-m%K)*(m/K)^2 := by
  let F (r : ℕ) := (range m).filter (fun i => i%K=r)
  have hcount (r : ℕ) (hr : r<K) : (F r).card=m/K+if r < m%K then 1 else 0 := by
    have hh := Nat.count_modEq_card m hK r
    rw [Nat.count_eq_card_filter_range] at hh
    simpa only [F, Nat.ModEq, Nat.mod_eq_of_lt hr] using hh
  have fiber (r : ℕ) : (endpointPairs K m).filter (fun e => e.1%K=r) = (F r) ×ˢ (F r) := by
    ext e
    simp only [endpointPairs,F,mem_product,mem_filter]
    aesop
  have hd (e : ℕ × ℕ) (_ : e ∈ endpointPairs K m) : e.1%K ∈ range K := mem_range.mpr (Nat.mod_lt _ hK)
  let R := m%K
  let Q := m/K
  have hrK : R≤K := (Nat.mod_lt m hK).le
  let term (r : ℕ) := (Q+(if r<R then 1 else 0))^2
  calc
    _ = ∑ r ∈ range K, ((endpointPairs K m).filter (fun e => e.1%K=r)).card :=
      card_eq_sum_card_fiberwise hd
    _ = ∑ r ∈ range K, term r := by
      apply sum_congr rfl
      intro r hr
      rw [fiber, card_product, hcount r (mem_range.mp hr), ← pow_two]
    _ = ∑ r ∈ range (R+(K-R)), term r := by rw [Nat.add_sub_of_le hrK]
    _ = _ := by
      rw [sum_range_add]
      have hlo : ∑ r ∈ range R, term r = R*(Q+1)^2 := by
        simpa only [card_range] using (sum_const_nat (s:=range R) (f:=term) (m:=(Q+1)^2)
          (fun r hr => by simp [term, mem_range.mp hr]))
      have hhi : ∑ r ∈ range (K-R), term (R+r) = (K-R)*Q^2 := by
        simpa only [card_range] using (sum_const_nat (s:=range (K-R))
          (f:=fun r => term (R+r)) (m:=Q^2) (fun r _ => by simp [term]))
      rw [hlo,hhi]

theorem windowCount_scaled {p : ℕ} [Fact p.Prime] (k m j : ℕ) (x d : ZMod p)
    (hk : 2≤k) (hm : 2*m≤p) (hd : d≠0) :
    (k-1)*windowCount k m j x d = m^2 + m%(k-1)*((k-1)-m%(k-1)) := by
  rw [windowCount_eq_endpoints k m j x d hk hm hd, endpointPairs_count _ _ (by omega)]
  let K := k-1
  let Q := m/K
  let R := m%K
  let L := K-R
  have hK : 0<K := by dsimp [K]; omega
  have hs : L+R=K := Nat.sub_add_cancel (Nat.mod_lt m hK).le
  have hs' : K*Q+R=m := Nat.div_add_mod m K
  change K*(R*(Q+1)^2+L*Q^2)=m^2+R*L
  calc
    _ = (L+R)*(R*(Q+1)^2+L*Q^2) := by rw [hs]
    _ = ((L+R)*Q+R)^2+R*L := by ring
    _ = _ := by rw [hs, hs']

theorem windowCount_of_dvd {p : ℕ} [Fact p.Prime] (k m j : ℕ) (x d : ZMod p)
    (hk : 2≤k) (hm : 2*m≤p) (hd : d≠0) (hdiv : k-1 ∣ m) :
    (k-1)*windowCount k m j x d = m^2 := by
  simp [windowCount_scaled k m j x d hk hm hd, Nat.mod_eq_zero_of_dvd hdiv]

theorem windowCount_bound {p : ℕ} [Fact p.Prime] (k m j : ℕ) (x d : ZMod p)
    (hk : 2≤k) (hm : 2*m≤p) (hd : d≠0) :
    (k-1)*windowCount k m j x d ≤ (k-1)*m + m^2 := by
  rw [windowCount_scaled k m j x d hk hm hd, add_comm (m^2)]
  apply Nat.add_le_add_right
  rw [mul_comm (k-1) m]
  exact Nat.mul_le_mul (Nat.mod_le _ _) (Nat.sub_le _ _)

theorem windowCount_three {p : ℕ} [Fact p.Prime] (m j : ℕ) (x d : ZMod p)
    (hm : 2*m≤p) (hd : d≠0) : windowCount 3 m j x d = (m^2+1)/2 := by
  have h := windowCount_scaled 3 m j x d (by decide) hm hd
  change 2*windowCount 3 m j x d = m^2 + m%2*(2-m%2) at h
  have hp := Nat.mod_lt m (by decide : 0<2)
  rcases (show m%2=0 ∨ m%2=1 by omega) with he | he <;> rw [he] at h <;> simp at h <;> omega

end Sparse142

/- The sum of the per-bin candidate weights admits a common alteration bound. -/

namespace Sparse142
open Finset

noncomputable def cellMass {p : ℕ} (m j : ℕ) (A : Finset ℤ) (w : ℤ→ℕ)
    (u : ZMod p × ZMod p) : ℕ := by
  classical
  exact ∑ z∈A, if u.1*(z:ZMod p)+u.2∈bin p m j then w z else 0

def whole {p : ℕ} (k m j : ℕ) (u : ZMod p × ZMod p) (s : ℤ × ℤ) : Prop :=
  ∀ i : Fin k, u.1*((s.1:ZMod p)+(i.val:ZMod p)*(s.2:ZMod p))+u.2∈bin p m j

noncomputable def cellCost {p : ℕ} (k m j : ℕ) (A : Finset ℤ) (w : ℤ→ℕ)
    (u : ZMod p × ZMod p) : ℕ := by
  classical
  exact ∑ s∈frames k A, if whole k m j u s then frameMin k w s else 0

theorem cell_mass_sum {p n m : ℕ} (hm : 0 < m) (hp : 4*n*m≤p) (A : Finset ℤ)
    (T : Finset ℕ) (hT : T⊆range n) (w : ℤ→ℕ) (u : ZMod p × ZMod p) :
    (∑ j∈T, cellMass m j A w u) = ∑z∈eligible A T p m u, w z := by
  classical
  unfold cellMass eligible
  rw [sum_comm, sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases he : ∃ j∈T, u.1*(z:ZMod p)+u.2∈bin p m j
  · obtain ⟨j,hj,hz⟩ := he
    rw [if_pos ⟨j,hj,hz⟩,sum_eq_single_of_mem j hj]
    · rw [if_pos hz]
    · intro i hi hne
      rw [if_neg]
      exact fun h => disjoint_left.mp (bin_disjoint hm hp (mem_range.mp (hT hi))
        (mem_range.mp (hT hj)) hne) h hz
  · rw [if_neg he]
    exact sum_eq_zero fun j hj => if_neg (fun hz => he ⟨j,hj,hz⟩)

theorem cell_cost_sum {k n p m : ℕ} (hk : 2≤k) (hm : 0 < m) (hp : 4*n*m≤p)
    (A : Finset ℤ) (T : Finset ℕ) (hT : T⊆range n)
    (hf : ¬ HasAP k ((fun i : ℕ => (i:ℤ)) '' (T : Set ℕ)))
    (w : ℤ→ℕ) (u : ZMod p × ZMod p) :
    (∑ e∈frames k (eligible A T p m u),frameMin k w e) ≤
        ∑j∈T,cellCost k m j A w u := by
  classical
  let H := frames k (eligible A T p m u)
  have sub : H⊆frames k A := fun s hs => (eligible_frame hk hm hp A T hT hf u hs).1
  let cost (s : ℤ × ℤ) (j : ℕ) := if whole k m j u s then frameMin k w s else 0
  calc
    _ ≤ ∑ s∈H, ∑j∈T, cost s j := by
      apply sum_le_sum
      intro s hs
      obtain ⟨j,hj,hh⟩ := (eligible_frame hk hm hp A T hT hf u hs).2
      have he : cost s j=frameMin k w s := if_pos hh
      rw [←he]
      exact single_le_sum (fun i _ => Nat.zero_le (cost s i)) hj
    _ ≤ ∑ s∈frames k A, ∑j∈T, cost s j :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = _ := sum_comm

theorem cell_budget {k n p m M : ℕ} (hk : 2≤k) (hm : 0 < m) (hp : 4*n*m≤p)
    (A : Finset ℤ) (T : Finset ℕ) (hT : T⊆range n)
    (hf : ¬ HasAP k ((fun i : ℕ => (i:ℤ)) '' (T : Set ℕ))) (w : ℤ→ℕ)
    (bound : ∀ B⊆A, ¬HasAP k (B:Set ℤ) → (∑b∈B,w b)≤M)
    (u : ZMod p × ZMod p) :
    (∑j∈T,cellMass m j A w u) ≤ M+∑j∈T,cellCost k m j A w u := by
  obtain ⟨B,hB,hfree,h⟩ := frame_alteration hk (eligible A T p m u) w
  rw [cell_mass_sum hm hp A T hT]
  exact h.trans (Nat.add_le_add (bound B (hB.trans (filter_subset _ _)) hfree)
    (cell_cost_sum hk hm hp A T hT hf w u))

end Sparse142

/- Sum the weight of points and of complete progression frames over all affine parameters. -/

namespace Sparse142
open Finset

theorem cellMass_marginal {p n m j : ℕ} [Fact p.Prime] (hm : 0 < m) (hp : 4*n*m ≤ p)
    (hj : j < n) (A : Finset ℤ) (w : ℤ → ℕ) :
    (∑ u : ZMod p × ZMod p, cellMass m j A w u) = p*m*(∑ a ∈ A, w a) := by
  classical
  unfold cellMass
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro a _
  simpa only [bin_card hm hp hj] using affine_one_weight (a : ZMod p) (bin p m j) (w a)

private theorem frame_step_ne {k p : ℕ} {A : Finset ℤ} {s : ℤ × ℤ} (hk : 2 ≤ k)
    (hin : Set.InjOn (fun z : ℤ => (z : ZMod p)) (A : Set ℤ)) (hs : s ∈ frames k A) :
    (s.2 : ZMod p) ≠ 0 := by
  obtain ⟨hd,hpts⟩ := (mem_frames hk).mp hs
  have h0 : s.1 ∈ A := by
    simpa using hpts (mem_framePts (i:=0) (by omega : 0 < k) s)
  have h1 : s.1 + s.2 ∈ A := by
    simpa using hpts (mem_framePts (i:=1) (by omega : 1 < k) s)
  intro h
  have he := hin h1 h0 (show ((s.1+s.2 : ℤ) : ZMod p) = (s.1 : ZMod p) by simp [h])
  omega

theorem cellCost_windows {p : ℕ} [Fact p.Prime] (k m j : ℕ) (A : Finset ℤ) (w : ℤ → ℕ) :
    (∑ u : ZMod p × ZMod p, cellCost k m j A w u) =
      ∑ s ∈ frames k A, windowCount k m j (s.1 : ZMod p) (s.2 : ZMod p) * frameMin k w s := by
  classical
  unfold cellCost
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
  unfold windowCount
  apply congrArg (fun v : Finset (ZMod p × ZMod p) => v.card * frameMin k w s)
  exact Finset.filter_congr_decidable univ
    (fun u : ZMod p × ZMod p => ∀ i : Fin k,
      u.1*((s.1 : ZMod p)+(i.val : ZMod p)*(s.2 : ZMod p))+u.2 ∈ bin p m j)
    (fun u => Classical.propDecidable (whole k m j u s))

theorem cellCost_marginal_exact {p k m : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (hwidth : 2*m ≤ p)
    (j : ℕ) (A : Finset ℤ) (w : ℤ → ℕ)
    (hin : Set.InjOn (fun z : ℤ => (z : ZMod p)) (A : Set ℤ)) :
    (k-1)*(∑ u : ZMod p × ZMod p, cellCost k m j A w u) =
      (m^2 + (m%(k-1))*((k-1)-m%(k-1)))*(∑ s ∈ frames k A, frameMin k w s) := by
  rw [cellCost_windows, mul_sum, mul_sum]
  apply sum_congr rfl
  intro s hs
  rw [← Nat.mul_assoc, windowCount_scaled k m j _ _ hk hwidth (frame_step_ne hk hin hs)]

theorem cellCost_marginal {p k m : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (hwidth : 2*m ≤ p)
    (j : ℕ) (A : Finset ℤ) (w : ℤ → ℕ)
    (hin : Set.InjOn (fun z : ℤ => (z : ZMod p)) (A : Set ℤ)) :
    (k-1)*(∑ u : ZMod p × ZMod p, cellCost k m j A w u) ≤
      ((k-1)*m+m^2)*(∑ s ∈ frames k A, frameMin k w s) := by
  rw [cellCost_windows, mul_sum, mul_sum]
  apply sum_le_sum
  intro s hs
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (windowCount_bound k m j _ _ hk hwidth (frame_step_ne hk hin hs))

end Sparse142

namespace Sparse142
open Finset

/-- Sum the fixed-map deletion inequalities over the affine group. Each point
has a known marginal and each whole progression has a bounded marginal. -/
theorem alteration_average {U : Type*} [Fintype U] (T : Finset ℕ)
    {p m d W M E : ℕ} (hU : Fintype.card U=p^2) (P L : ℕ→U→ℕ)
    (pointwise : ∀ u, (∑ j∈T, P j u) ≤ M + ∑ j∈T, L j u)
    (points : ∀ j∈T, (∑u, P j u)=p*m*W)
    (frames : ∀ j∈T, d*(∑u, L j u) ≤ (d*m+m^2)*E) :
    d*m*p*T.card*W ≤ d*p^2*M+T.card*(d*m+m^2)*E := by
  classical
  have h₁ : T.card*(p*m*W) ≤ p^2*M+∑j∈T, ∑u,L j u := calc
    _ = ∑j∈T, ∑u, P j u := by
      rw [sum_congr rfl points]; simp
    _ = ∑u, ∑j∈T, P j u := sum_comm
    _ ≤ ∑u, (M+∑j∈T,L j u) := sum_le_sum fun u _ => pointwise u
    _ = _ := by rw [sum_add_distrib,sum_comm (s:=univ) (t:=T)]; simp [hU]
  have h₂ : d*(∑j∈T, ∑u,L j u) ≤ T.card*((d*m+m^2)*E) := calc
    _ = ∑j∈T, d*(∑u,L j u) := mul_sum ..
    _ ≤ ∑_j∈T, (d*m+m^2)*E := sum_le_sum frames
    _ = _ := by simp
  have h₃ := Nat.mul_le_mul_left d h₁
  nlinarith only [h₂,h₃]

end Sparse142

namespace Sparse142

/-- Passing along arbitrarily large separated prime models only uses the
integrality of a possible unit deficit. The two discarded endpoint remainders
are of lower order in the prime modulus. -/
theorem eliminate_modulus (a d t W M E : ℕ)
    (h : ∀ N : ℕ, ∃ p m : ℕ, N≤p ∧ a*m≤p ∧ p≤a*m+a ∧
      d*m*p*t*W ≤ d*p^2*M+t*(d*m+m^2)*E) :
    a*d*t*W ≤ d*a^2*M+t*E := by
  let loss := d*a^2*t*W + t*a*d*E
  obtain ⟨p,m,hbig,hl,hu,hf⟩ := h (loss+1)
  have hpos : 0 < p := by omega
  have h1 := Nat.mul_le_mul_left (d*a*p*t*W) hu
  have h2 := Nat.mul_le_mul_left (a^2) hf
  have h3 := Nat.mul_le_mul_left (t*a*d*E) hl
  have h4 := Nat.mul_le_mul_left (t*E) (Nat.pow_le_pow_left hl 2)
  have main : (p*p)*(a*d*t*W) ≤ (p*p)*(d*a^2*M+t*E) + p*loss := by
    dsimp only [loss]
    nlinarith only [h1,h2,h3,h4]
  by_contra! neq
  have unit := Nat.mul_le_mul_left (p*p) (show d*a^2*M+t*E+1 ≤ a*d*t*W by omega)
  have e := Nat.mul_lt_mul_of_pos_left (show loss<p by omega) hpos
  nlinarith only [main,unit,e]

end Sparse142

/- Eliminate the finite modulus and retain the energy of the original support. -/

namespace Sparse142
open Finset

theorem prime_on_support (A : Finset ℤ) (bound : ℕ) :
    ∃ p : ℕ, p.Prime ∧ bound≤p ∧ Set.InjOn (fun z : ℤ => (z:ZMod p)) (A:Set ℤ) := by
  classical
  let D := (A ×ˢ A).sup (fun v : ℤ × ℤ => (v.2-v.1).natAbs)
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max bound (D+1))
  refine ⟨p,hprime,(le_max_left _ _).trans hp,?_⟩
  intro a ha b hb eq
  have limit : (b-a).natAbs ≤ D := Finset.le_sup (s:=A ×ˢ A)
    (f:=fun v : ℤ × ℤ => (v.2-v.1).natAbs) (b:=(a,b)) (mem_product.mpr ⟨ha,hb⟩)
  have small : (b-a).natAbs < p := by have := (le_max_right _ _).trans hp; omega
  have div := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp eq
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div (by simpa using small))).symm

/-- Scale-sensitive transfer. The template length L can differ from the
size and diameter of the integer support A. The loss involves its actual
k-term progressions, weighted by their lightest term. -/
theorem energy_support {k L : ℕ} (hk : 2≤k) (A : Finset ℤ) (T : Finset ℕ)
    (hT : T⊆range L) (hf : ¬ HasAP k ((fun j : ℕ => (j:ℤ)) '' (T:Set ℕ)))
    (w : ℤ→ℕ) : ∃ B⊆A, ¬HasAP k (B:Set ℤ) ∧
      4*L*(k-1)*T.card*(∑a∈A,w a) ≤
        (k-1)*(4*L)^2*(∑b∈B,w b) + T.card*(∑s∈frames k A,frameMin k w s) := by
  classical
  let options := A.powerset.filter (fun B : Finset ℤ => ¬ HasAP k (B:Set ℤ))
  have empty : ∅ ∈ options := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (empty_subset _),?_⟩
    rintro ⟨a,d,_,h⟩
    simpa using h ⟨0,by omega⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image options (fun B => ∑z∈B,w z) ⟨∅,empty⟩
  obtain ⟨hsub,hfree⟩ := mem_filter.mp hB
  refine ⟨B,mem_powerset.mp hsub,hfree,?_⟩
  by_cases hL : L=0
  · simp [hL]
  apply eliminate_modulus
  intro N
  obtain ⟨p,prime,hp,injective⟩ := prime_on_support A (max N (32*L^2))
  let _ : Fact p.Prime := ⟨prime⟩
  obtain ⟨m,hm,cap,ceil,_⟩ := choose_scale (Nat.pos_of_ne_zero hL) ((le_max_right _ _).trans hp)
  refine ⟨p,m,(le_max_left _ _).trans hp,cap,ceil,?_⟩
  have hhalf : 2*m≤p := by
    have hl : 1≤L := Nat.pos_of_ne_zero hL
    have h := Nat.mul_le_mul_right m (show 2≤4*L by omega)
    omega
  apply alteration_average T (U:=ZMod p × ZMod p) (by simp [pow_two])
    (fun j u => cellMass m j A w u) (fun j u => cellCost k m j A w u)
  · exact cell_budget hk hm cap A T hT hf w (fun S hs hfree =>
      hmax _ (mem_filter.mpr ⟨mem_powerset.mpr hs,hfree⟩))
  · exact fun j hj => cellMass_marginal hm cap (mem_range.mp (hT hj)) A w
  · exact fun j _ => cellCost_marginal hk hhalf j A w injective

end Sparse142

namespace Sparse142
open Finset

/-- The possible choices on the shorter side of each midpoint in an ordered set. -/
def tripleCapacity (n : ℕ) := ∑ j ∈ range n, min j (n-1-j)

private theorem tripleCapacity_step (n : ℕ) : tripleCapacity (n+2) = tripleCapacity n + n := by
  unfold tripleCapacity
  rw [sum_range_succ, sum_range_succ']
  have h (j : ℕ) (hj : j < n) : min (j+1) (n+2-1-(j+1)) = min j (n-1-j) + 1 := by omega
  simp only [show n+2-1-(n+1)=0 by omega, _root_.min_zero, _root_.zero_min, add_zero]
  rw [Finset.sum_congr rfl (fun j hj => h j (mem_range.mp hj)), sum_add_distrib]
  simp

theorem tripleCapacity_eq (n : ℕ) : tripleCapacity n = (n-1)^2 / 4 := by
  suffices h : 4*tripleCapacity n ≤ (n-1)^2 ∧ (n-1)^2 < 4*tripleCapacity n+4 by omega
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    rw [tripleCapacity_step]
    cases n with
    | zero => decide
    | succ n =>
      simp only [Nat.succ_sub_one, show n+1+2-1=n+2 by omega] at *
      constructor <;> nlinarith [ih.1, ih.2]

theorem tripleCapacity_four (n : ℕ) : 4*tripleCapacity n + 2*n = n^2+n%2 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    rw [tripleCapacity_step, show (n+2)%2=n%2 by omega]
    nlinarith only [ih]

theorem tripleCapacity_ratio {m n : ℕ} (hmn : m ≤ n) :
    n*tripleCapacity m ≤ m*tripleCapacity n := by
  rcases eq_or_lt_of_le hmn with rfl | h
  · exact le_rfl
  by_cases h0 : m = 0
  · subst m; simp [tripleCapacity]
  have h₁ : m^2 + 1 ≤ m*n := by
    have hh := Nat.mul_le_mul_left m h
    nlinarith only [hh, Nat.pos_of_ne_zero h0]
  have h₂ := Nat.mul_le_mul_left n h₁
  have h₃ := Nat.mul_le_mul_left n (show m%2 ≤ 1 by omega)
  have h₄ := congrArg (fun a => n*a) (tripleCapacity_four m)
  have h₅ := congrArg (fun a => m*a) (tripleCapacity_four n)
  nlinarith only [h₂,h₃,h₄,h₅,Nat.zero_le (m*(n%2))]

end Sparse142

namespace Sparse142
open Finset

theorem card_frames_le_capacity {k : ℕ} (hk : 3 ≤ k) (A : Finset ℤ) :
    (frames k A).card ≤ tripleCapacity A.card := by
  classical
  let e := A.orderIsoOfFin rfl
  let rank (x : ℤ) := if h : x ∈ A then ((e.symm ⟨x,h⟩).val) else 0
  have bound {x : ℤ} (hx : x ∈ A) : rank x < A.card := by
    simpa only [rank,dif_pos hx] using (e.symm ⟨x,hx⟩).isLt
  have strict {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A) (hlt : x < y) : rank x < rank y := by
    simp only [rank,dif_pos hx,dif_pos hy]
    change e.symm ⟨x,hx⟩ < e.symm ⟨y,hy⟩
    exact (e.symm.strictMono (show (⟨x,hx⟩ : A) < ⟨y,hy⟩ from hlt))
  have inj {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A) (hr : rank x = rank y) : x = y := by
    rcases lt_trichotomy x y with h | h | h
    · have := strict hx hy h; omega
    · exact h
    · have := strict hy hx h; omega
  let mid (p : ℤ × ℤ) := p.1 + p.2
  let last (p : ℤ × ℤ) := p.1 + 2*p.2
  have terms {p : ℤ × ℤ} (hp : p ∈ frames k A) :
      0 < p.2 ∧ p.1 ∈ A ∧ mid p ∈ A ∧ last p ∈ A := by
    obtain ⟨hd,hs⟩ := (mem_frames (by omega) : p ∈ frames k A ↔ _).mp hp
    exact ⟨hd, by simpa using hs (mem_framePts (i:=0) (by omega : 0 < k) p),
      by simpa [mid] using hs (mem_framePts (i:=1) (by omega : 1 < k) p),
      by simpa [last] using hs (mem_framePts (i:=2) (by omega : 2 < k) p)⟩
  rw [Finset.card_eq_sum_card_fiberwise (f:=fun p => rank (mid p)) (t:=range A.card)
    (fun p hp => mem_range.mpr (bound (terms hp).2.2.1))]
  apply Finset.sum_le_sum
  intro j _
  let F := (frames k A).filter fun p => rank (mid p) = j
  change F.card ≤ min j (A.card-1-j)
  have info {p} (hp : p ∈ F) := (mem_filter.mp hp : p ∈ frames k A ∧ rank (mid p) = j)
  have hmid {p q : ℤ × ℤ} (hp : p ∈ F) (hq : q ∈ F) : mid p = mid q :=
    inj (terms (info hp).1).2.2.1 (terms (info hq).1).2.2.1
      ((info hp).2.trans (info hq).2.symm)
  apply le_min
  · have h : F.card ≤ (range j).card := by
      apply Finset.card_le_card_of_injOn (fun p => rank p.1)
      · intro p hp
        have h := terms (info hp).1
        rw [← (info hp).2]
        exact mem_range.mpr (strict h.2.1 h.2.2.1 (by dsimp only [mid]; omega))
      · intro p hp q hq eq
        have h₁ := inj (terms (info hp).1).2.1 (terms (info hq).1).2.1 eq
        have h₂ := hmid hp hq
        dsimp only [mid] at h₂
        exact Prod.ext h₁ (by omega)
    simpa using h
  · have h : F.card ≤ (Finset.Ioo j A.card).card := by
      apply Finset.card_le_card_of_injOn (fun p => rank (last p))
      · intro p hp
        have h := terms (info hp).1
        rw [← (info hp).2]
        exact Finset.mem_Ioo.mpr ⟨strict h.2.2.1 h.2.2.2 (by dsimp only [last,mid]; omega),bound h.2.2.2⟩
      · intro p hp q hq eq
        have h₁ := inj (terms (info hp).1).2.2.2 (terms (info hq).1).2.2.2 eq
        have h₂ := hmid hp hq
        dsimp only [last,mid] at h₁ h₂
        exact Prod.ext (by omega) (by omega)
    rw [Nat.card_Ioo] at h
    omega

/-- Any length of at least three has at most as many progressions as the number
of three-term progressions in an interval of the same cardinality. -/
theorem card_frames_le {k : ℕ} (hk : 3 ≤ k) (A : Finset ℤ) :
    (frames k A).card ≤ (A.card-1)^2 / 4 := by
  simpa only [tripleCapacity_eq] using card_frames_le_capacity hk A

end Sparse142

namespace Sparse142
open Finset

/-- The sum of finite nonnegative integer weights counts their nonempty levels. -/
theorem sum_level_card {α : Type*} [DecidableEq α] (A : Finset α) (w : α → ℕ)
    (M : ℕ) (hb : ∀ a ∈ A, w a ≤ M) :
    (∑ a ∈ A, w a) = ∑ t ∈ range M, (A.filter (fun a => t < w a)).card := by
  have point (a : α) (ha : a ∈ A) : w a = ∑ t ∈ range M, if t < w a then 1 else 0 := by
    have ht : (range M).filter (fun t => t < w a) = range (w a) := by
      ext t
      simp only [mem_filter, mem_range]
      have := hb a ha
      omega
    rw [← Finset.sum_filter, ht]
    simp
  trans ∑ a ∈ A, ∑ t ∈ range M, if t < w a then 1 else 0
  · exact sum_congr rfl point
  · rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [← Finset.sum_filter]
    simp

end Sparse142

namespace Sparse142
open Finset

/-- Bounds on each unweighted level set hold for sums of the minimum weights. -/
theorem weighted_frames_of_layer_bound {k c d : ℕ} (hk : 2 ≤ k) (A : Finset ℤ) (w : ℤ → ℕ)
    (hbound : ∀ L ⊆ A, c * (frames k L).card ≤ d*L.card) :
    c * (∑ p ∈ frames k A, frameMin k w p) ≤ d * (∑ a ∈ A, w a) := by
  classical
  let M := A.sup w
  have hM {a : ℤ} (ha : a ∈ A) : w a ≤ M := Finset.le_sup ha
  have hF {p : ℤ × ℤ} (hp : p ∈ frames k A) : frameMin k w p ≤ M := by
    obtain ⟨a,ha,e⟩ := exists_frameMin (by omega : 0 < k) w p
    rw [← e]
    exact hM (((mem_frames (by omega)).mp hp).2 ha)
  rw [sum_level_card (frames k A) (frameMin k w) M (fun _ => hF),
    sum_level_card A w M (fun _ => hM), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  let L := A.filter fun a => t < w a
  have hsub : ((frames k A).filter fun p => t < frameMin k w p) ⊆ frames k L := by
    intro p hp
    obtain ⟨hp,hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨hstep,hpts⟩ := (mem_frames (by omega)).mp hp
    refine (mem_frames (by omega)).mpr ⟨hstep,fun x hx => Finset.mem_filter.mpr ⟨hpts hx,?_⟩⟩
    exact hm.trans_le (frameMin_le (by omega) w hx)
  calc
    c * _ ≤ c * (frames k L).card := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ ≤ d * L.card := hbound L (Finset.filter_subset _ _)

/-- Any hereditary quadratic bound for unweighted progression counts lifts to
the same coefficient for the sum of the minimum weights. -/
theorem weighted_frames_of_card {k c : ℕ} (hk : 2 ≤ k) (A : Finset ℤ) (w : ℤ → ℕ)
    (hcount : ∀ L ⊆ A, c * (frames k L).card ≤ L.card^2) :
    c * (∑ p ∈ frames k A, frameMin k w p) ≤ A.card * (∑ a ∈ A, w a) := by
  apply weighted_frames_of_layer_bound hk
  intro L hL
  calc
    c * (frames k L).card ≤ L.card^2 := hcount L hL
    _ ≤ A.card * L.card := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (Finset.card_le_card hL)

/-- Four times the minimum-weight sum over all positively oriented progressions
of length at least three is bounded by the support size times its total weight. -/
theorem weighted_frames {k : ℕ} (hk : 3 ≤ k) (A : Finset ℤ) (w : ℤ → ℕ) :
    4 * (∑ p ∈ frames k A, frameMin k w p) ≤ A.card * (∑ a ∈ A, w a) := by
  apply weighted_frames_of_card (by omega)
  intro L _
  calc
    4*(frames k L).card ≤ 4*((L.card-1)^2/4) := Nat.mul_le_mul_left _ (card_frames_le hk L)
    _ ≤ (L.card-1)^2 := Nat.mul_div_le _ _
    _ ≤ L.card^2 := Nat.pow_le_pow_left (Nat.sub_le _ _) _

/-- The finite weighted constant is sharp at length three, as witnessed by an
integer interval with weight one at every point. -/
theorem weighted_frames_sharp {k : ℕ} (hk : 3 ≤ k) (A : Finset ℤ) (w : ℤ → ℕ) :
    A.card * (∑ p ∈ frames k A, frameMin k w p) ≤
      ((A.card-1)^2/4) * (∑ a ∈ A, w a) := by
  rw [← tripleCapacity_eq]
  apply weighted_frames_of_layer_bound (by omega)
  intro L hL
  calc
    A.card * (frames k L).card ≤ A.card * tripleCapacity L.card :=
      Nat.mul_le_mul_left _ (card_frames_le_capacity hk L)
    _ ≤ L.card * tripleCapacity A.card := tripleCapacity_ratio (Finset.card_le_card hL)
    _ = _ := Nat.mul_comm ..

end Sparse142

namespace Sparse142
open Finset

/-- Consecutive integers realize the upper bound for the number of three-term progressions. -/
theorem card_frames_interval (n : ℕ) :
    (frames 3 (Ico (0 : ℤ) (n : ℤ))).card = (n-1)^2/4 := by
  let A := Ico (0 : ℤ) (n : ℤ)
  have ca : A.card = n := by simp [A,Int.card_Ico]
  apply le_antisymm
  · simpa [ca] using card_frames_le (k:=3) (by decide) A
  · rw [← tripleCapacity_eq]
    let mid (p : ℤ × ℤ) := (p.1+p.2).toNat
    have hm {p} (hp : p ∈ frames 3 A) : mid p ∈ range n := by
      have hpt := ((mem_frames (by decide : 2 ≤ 3)).mp hp).2
        (mem_framePts (i:=1) (by decide : 1 < 3) p)
      have hh : p.1+p.2 ∈ A := by simpa using hpt
      obtain ⟨hs,hl⟩ := Finset.mem_Ico.mp hh
      apply mem_range.mpr
      dsimp only [mid]
      omega
    rw [Finset.card_eq_sum_card_fiberwise (f:=mid) (t:=range n) (fun _ => hm)]
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    let f (i : ℕ) : ℤ × ℤ := ((j:ℤ)-(i+1),(i:ℤ)+1)
    change min j (n-1-j) ≤ _
    rw [← Finset.card_range (min j (n-1-j))]
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      have hi' := mem_range.mp hi
      have hi₁ : i < j := lt_of_lt_of_le hi' (min_le_left ..)
      have hi₂ : i < n-1-j := lt_of_lt_of_le hi' (min_le_right ..)
      apply mem_filter.mpr
      constructor
      · apply (mem_frames (by decide : 2 ≤ 3)).mpr
        refine ⟨by dsimp [f]; omega, ?_⟩
        intro x hx
        obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
        have hs' : s < 3 := mem_range.mp hs
        apply mem_Ico.mpr
        interval_cases s <;> dsimp only [f] <;> norm_num <;> omega
      · dsimp only [mid,f]
        simp
    · intro i _ j _ eq
      have := congrArg Prod.snd eq
      dsimp only [f] at this
      omega

end Sparse142

/- Ordered-block charging for arithmetic progressions, following Ábrego, Fernández-Merchant,
Katz, and Kolesnikov, *On the Number of Similar Instances of a Pattern in a Finite Set*,
Theorem 2, Section 6 (Electronic Journal of Combinatorics 23 (2016), P4.39). -/

namespace Sparse142

open Finset

private theorem block_crossing {d : ℕ} (b : ℕ → ℕ) (hend : b d < d)
    (hmono : ∀ i < d, b i ≤ b (i+1)) :
    ∃ i < d, b i=i ∧ b (i+1)=i := by
  have h : ∃ j, b j < j := ⟨d,hend⟩
  let j := Nat.find h
  have hj : b j < j := Nat.find_spec h
  have hjd : j ≤ d := Nat.find_min' h hend
  have hj0 : j≠0 := by omega
  obtain ⟨i, he⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hil : i < j := by omega
  have hprev : ¬ b i < i := Nat.find_min h hil
  have him := hmono i (by omega)
  refine ⟨i, by omega, ?_⟩
  rw [he] at hj
  change b (i+1) < i+1 at hj
  omega

/-- For any orderly division into k-1 blocks, different frames charge different
strictly ordered pairs from single blocks. Empty blocks are permitted. -/
theorem frames_by_blocks (k : ℕ) (A : Finset ℤ) (hk : 2≤k) (b : ℤ → ℕ)
    (hb : ∀ x ∈ A, b x < k-1) (hmono : MonotoneOn b (A : Set ℤ)) :
    (frames k A).card ≤ ∑ i ∈ range (k-1), ((A.filter (fun x => b x = i)).card.choose 2) := by
  classical
  let x (p : ℤ×ℤ) (i : ℕ) := p.1 + (i:ℤ)*p.2
  have point {p : ℤ×ℤ} (hp : p∈frames k A) {i : ℕ} (hi : i<k) : x p i∈A :=
    ((mem_frames hk).1 hp).2 (mem_framePts hi p)
  have gap {p : ℤ×ℤ} (hp : p∈frames k A) (i : ℕ) : x p i < x p (i+1) := by
    have hd := ((mem_frames hk).1 hp).1
    dsimp [x]
    linarith
  have get (p : ℤ×ℤ) (hp : p∈frames k A) :
      ∃ i < k-1, b (x p i)=i ∧ b (x p (i+1))=i := by
    apply block_crossing (fun i => b (x p i))
    · exact hb _ (point hp (by omega))
    · intro i hi
      exact hmono (point hp (by omega)) (point hp (by omega)) (gap hp i).le
  let idx (p : ℤ×ℤ) := if h : p∈frames k A then (get p h).choose else 0
  have hs (p : ℤ×ℤ) (hp : p∈frames k A) :
      idx p < k-1 ∧ b (x p (idx p)) = idx p ∧ b (x p (idx p+1)) = idx p := by
    simpa only [idx, dif_pos hp] using (get p hp).choose_spec
  let loc (p : ℤ×ℤ) := (x p (idx p), x p (idx p+1))
  let S (i : ℕ) := A.filter (fun x => b x=i)
  let pairs (i : ℕ) := ((S i) ×ˢ (S i)).filter (fun v => v.1 < v.2)
  have hc : (frames k A).card ≤ ((range (k-1)).biUnion pairs).card := by
    apply card_le_card_of_injOn loc
    · intro p hp
      obtain ⟨hi, h1, h2⟩ := hs p hp
      exact mem_biUnion.mpr ⟨idx p, mem_range.mpr hi, mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨point hp (by omega),h1⟩, mem_filter.mpr ⟨point hp (by omega),h2⟩⟩,
        gap hp _⟩⟩
    · intro p hp q hq he
      have h0 : x p (idx p)=x q (idx q) := congrArg Prod.fst he
      have h1 : x p (idx p+1)=x q (idx q+1) := congrArg Prod.snd he
      have hi : idx p=idx q := ((hs p hp).2.1).symm.trans ((congrArg b h0).trans (hs q hq).2.1)
      rw [hi] at h0 h1
      dsimp [x] at h0 h1
      have hd : p.2=q.2 := by linarith only [h0,h1]
      rw [hd] at h0
      exact Prod.ext (by linarith only [h0]) hd
  refine hc.trans (Finset.card_biUnion_le.trans_eq ?_)
  apply sum_congr rfl
  intro i _
  exact Finset.card_product_filter_lt

private theorem twice_choose_two (v : ℕ) : 2*v.choose 2 = v*(v-1) := by
  simpa [Nat.descFactorial_succ, Nat.factorial_succ, Nat.mul_comm] using
    (Nat.descFactorial_eq_factorial_mul_choose v 2).symm

theorem all_length_frames_pred (k : ℕ) (A : Finset ℤ) (hk : 2≤k) :
    2*(k-1)*(frames k A).card ≤ A.card*(A.card-1) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [frames]
  let n := A.card
  let d := k-1
  let q := (n-1)/d+1
  have hn : 0<n := Finset.card_pos.mpr hA
  have hd : 0<d := by dsimp [d]; omega
  have hq : 0<q := Nat.succ_pos _
  have hdiv := Nat.div_add_mod (n-1) d
  have hrem := Nat.mod_lt (n-1) hd
  have hnd : n ≤ d*q := by dsimp [q]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hdn : d*(q-1) ≤ n-1 := by change d*((n-1)/d) ≤ n-1; omega
  let rank (t : ℤ) : ℕ := if ht : t∈A then ((A.orderIsoOfFin rfl).symm ⟨t,ht⟩).val else 0
  have hrank (x : ℤ) (hx : x∈A) : rank x<n := by simp only [rank, dif_pos hx]; exact Fin.isLt _
  have hmono : StrictMonoOn rank (A : Set ℤ) := by
    intro x hx y hy hxy
    change x ∈ A at hx
    change y ∈ A at hy
    simp only [rank,dif_pos hx,dif_pos hy]
    exact (A.orderIsoOfFin rfl).symm.strictMono (show (⟨x,hx⟩ : A) < ⟨y,hy⟩ from hxy)
  let b (x : ℤ) := rank x / q
  have hb (x : ℤ) (hx : x∈A) : b x<d := (Nat.div_lt_iff_lt_mul hq).mpr ((hrank x hx).trans_le hnd)
  let S (j : ℕ) := A.filter (fun x => b x=j)
  have width (j : ℕ) : (S j).card ≤ q := by
    calc
      _ ≤ (range q).card := by
        apply card_le_card_of_injOn (fun x => rank x % q)
        · exact fun x _ => mem_range.mpr (Nat.mod_lt _ hq)
        · intro x hx y hy he
          change rank x % q = rank y % q at he
          obtain ⟨hxA,hxj⟩ := mem_filter.mp hx
          obtain ⟨hyA,hyj⟩ := mem_filter.mp hy
          exact hmono.injOn hxA hyA (by
            calc
              rank x = q*b x + rank x%q := (Nat.div_add_mod _ q).symm
              _ = q*b y + rank y%q := by rw [hxj.trans hyj.symm, he]
              _ = rank y := Nat.div_add_mod _ q)
      _ = _ := card_range _
  have hs : A.card = ∑ j ∈ range d, (S j).card :=
    card_eq_sum_card_fiberwise (fun x hx => mem_range.mpr (hb x hx))
  have H := frames_by_blocks k A hk b hb (fun x hx y hy hxy => Nat.div_le_div_right (hmono.monotoneOn hx hy hxy))
  have hsum : 2*(frames k A).card ≤ n*(q-1) := by
    calc
      _ ≤ 2*∑ j ∈ range d, (S j).card.choose 2 := Nat.mul_le_mul_left 2 H
      _ = ∑ j ∈ range d, (S j).card*((S j).card-1) := by simp_rw [mul_sum,twice_choose_two]
      _ ≤ ∑ j ∈ range d, (S j).card*(q-1) := by
        apply sum_le_sum
        intro j _
        exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (width j) 1)
      _ = n*(q-1) := by rw [←sum_mul, ←hs]
  calc
    _ = d*(2*(frames k A).card) := by dsimp [d]; ring
    _ ≤ d*(n*(q-1)) := Nat.mul_le_mul_left _ hsum
    _ = n*(d*(q-1)) := by ring
    _ ≤ n*(n-1) := Nat.mul_le_mul_left n hdn

theorem all_length_frames (k : ℕ) (A : Finset ℤ) (hk : 2≤k) :
    2*(k-1)*(frames k A).card ≤ A.card^2 := by
  rw [pow_two]
  exact (all_length_frames_pred k A hk).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

end Sparse142

namespace Sparse142

/-- For each length, weighted progression counts inherit the balanced-block bound. -/
theorem weighted_all_length_frames (k : ℕ) (A : Finset ℤ) (hk : 2 ≤ k) (w : ℤ → ℕ) :
    2*(k-1)*(∑ p ∈ frames k A, frameMin k w p) ≤ A.card*(∑ a ∈ A, w a) :=
  weighted_frames_of_card hk A w (fun L _ => all_length_frames k L hk)

end Sparse142

namespace Sparse142
open Finset

/-- Progression-specific finite extraction, with a factor tending to 1/4
as the length tends to infinity. -/
theorem weighted_progressions {k n : ℕ} (hk : 2 ≤ k) (A : Finset ℤ) (hA : A.card=n)
    (T : Finset ℕ) (hT : T⊆range n)
    (hf : ¬ HasAP k ((fun j : ℕ => (j:ℤ)) '' (T:Set ℕ))) (w : ℤ→ℕ) :
    ∃ B⊆A, ¬HasAP k (B:Set ℤ) ∧
      (8*(k-1)^2-1)*T.card*(∑a∈A,w a) ≤ 32*(k-1)^2*n*(∑b∈B,w b) := by
  obtain ⟨B,hB,hfree,he⟩ := energy_support hk A T hT hf w
  refine ⟨B,hB,hfree,?_⟩
  by_cases hz : n=0
  · have hT' : T=∅ := by simpa [hz] using hT
    simp [hT']
  have hcount := weighted_all_length_frames k A hk w
  rw [hA] at hcount
  let d := k-1
  let W := ∑a∈A,w a
  let M := ∑a∈B,w a
  let E := ∑s∈frames k A,frameMin k w s
  change 4*n*d*T.card*W ≤ d*(4*n)^2*M+T.card*E at he
  change 2*d*E ≤ n*W at hcount
  change (8*d^2-1)*T.card*W ≤ 32*d^2*n*M
  have hd : 0 < d := by dsimp [d]; omega
  have hcoeff : 8*d^2-1+1=8*d^2 := Nat.sub_add_cancel (Nat.succ_le_of_lt (show 0 < 8*d^2 by positivity))
  apply (mul_le_mul_iff_right₀ (Nat.pos_of_ne_zero hz)).mp
  have h₁ := Nat.mul_le_mul_left (2*d) he
  have h₂ := Nat.mul_le_mul_left T.card hcount
  have h₃ := congrArg (fun v : ℕ => n*v*T.card*W) hcoeff
  change n*(8*d^2-1+1)*T.card*W=n*(8*d^2)*T.card*W at h₃
  nlinarith only [h₁,h₂,h₃]

theorem weighted_progressions_real {k n : ℕ} (hk : 2 ≤ k) (A : Finset ℤ) (hA : A.card=n)
    (T : Finset ℕ) (hT : T⊆range n)
    (hf : ¬ HasAP k ((fun j : ℕ => (j:ℤ)) '' (T:Set ℕ)))
    (w : ℤ→ℝ) (hw : ∀a∈A,0≤w a) :
    ∃ B⊆A, ¬HasAP k (B:Set ℤ) ∧
      (((8*(k-1)^2-1)*T.card : ℕ):ℝ)*(∑a∈A,w a) ≤
        ((32*(k-1)^2*n : ℕ):ℝ)*(∑b∈B,w b) :=
  real_of_nat_weights A (fun u => weighted_progressions hk A hA T hT hf u) w hw

/-- The comparison specializes to 31/128 at k=3 and 71/288 at k=4. -/
theorem uniform_KSS_by_length (k n : ℕ) (hk : 2 ≤ k) :
    (8*(k-1)^2-1)*Erdos142.r k n ≤ 32*(k-1)^2*G k n := by
  obtain ⟨A,hA,ha⟩ := G_attained k n
  obtain ⟨T,hT,hfree,ht⟩ := official_extremizer hk n
  obtain ⟨B,hB,hf,hw⟩ := weighted_progressions hk A hA T hT hfree (fun _ => 1)
  by_cases hn : n=0
  · have ht' : T=∅ := by simpa [hn] using hT
    simp [←ht,ht']
  have hc := (card_le_alpha hB hf).trans_eq ha
  simp only [sum_const,smul_eq_mul,mul_one,hA,ht] at hw
  apply le_trans _ (Nat.mul_le_mul_left (32*(k-1)^2) hc)
  apply (mul_le_mul_iff_right₀ (Nat.pos_of_ne_zero hn)).mp
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hw

end Sparse142
