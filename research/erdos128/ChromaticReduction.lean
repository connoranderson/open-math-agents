import OMAReductions.R_Erdos128_erdos_128_R3

/-!
# Transferring the three-colorable case of Erdős 128 to the higher-chromatic case

Starting from a hypothetical three-colorable R3 counterexample, take a balanced
blowup and attach the Grötzsch graph with a leaf at its apex. Each of its four
color classes sees a separate part of a large independent set in the blowup.
The attachment preserves triangle-freeness and a perfect matching. The blowup
amplifies the strict expansion margin linearly and the induced-edge gap
quadratically, so both survive the twelve added vertices.

The rounding proof uses the argument of @iskamag in merged R2 and its
restatement in R3. The robust permutation cover and the parent reduction are
imported from R3. The theorem at the end uses the statement of Erdős 128
through its type alone.
-/

namespace Erdos128Chromatic
open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R3

/-- Quantitative form of the rounding argument from @iskamag's R2, reproduced in R3.
The minimum on an exact half of an even-order blowup retains the full quadratic
scale of the base minimum. -/
theorem round_blowup {V : Type} [Fintype V] (G : SimpleGraph V) (m : ℕ) (hm : 1 ≤ m)
    (U₀ : Finset (V × Fin (2*m))) (hU₀_card : #U₀ = m * Fintype.card V) :
    ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧
      (2*m)^2 * (G.induce S).edgeSet.ncard ≤
        ((G.comap Prod.fst).induce (↑U₀ : Set (V × Fin (2*m)))).edgeSet.ncard := by
  classical
  let n := Fintype.card V
  let H : SimpleGraph (V × Fin (2*m)) := G.comap Prod.fst
  let a₀ : V → ℕ := fun v => #(Finset.univ.filter (fun i : Fin (2 * m) => (v, i) ∈ U₀))
  have ha₀_le : ∀ v, a₀ v ≤ 2 * m := fun v =>
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have ha₀_sum : ∑ v : V, a₀ v = m * n := by
    rw [← hU₀_card]
    have hbij : #U₀ = ∑ v : V, #(Finset.univ.filter (fun i : Fin (2 * m) => (v, i) ∈ U₀)) := by
      have := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := U₀) (t := (Finset.univ : Finset V))
        (fun _ _ => Finset.mem_univ _)
      rw [this]
      apply Finset.sum_congr rfl; intro v _
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hp' := Finset.mem_filter.mp hp; simpa [← hp'.2] using hp'.1⟩
      · intro p1 hp1 p2 hp2 heq
        exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq
      · intro i hi
        exact ⟨(v, i), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩, rfl⟩
    exact hbij.symm
  have hQ₀_eq : 2 * (H.induce (U₀ : Set (V × Fin (2 * m)))).edgeSet.ncard =
      ∑ u : V, ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0 := by
    rw [two_mul_induce_edgeSet_ncard]
    have h1 : ∀ u : V, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀),
        #(U₀.filter (H.Adj (u, i))) = ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0 := by
      intro u
      have hdeg : ∀ i : Fin (2 * m), #(U₀.filter (H.Adj (u, i))) =
          ∑ v : V, if G.Adj u v then a₀ v else 0 := by
        intro i
        have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
          (s := U₀.filter (H.Adj (u, i))) (t := (Finset.univ : Finset V)) (fun _ _ => Finset.mem_univ _)
        rw [hfib]
        apply Finset.sum_congr rfl; intro v _
        by_cases huv : G.Adj u v
        · rw [if_pos huv]
          refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp
            have hp' := Finset.mem_filter.mp hp
            have hp1 := (Finset.mem_filter.mp hp'.1).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← hp'.2] using hp1⟩
          · intro p1 hp1 p2 hp2 heq
            exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq
          · intro j hj
            exact ⟨(v, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, huv⟩, rfl⟩, rfl⟩
        · rw [if_neg huv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp heq
          have hadj : G.Adj u p.1 := (Finset.mem_filter.mp hp).2
          rw [heq] at hadj; exact huv hadj
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀), #(U₀.filter (H.Adj (u, i)))
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀), ∑ v : V, if G.Adj u v then a₀ v else 0 :=
            Finset.sum_congr rfl (fun i _ => hdeg i)
        _ = a₀ u * ∑ v : V, if G.Adj u v then a₀ v else 0 := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    have hfibU : ∑ p ∈ U₀, #(U₀.filter (H.Adj p)) =
        ∑ u : V, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀), #(U₀.filter (H.Adj (u, i))) := by
      have hpart := Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (s := U₀) (t := (Finset.univ : Finset V))
        (fun _ _ => Finset.mem_univ _) (fun p => #(U₀.filter (H.Adj p)))
      rw [← hpart]
      apply Finset.sum_congr rfl; intro u _
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← hp'.2] using hp'.1⟩
      · intro p1 hp1 p2 hp2 heq
        exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq
      · intro i hi
        exact ⟨(u, i), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩, rfl⟩
      · intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        cases p with | mk v j => dsimp at hp'; subst hp'; rfl
    rw [hfibU]
    exact Finset.sum_congr rfl (fun u _ => h1 u)
  let valid : Finset (V → Fin (2 * m + 1)) :=
    Finset.univ.filter (fun f => ∑ v : V, (f v).val = m * n)
  let f₀ : V → Fin (2 * m + 1) := fun v => ⟨a₀ v, Nat.lt_succ_of_le (ha₀_le v)⟩
  have hf₀_mem : f₀ ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀_sum⟩
  let Q : (V → Fin (2 * m + 1)) → ℕ :=
    fun f => ∑ x : V, ∑ y : V, if G.Adj x y then (f x).val * (f y).val else 0
  let frac : (V → Fin (2 * m + 1)) → ℕ :=
    fun f => #(Finset.univ.filter (fun v : V => 0 < (f v).val ∧ (f v).val < 2 * m))
  let score : (V → Fin (2 * m + 1)) → ℕ := fun f => (n + 1) * Q f + frac f
  obtain ⟨f, hf_mem, hf_min⟩ := Finset.exists_min_image valid score ⟨f₀, hf₀_mem⟩
  have hf_sum : ∑ v : V, (f v).val = m * n := (Finset.mem_filter.mp hf_mem).2
  have hQf_le : Q f ≤ Q f₀ := by
    have hsc := hf_min f₀ hf₀_mem
    dsimp only [score] at hsc
    have hfrac_le : frac f₀ ≤ n := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [n])
    have h1 : (n + 1) * Q f ≤ (n + 1) * Q f₀ + n := by omega
    by_contra hgt
    have : Q f₀ + 1 ≤ Q f := by omega
    have : (n + 1) * (Q f₀ + 1) ≤ (n + 1) * Q f := Nat.mul_le_mul_left (n + 1) this
    have : (n + 1) * (Q f₀ + 1) = (n + 1) * Q f₀ + n + 1 := by ring
    omega
  have hfrac_le1 : frac f ≤ 1 := by
    by_contra hgt
    dsimp only [frac] at hgt
    obtain ⟨u0, hu0, w0, hw0, hne0⟩ := Finset.one_lt_card.mp (by omega : 1 < #(Finset.univ.filter (fun v : V => 0 < (f v).val ∧ (f v).val < 2 * m)))
    have hu0' := (Finset.mem_filter.mp hu0).2
    have hw0' := (Finset.mem_filter.mp hw0).2
    have hpair : ∃ u w : V, u ≠ w ∧ 0 < (f u).val ∧ (f u).val < 2 * m ∧ 0 < (f w).val ∧ (f w).val < 2 * m ∧
        (∑ x : V, if G.Adj u x then (f x).val else 0) ≤ ∑ x : V, if G.Adj w x then (f x).val else 0 := by
      by_cases hle_s : (∑ x : V, if G.Adj u0 x then (f x).val else 0) ≤ ∑ x : V, if G.Adj w0 x then (f x).val else 0
      · exact ⟨u0, w0, hne0, hu0'.1, hu0'.2, hw0'.1, hw0'.2, hle_s⟩
      · exact ⟨w0, u0, hne0.symm, hw0'.1, hw0'.2, hu0'.1, hu0'.2, by omega⟩
    obtain ⟨u, w, huw, hu_lo, hu_hi, hw_lo, hw_hi, hs_le⟩ := hpair
    set δ := min (2 * m - (f u).val) (f w).val
    have hδ_pos : 1 ≤ δ := by omega
    have hδ_u : (f u).val + δ ≤ 2 * m := by omega
    have hδ_w : δ ≤ (f w).val := Nat.min_le_right _ _
    let g : V → Fin (2 * m + 1) := fun x =>
      if x = u then ⟨(f u).val + δ, by omega⟩
      else if x = w then ⟨(f w).val - δ, by omega⟩
      else f x
    have hg_val : ∀ x : V, (g x).val = if x = u then (f u).val + δ else if x = w then (f w).val - δ else (f x).val := by
      intro x; by_cases hxu : x = u
      · subst hxu; simp [g]
      · by_cases hxw : x = w
        · subst hxw; simp [g, hxu]
        · simp [g, hxu, hxw]
    have hg_mem : g ∈ valid := by
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
      have hsum_g : ∑ x : V, (g x).val = ∑ x : V, (f x).val := by
        have hsub : ∀ x : V, (g x).val + (if x = w then δ else 0) = (f x).val + (if x = u then δ else 0) := by
          intro x; rw [hg_val]
          by_cases hxu : x = u
          · subst hxu; simp [huw]
          · by_cases hxw : x = w
            · subst hxw; simp [hxu]; omega
            · simp [hxu, hxw]
        have h1 := Finset.sum_congr rfl (fun x (_ : x ∈ (Finset.univ : Finset V)) => hsub x)
        simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
        omega
      omega
    have hQg_le : Q g ≤ Q f := by
      have hsh := shift_quad_le G (fun x => (f x).val) huw hδ_w hs_le
      have hEq : Q g = ∑ x : V, ∑ y : V, if G.Adj x y then
          (if x = u then (f u).val + δ else if x = w then (f w).val - δ else (f x).val) *
          (if y = u then (f u).val + δ else if y = w then (f w).val - δ else (f y).val) else 0 := by
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        rw [hg_val x, hg_val y]
      rw [hEq]; exact hsh
    have hfrac_lt : frac g < frac f := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        rw [hg_val] at hx'
        apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
        by_cases hxu : x = u
        · subst hxu; exact ⟨hu_lo, hu_hi⟩
        · by_cases hxw : x = w
          · subst hxw; exact ⟨hw_lo, hw_hi⟩
          · simp [hxu, hxw] at hx'; exact hx'
      · intro heq
        by_cases hhit : (f u).val + δ = 2 * m
        · have hu_in : u ∈ Finset.univ.filter (fun v : V => 0 < (f v).val ∧ (f v).val < 2 * m) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_lo, hu_hi⟩
          rw [← heq] at hu_in
          have := (Finset.mem_filter.mp hu_in).2
          rw [hg_val] at this; simp [hhit] at this
        · have hw_zero : (f w).val - δ = 0 := by omega
          have hw_in : w ∈ Finset.univ.filter (fun v : V => 0 < (f v).val ∧ (f v).val < 2 * m) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_lo, hw_hi⟩
          rw [← heq] at hw_in
          have := (Finset.mem_filter.mp hw_in).2
          rw [hg_val] at this; simp [huw.symm, hw_zero] at this
    have hsc_lt : score g < score f := by
      dsimp only [score]
      have : (n + 1) * Q g ≤ (n + 1) * Q f := Nat.mul_le_mul_left (n + 1) hQg_le
      omega
    have := hf_min g hg_mem
    omega
  let S : Finset V := Finset.univ.filter (fun v => (f v).val = 2 * m)
  have hS_card : 2 * #S + 1 ≥ n := by
    let F : Finset V := Finset.univ.filter (fun v => 0 < (f v).val ∧ (f v).val < 2 * m)
    have hsum_le : ∑ v : V, (f v).val ≤ 2 * m * #S + (2 * m - 1) * #F := by
      have hsplit : ∀ v : V, (f v).val ≤ (if v ∈ S then 2 * m else 0) + (if v ∈ F then 2 * m - 1 else 0) := by
        intro v
        by_cases hvS : (f v).val = 2 * m
        · have : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩
          simp [this, hvS]
        · by_cases hv0 : (f v).val = 0
          · omega
          · have hvF : v ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by have := (f v).isLt; omega⟩
            simp [hvF]; have := (f v).isLt; omega
      calc ∑ v : V, (f v).val
          ≤ ∑ v : V, ((if v ∈ S then 2 * m else 0) + (if v ∈ F then 2 * m - 1 else 0)) :=
            Finset.sum_le_sum (fun v _ => hsplit v)
        _ = (∑ v : V, if v ∈ S then 2 * m else 0) + (∑ v : V, if v ∈ F then 2 * m - 1 else 0) :=
            Finset.sum_add_distrib
        _ = 2 * m * #S + (2 * m - 1) * #F := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
              ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
            ring
    have hF1 : #F ≤ 1 := hfrac_le1
    have hbound_n : m * n ≤ 2 * m * #S + (2 * m - 1) := by
      have : (2 * m - 1) * #F ≤ 2 * m - 1 := by
        calc (2 * m - 1) * #F ≤ (2 * m - 1) * 1 := Nat.mul_le_mul_left _ hF1
          _ = 2 * m - 1 := mul_one _
      omega
    have : m * n < m * (2 * #S + 2) := by
      have : m * (2 * #S + 2) = 2 * m * #S + 2 * m := by ring
      omega
    have : n < 2 * #S + 2 := Nat.lt_of_mul_lt_mul_left this
    omega
  have hQS : (2 * m) ^ 2 * (2 * (G.induce (S : Set V)).edgeSet.ncard) ≤ Q f := by
    rw [two_mul_induce_edgeSet_ncard]
    have h1 : (2 * m) ^ 2 * ∑ u ∈ S, #(S.filter (G.Adj u)) =
        ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (2 * m) * (2 * m) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.card_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      split_ifs <;> ring
    rw [h1]
    calc (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (2 * m) * (2 * m) else 0)
        = (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (f u).val * (f v).val else 0) := by
          apply Finset.sum_congr rfl; intro u hu
          apply Finset.sum_congr rfl; intro v hv
          rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
      _ ≤ (∑ u ∈ S, ∑ v : V, if G.Adj u v then (f u).val * (f v).val else 0) :=
          Finset.sum_le_sum (fun u _ => Finset.sum_le_sum_of_subset (Finset.subset_univ S))
      _ ≤ Q f := Finset.sum_le_sum_of_subset (Finset.subset_univ S)

  refine ⟨S,by simpa only [Set.ncard_coe_finset] using hS_card,?_⟩
  have he : Q f₀ = 2 * (H.induce (↑U₀ : Set (V × Fin (2*m)))).edgeSet.ncard := hQ₀_eq.symm
  have hh := hQS.trans (hQf_le.trans_eq he)
  change (2*m)^2 * (G.induce (↑S : Set V)).edgeSet.ncard ≤ _
  rw [show (2*m)^2 * (2*(G.induce (↑S : Set V)).edgeSet.ncard) =
    2*((2*m)^2*(G.induce (↑S : Set V)).edgeSet.ncard) by ring] at hh
  exact Nat.le_of_mul_le_mul_left hh (by decide)


-- Grötzsch's graph (the Mycielskian of a pentagon) with a leaf at its apex.
-- The leaf makes the order divisible by four and completes the displayed perfect matching.
private def linked (i j : Fin 12) : Bool := (#[594, 165, 330, 660, 297, 1042, 1029, 1034, 1044, 1033, 3040, 1024] : Array ℕ)[i.val]!.testBit j.val

def gadget : SimpleGraph (Fin 12) where
  Adj i j := linked i j = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel gadget.Adj := fun i j => inferInstanceAs (Decidable (linked i j = true))

def tag (v : Fin 12) : Fin 4 := (#[0, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 0] : Array (Fin 4))[v.val]!

theorem tag_proper : ∀ u v, gadget.Adj u v → tag u ≠ tag v := by decide +kernel

theorem gadget_no_triangle : ∀ u v w, gadget.Adj u v → gadget.Adj v w →
    gadget.Adj u w → False := by decide +kernel

def mate (v : Fin 12) : Fin 12 := (#[6, 7, 8, 9, 5, 4, 0, 1, 2, 3, 11, 10] : Array (Fin 12))[v.val]!

theorem mate_involutive : Function.Involutive mate := by change ∀ i, mate (mate i) = i; decide +kernel

theorem mate_adjacent : ∀ i, gadget.Adj i (mate i) := by decide +kernel

/-- The five cycle vertices and the five shadows cannot share three colors with the apex.
Check a partial coloring only while its already-colored endpoints are compatible. -/
theorem gadget_not_three : ¬gadget.Colorable 3 := by
  rintro ⟨c⟩
  have impossible :
      ∀ p0 : Fin 3, ∀ p1 : Fin 3, p0 ≠ p1 → ∀ p2 : Fin 3,
      p1 ≠ p2 → ∀ p3 : Fin 3, p2 ≠ p3 → ∀ p4 : Fin 3,
      p0 ≠ p4 → p3 ≠ p4 → ∀ p10 : Fin 3, ∀ p5 : Fin 3,
      p1 ≠ p5 → p4 ≠ p5 → p10 ≠ p5 → ∀ p6 : Fin 3,
      p0 ≠ p6 → p2 ≠ p6 → p10 ≠ p6 → ∀ p7 : Fin 3,
      p1 ≠ p7 → p3 ≠ p7 → p10 ≠ p7 → ∀ p8 : Fin 3,
      p2 ≠ p8 → p4 ≠ p8 → p10 ≠ p8 → ∀ p9 : Fin 3,
      p0 ≠ p9 → p3 ≠ p9 → p10 ≠ p9 → False := by decide +kernel
  exact impossible
    (c 0) (c 1)
    (c.valid (show gadget.Adj 0 1 by decide)) (c 2)
    (c.valid (show gadget.Adj 1 2 by decide)) (c 3)
    (c.valid (show gadget.Adj 2 3 by decide)) (c 4)
    (c.valid (show gadget.Adj 0 4 by decide)) (c.valid (show gadget.Adj 3 4 by decide))
    (c 10) (c 5)
    (c.valid (show gadget.Adj 1 5 by decide)) (c.valid (show gadget.Adj 4 5 by decide))
    (c.valid (show gadget.Adj 10 5 by decide)) (c 6)
    (c.valid (show gadget.Adj 0 6 by decide)) (c.valid (show gadget.Adj 2 6 by decide))
    (c.valid (show gadget.Adj 10 6 by decide)) (c 7)
    (c.valid (show gadget.Adj 1 7 by decide)) (c.valid (show gadget.Adj 3 7 by decide))
    (c.valid (show gadget.Adj 10 7 by decide)) (c 8)
    (c.valid (show gadget.Adj 2 8 by decide)) (c.valid (show gadget.Adj 4 8 by decide))
    (c.valid (show gadget.Adj 10 8 by decide)) (c 9)
    (c.valid (show gadget.Adj 0 9 by decide)) (c.valid (show gadget.Adj 3 9 by decide))
    (c.valid (show gadget.Adj 10 9 by decide))


private def attachmentRel {W : Type} (B : SimpleGraph W) (L : Fin 4 → Finset W) :
    W ⊕ Fin 12 → W ⊕ Fin 12 → Prop
  | .inl u, .inl v => B.Adj u v
  | .inr i, .inr j => gadget.Adj i j
  | .inl u, .inr j => u ∈ L (tag j)
  | .inr j, .inl u => u ∈ L (tag j)

def attachment {W : Type} (B : SimpleGraph W) (L : Fin 4 → Finset W) :
    SimpleGraph (W ⊕ Fin 12) where
  Adj := attachmentRel B L
  symm := ⟨by
    rintro (u|i) (v|j) h
    · exact (show B.Adj u v from h).symm
    · exact h
    · exact h
    · exact (show gadget.Adj i j from h).symm⟩
  loopless := ⟨by rintro (u|i); exact B.irrefl; exact gadget.irrefl⟩

theorem attachment_not_three {W : Type} (B : SimpleGraph W) (L : Fin 4 → Finset W) :
    ¬ (attachment B L).Colorable 3 := by
  rintro ⟨c⟩
  exact gadget_not_three ⟨SimpleGraph.Coloring.mk (fun i => c (.inr i))
    (fun {i j} h => c.valid (show (attachment B L).Adj (.inr i) (.inr j) from h))⟩

theorem attachment_triangle_free {W : Type} (B : SimpleGraph W) (L : Fin 4 → Finset W)
    (hb : B.CliqueFree 3) (hi : ∀ i, B.IsIndepSet (L i : Set W))
    (hd : ∀ {i j w}, w ∈ L i → w ∈ L j → i = j) : (attachment B L).CliqueFree 3 := by
  classical
  have hind {i : Fin 4} {u v : W} (hu : u ∈ L i) (hv : v ∈ L i) (ha : B.Adj u v) :
      False := hi i hu hv ha.ne ha
  have htag {i j : Fin 12} {w : W} (hu : w ∈ L (tag i)) (hv : w ∈ L (tag j))
      (ha : gadget.Adj i j) : False := tag_proper i j ha (hd hu hv)
  have ht (p q r : W ⊕ Fin 12) : (attachment B L).Adj p q →
      (attachment B L).Adj q r → (attachment B L).Adj p r → False := by
    cases p <;> cases q <;> cases r <;> intro h₁ h₂ h₃
    · exact not_adj_of_cliqueFree_three hb h₁ h₂ h₃
    · exact hind h₃ h₂ h₁
    · exact hind h₁ h₂ h₃
    · exact htag h₁ h₃ h₂
    · exact hind h₁ h₃ h₂
    · exact htag h₁ h₂ h₃
    · exact htag h₃ h₂ h₁
    · exact gadget_no_triangle _ _ _ h₁ h₂ h₃
  intro s hs
  obtain ⟨p,q,r,hpq,hpr,hqr,rfl⟩ := Finset.card_eq_three.mp hs.2
  exact ht p q r (hs.1 (by simp) (by simp) hpq) (hs.1 (by simp) (by simp) hqr)
    (hs.1 (by simp) (by simp) hpr)

theorem attachment_matching {W : Type} (B : SimpleGraph W) (L : Fin 4 → Finset W)
    (τ : Equiv.Perm W) (ht : ∀ v, τ (τ v) = v) (ha : ∀ v, B.Adj v (τ v)) :
    ∃ σ : Equiv.Perm (W ⊕ Fin 12), (∀ v, σ (σ v) = v) ∧
      ∀ v, (attachment B L).Adj v (σ v) := by
  let σ := τ.sumCongr (mate_involutive.toPerm mate)
  refine ⟨σ,?_,?_⟩
  · rintro (v|i)
    · exact congrArg Sum.inl (ht v)
    · exact congrArg Sum.inr (mate_involutive i)
  · rintro (v|i)
    · exact ha v
    · exact mate_adjacent i

def neighborhood {V : Type} (G : SimpleGraph V) (I : Finset V) : Set V :=
  {x | ∃ y ∈ I, G.Adj y x}

/-- A fixed twelve-vertex attachment costs at most 300 units in the R3
expansion inequality. An independent set confined to the attachment reaches
a full attachment class in the core. -/
theorem attachment_expansion {W : Type} [Fintype W] (B : SimpleGraph W)
    (L : Fin 4 → Finset W)
    (hb : ∀ I : Finset W, I.Nonempty → B.IsIndepSet (I : Set W) →
      23*#I + 2*Fintype.card W + 301 ≤ 25*(neighborhood B I).ncard)
    (hl : ∀ i, 2*Fintype.card W + 301 ≤ 25*#(L i))
    (I : Finset (W ⊕ Fin 12)) (hne : I.Nonempty) (hi : (attachment B L).IsIndepSet (I : Set _)) :
    23*#I + 2*Fintype.card (W ⊕ Fin 12) < 25*(neighborhood (attachment B L) I).ncard := by
  classical
  let N := (neighborhood (attachment B L) I).toFinset
  have htotal := Finset.card_toLeft_add_card_toRight (u := I)
  have hsmall : #I.toRight ≤ 12 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [Fintype.card_sum,Fintype.card_fin,Set.ncard_eq_toFinset_card']
  change 23*#I+2*(Fintype.card W+12) < 25*#N
  by_cases hleft : I.toLeft.Nonempty
  · have hind : B.IsIndepSet (I.toLeft : Set W) := by
      intro x hx y hy hxy ha
      exact hi (Finset.mem_toLeft.mp hx) (Finset.mem_toLeft.mp hy)
        (fun h => hxy (Sum.inl.inj h)) (show (attachment B L).Adj (.inl x) (.inl y) from ha)
    have he := hb _ hleft hind
    have hsub : (neighborhood B I.toLeft).toFinset.map
        (Function.Embedding.inl : W ↪ W ⊕ Fin 12) ⊆ N := by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨u,hu,ha⟩ := Set.mem_toFinset.mp hw
      exact Set.mem_toFinset.mpr ⟨.inl u,Finset.mem_toLeft.mp hu,ha⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_map,← Set.ncard_eq_toFinset_card'] at hc
    omega
  · have hz : #I.toLeft = 0 := by simp [Finset.not_nonempty_iff_eq_empty.mp hleft]
    obtain ⟨z,hzI⟩ := hne
    cases z with
    | inl w => exact (hleft ⟨w,Finset.mem_toLeft.mpr hzI⟩).elim
    | inr j =>
      have hsub : (L (tag j)).map (Function.Embedding.inl : W ↪ W ⊕ Fin 12) ⊆ N := by
        intro z hz
        obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
        exact Set.mem_toFinset.mpr ⟨.inr j,hzI,hw⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_map] at hc
      have hh := hl (tag j)
      omega


/-- Embedding the selected vertices and keeping their edges can only increase the induced count. -/
theorem edges_le_of_map {W X : Type} (B : SimpleGraph W) (H : SimpleGraph X) (f : W ↪ X)
    (hmap : ∀ u v, B.Adj u v → H.Adj (f u) (f v)) (S : Finset W) (T : Finset X)
    (hST : ∀ w ∈ S, f w ∈ T) :
    (B.induce (↑S : Set W)).edgeSet.ncard ≤ (H.induce (↑T : Set X)).edgeSet.ncard := by
  classical
  have hdeg (w : W) : #(S.filter (B.Adj w)) ≤ #(T.filter (H.Adj (f w))) := by
    rw [← Finset.card_map f]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨hs,ha⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hST _ hs,hmap _ _ ha⟩
  have hsub : S.map f ⊆ T := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hx
    exact hST _ hw
  have hsum : ∑ w ∈ S, #(S.filter (B.Adj w)) ≤ ∑ x ∈ T, #(T.filter (H.Adj x)) := calc
    _ ≤ ∑ w ∈ S,#(T.filter (H.Adj (f w))) := Finset.sum_le_sum fun w _ => hdeg w
    _ = ∑ x ∈ S.map f,#(T.filter (H.Adj x)) := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub
  rw [← two_mul_induce_edgeSet_ncard,← two_mul_induce_edgeSet_ncard] at hsum
  omega

theorem edges_enlarge {W : Type} [Fintype W] (B : SimpleGraph W)
    (S T : Finset W) (hst : S ⊆ T) :
    (B.induce (↑T : Set W)).edgeSet.ncard ≤
      (B.induce (↑S : Set W)).edgeSet.ncard + (#T - #S)*Fintype.card W := by
  classical
  let D := T \ S
  have hd : #D = #T - #S := Finset.card_sdiff_of_subset hst
  have hdeg (v : W) : #(T.filter (B.Adj v)) ≤ #(S.filter (B.Adj v)) + #D := by
    have hh : T.filter (B.Adj v) ⊆ S.filter (B.Adj v) ∪ D := by
      intro w hw
      obtain ⟨ht,ha⟩ := Finset.mem_filter.mp hw
      by_cases hs : w ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,ha⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht,hs⟩)
    exact (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
  have hs := Finset.sum_le_sum (s := S) (fun v _ => hdeg v)
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hs
  have hnew : ∑ v ∈ D,#(T.filter (B.Adj v)) ≤ #D*Fintype.card W := by
    simpa using (Finset.sum_le_sum (s := D) (fun v _ => Finset.card_le_univ (T.filter (B.Adj v))))
  have hsplit := Finset.sum_sdiff (f := fun v => #(T.filter (B.Adj v))) hst
  change (∑ v ∈ D,_) + _ = _ at hsplit
  have hcap := Nat.mul_le_mul_right (#D) (Finset.card_le_univ S)
  rw [Nat.mul_comm (Fintype.card W)] at hcap
  have heS := two_mul_induce_edgeSet_ncard B S
  have heT := two_mul_induce_edgeSet_ncard B T
  rw [← hd]
  omega

/-- A set missing at most twelve vertices from the required size can be made
exact, paying at most twelve times the order of the graph in added edges. -/
theorem fill_half {W : Type} [Fintype W] (B : SimpleGraph W) (S : Finset W)
    (q : ℕ) (hq : q ≤ Fintype.card W) (hs : q ≤ #S+12) :
    ∃ T : Finset W, #T=q ∧ (B.induce (↑T : Set W)).edgeSet.ncard ≤
      (B.induce (↑S : Set W)).edgeSet.ncard + 12*Fintype.card W := by
  classical
  by_cases h : q ≤ #S
  · obtain ⟨T,ht,hc⟩ := Finset.exists_subset_card_eq h
    refine ⟨T,hc,?_⟩
    have hh := edges_le_of_map B B (Function.Embedding.refl W) (fun _ _ ha => ha) T S
      (fun _ hw => ht hw)
    omega
  · obtain ⟨T,hst,_,hc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S)
      (by omega : #S ≤ q) (by simpa using hq : q ≤ #(Finset.univ : Finset W))
    refine ⟨T,hc,?_⟩
    have hh := edges_enlarge B S T hst
    exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : #T-#S ≤ 12)) _)

/-- Adding twelve vertices with arbitrary extra edges preserves failure of the half
bound after a sufficiently large balanced blowup. The original strict integer
gap scales quadratically, while padding and the change in order cost only linearly. -/
theorem bad_extension {V : Type} [Fintype V] (G : SimpleGraph V) (m : ℕ) (hm : 1 ≤ m)
    (hscale : 1000*(Fintype.card V+1) ≤ 2*m)
    (bad : ∀ S : Set V, 2*S.ncard+1 ≥ Fintype.card V →
      50*(G.induce S).edgeSet.ncard > (Fintype.card V)^2)
    (H : SimpleGraph ((V × Fin (2*m)) ⊕ Fin 12))
    (hleft : ∀ u v : V × Fin (2*m), G.Adj u.1 v.1 → H.Adj (.inl u) (.inl v))
    (U : Set ((V × Fin (2*m)) ⊕ Fin 12))
    (hu : 2*U.ncard+1 ≥ Fintype.card ((V × Fin (2*m)) ⊕ Fin 12)) :
    50*(H.induce U).edgeSet.ncard > (Fintype.card ((V × Fin (2*m)) ⊕ Fin 12))^2 := by
  classical
  let n := Fintype.card V
  let t := 2*m
  let B : SimpleGraph (V × Fin (2*m)) := G.comap Prod.fst
  let S := U.toFinset.toLeft
  have hN : Fintype.card (V × Fin (2*m)) = t*n := by simp [t,n,Nat.mul_comm]
  have htot : Fintype.card ((V × Fin (2*m)) ⊕ Fin 12) = t*n+12 := by
    rw [Fintype.card_sum,hN,Fintype.card_fin]
  rw [htot] at hu ⊢
  rw [Set.ncard_eq_toFinset_card'] at hu
  have hsplit := Finset.card_toLeft_add_card_toRight (u := U.toFinset)
  have hsmall : #U.toFinset.toRight ≤ 12 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have ht : t*n = 2*(m*n) := by dsimp [t]; ring
  obtain ⟨T,hc,he⟩ := fill_half B S (m*n) (by rw [hN,ht]; omega)
    (by dsimp [S]; omega)
  obtain ⟨P,hp,hround⟩ := round_blowup G m hm T hc
  have hb := bad P hp
  have hgap := Nat.mul_le_mul_left (t^2) (show n^2+1 ≤ 50*(G.induce P).edgeSet.ncard from hb)
  change t^2*(G.induce P).edgeSet.ncard ≤ (B.induce (↑T : Set _)).edgeSet.ncard at hround
  have hsub := edges_le_of_map B H Function.Embedding.inl hleft S U.toFinset
    (fun _ hx => Finset.mem_toLeft.mp hx)
  rw [Set.coe_toFinset] at hsub
  rw [hN] at he
  have hs : 1000*(n+1) ≤ t := hscale
  have htpos : 1 ≤ t := by dsimp [t]; omega
  have hmargin : (t*n+12)^2 + 50*(12*(t*n)) < t^2*(n^2+1) := by
    nlinarith only [Nat.mul_le_mul_right t hs,htpos,hs,Nat.zero_le (t*n)]
  nlinarith only [hmargin,hgap,hround,he,hsub]


theorem large_color_class {V : Type} [Fintype V] (G : SimpleGraph V) (hc : G.Colorable 3) :
    ∃ A : Finset V, G.IsIndepSet (↑A : Set V) ∧ Fintype.card V ≤ 3*#A := by
  classical
  obtain ⟨c⟩ := hc
  let C (i : Fin 3) := Finset.univ.filter (fun v : V => c v = i)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun j => #(C j)) Finset.univ_nonempty
  refine ⟨C i,?_,?_⟩
  · intro u hu v hv _ ha
    exact c.valid ha ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  · have he := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V))
        (t := (Finset.univ : Finset (Fin 3))) (f := fun v => c v) (fun _ _ => Finset.mem_univ _)
    have hsum := Finset.sum_le_sum (fun j hj => hi j hj)
    change (∑ j : Fin 3, #(C j)) ≤ ∑ _j : Fin 3, #(C i) at hsum
    rw [Finset.card_univ] at he
    exact he.le.trans (by simpa [C] using hsum)

def slot (k : ℕ) (i : Fin 4) : Fin k ↪ Fin (2*(2*k)) where
  toFun j := ⟨4*j.val+i.val,by omega⟩
  inj' := by
    intro a b h
    have hh := congrArg Fin.val h
    change 4*a.val+i.val = 4*b.val+i.val at hh
    exact Fin.ext (by omega)

def pieces {V : Type} (A : Finset V) (k : ℕ) (i : Fin 4) : Finset (V × Fin (2*(2*k))) :=
  A ×ˢ (Finset.univ.map (slot k i))

theorem pieces_card {V : Type} (A : Finset V) (k : ℕ) (i : Fin 4) :
    #(pieces A k i) = #A*k := by simp [pieces]

theorem pieces_disjoint {V : Type} (A : Finset V) (k : ℕ) {i j : Fin 4}
    {w : V × Fin (2*(2*k))} (hi : w ∈ pieces A k i) (hj : w ∈ pieces A k j) : i=j := by
  obtain ⟨u,_,hu⟩ := Finset.mem_map.mp (Finset.mem_product.mp hi).2
  obtain ⟨v,_,hv⟩ := Finset.mem_map.mp (Finset.mem_product.mp hj).2
  have hh := congrArg Fin.val (hu.trans hv.symm)
  change 4*u.val+i.val = 4*v.val+j.val at hh
  exact Fin.ext (by omega)

theorem pieces_independent {V : Type} (G : SimpleGraph V) (A : Finset V)
    (hind : G.IsIndepSet (↑A : Set V)) (k : ℕ) (i : Fin 4) :
    (G.comap Prod.fst).IsIndepSet (↑(pieces A k i) : Set (V × Fin (2*(2*k)))) := by
  intro u hu v hv _ ha
  have h : G.Adj u.1 v.1 := ha
  exact hind (Finset.mem_product.mp hu).1 (Finset.mem_product.mp hv).1 h.ne h

theorem core_triangle_free {V : Type} (G : SimpleGraph V) (h : G.CliqueFree 3) (s : ℕ) :
    (G.comap (Prod.fst : V × Fin s → V)).CliqueFree 3 := by
  classical
  intro I hi
  obtain ⟨p,q,r,hpq,hpr,hqr,rfl⟩ := Finset.card_eq_three.mp hi.2
  exact not_adj_of_cliqueFree_three h
    (show G.Adj p.1 q.1 from hi.1 (by simp) (by simp) hpq)
    (show G.Adj q.1 r.1 from hi.1 (by simp) (by simp) hqr)
    (show G.Adj p.1 r.1 from hi.1 (by simp) (by simp) hpr)

/-- Each unit of strict integral expansion in the original graph yields s
units of expansion in its s-fold blowup, even for partially occupied fibers. -/
theorem core_expansion {V : Type} [Fintype V] (G : SimpleGraph V)
    (hexp : ∀ P : Finset V, P.Nonempty → G.IsIndepSet (↑P : Set V) →
      23*#P+2*Fintype.card V < 25*(neighborhood G P).ncard) (s : ℕ)
    (I : Finset (V × Fin s)) (hne : I.Nonempty)
    (hi : (G.comap Prod.fst).IsIndepSet (↑I : Set (V × Fin s))) :
    23*#I+2*Fintype.card (V × Fin s)+s ≤
      25*(neighborhood (G.comap Prod.fst) I).ncard := by
  classical
  let P := I.image Prod.fst
  have hind : G.IsIndepSet (↑P : Set V) := by
    intro u hu v hv huv ha
    obtain ⟨⟨a,i⟩,hai,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨⟨b,j⟩,hbj,rfl⟩ := Finset.mem_image.mp hv
    exact hi hai hbj (fun h => huv (congrArg Prod.fst h)) ha
  have hb := hexp P (hne.image _) hind
  have hI : I ⊆ P ×ˢ (Finset.univ : Finset (Fin s)) :=
    fun x hx => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,Finset.mem_univ _⟩
  have hcount := Finset.card_le_card hI
  simp only [Finset.card_product,Finset.card_univ,Fintype.card_fin] at hcount
  have hsub : (neighborhood G P).toFinset ×ˢ (Finset.univ : Finset (Fin s)) ⊆
      (neighborhood (G.comap Prod.fst) I).toFinset := by
    rintro ⟨v,j⟩ h
    obtain ⟨u,hu,ha⟩ := Set.mem_toFinset.mp (Finset.mem_product.mp h).1
    obtain ⟨x,hx,hxu⟩ := Finset.mem_image.mp hu
    exact Set.mem_toFinset.mpr ⟨x,hx,show G.Adj x.1 v from hxu ▸ ha⟩
  have hn := Finset.card_le_card hsub
  simp only [Finset.card_product,Finset.card_univ,Fintype.card_fin,← Set.ncard_eq_toFinset_card'] at hn
  rw [Fintype.card_prod,Fintype.card_fin]
  have hh := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hb)
  nlinarith only [hh,hcount,hn]


set_option maxRecDepth 4000 in
/-- The higher-chromatic hypothesis of R3 implies its three-colorable hypothesis. -/
theorem three_of_higher : OMA.R_Erdos128_erdos_128_R3.H2 → OMA.R_Erdos128_erdos_128_R3.H1 := by
  classical
  intro higher V _ G htf _ hcol hexp hmatch _
  by_contra! bad
  let n := Fintype.card V
  have hnpos : 0 < n := by
    by_contra! hzero
    have hz : Fintype.card V = 0 := by change n=0; omega
    have h := bad (↑(∅ : Finset V) : Set V) (by rw [hz]; exact Nat.zero_le _)
    have he := two_mul_induce_edgeSet_ncard G (∅ : Finset V)
    rw [Finset.sum_empty] at he
    omega
  obtain ⟨A,hi,hlarge⟩ := large_color_class G hcol
  change n ≤ 3*#A at hlarge
  have hap : 1 ≤ #A := by omega
  let k := 1000*(n+1)
  let t := 2*(2*k)
  let W := V × Fin t
  let B : SimpleGraph W := G.comap Prod.fst
  let L : Fin 4 → Finset W := pieces A k
  let H := attachment B L
  have ht : 301 ≤ t := by dsimp [t,k]; omega
  have hk : 301 ≤ k := by dsimp only [k]; omega
  have hcard : Fintype.card W = n*t := by simp [W,n]
  have hfour : 4 ∣ Fintype.card (W ⊕ Fin 12) := by
    refine ⟨n*k+3,?_⟩
    rw [Fintype.card_sum,Fintype.card_fin,hcard]
    dsimp [t]; ring
  have htriangle : H.CliqueFree 3 := attachment_triangle_free B L (core_triangle_free G htf t)
    (pieces_independent G A hi k) (pieces_disjoint A k)
  have hE (I : Finset (W ⊕ Fin 12)) (hne : I.Nonempty) (hind : H.IsIndepSet (↑I : Set _)) :
      23*#I + 2*Fintype.card (W ⊕ Fin 12) < 25*(neighborhood H I).ncard := by
    apply attachment_expansion B L _ _ I hne hind
    · intro J hJ hj
      have hh := core_expansion G hexp t J hJ hj
      exact (Nat.add_le_add_left ht _).trans hh
    · intro i
      rw [hcard]
      change 2*(n*t)+301 ≤ 25*#(pieces A k i)
      rw [pieces_card]
      have hh := Nat.mul_le_mul_right k hlarge
      have hpos := Nat.mul_le_mul_right k hap
      dsimp only [t]
      nlinarith only [hh,hpos,hk]
  obtain ⟨τ,hτ,ha⟩ := hmatch
  let τ' := τ.prodCongr (Equiv.refl (Fin t))
  have hinv (v : W) : τ' (τ' v) = v := Prod.ext (hτ v.1) rfl
  have hpair (v : W) : B.Adj v (τ' v) := ha v.1
  have hM := attachment_matching B L τ' hinv hpair
  obtain ⟨U,hu,he⟩ := higher _ H htriangle hfour (attachment_not_three B L) hE hM
    (robust_cycle_cover H hE)
  have hscale : 1000*(Fintype.card V+1) ≤ 2*(2*k) := by change k ≤ 2*(2*k); omega
  have hh := bad_extension G (2*k) (by omega) hscale bad H (fun _ _ h => h) U hu
  exact (not_lt_of_ge he) hh

/-- Erdős 128 is equivalent to the single remaining higher-chromatic R3 target. -/
theorem higher_iff_erdos128 :
    OMA.R_Erdos128_erdos_128_R3.H2 ↔ type_of% @Erdos128.erdos_128 := by
  constructor
  · intro h
    exact OMA.R_Erdos128_erdos_128_R3.main (three_of_higher h) h
  · intro h V _ G htf _ _ _ _ _
    by_contra! bad
    exact h V G bad htf

end Erdos128Chromatic
