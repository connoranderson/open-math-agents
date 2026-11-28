import OMAStatements.S_mo_114101

/-!
# A negative eigenvalue of a generalized Cauchy matrix

Source: Suvrit, https://mathoverflow.net/questions/114101 (CC BY-SA 3.0).
The author noted in the original comments that a negative answer had
been communicated privately. This proof gives explicit rational data.
Credit: @connoranderson.

Take k=2 and the 256 vertices with coordinates ±1/2 in eight dimensions.
Entries depend only on Hamming distance. The parity character of the
Boolean cube is an eigenvector, and summing the nine exact rational
entries with signed binomial multiplicities gives a negative eigenvalue.
-/

namespace OMA.S_mo_114101
open Finset

private theorem color_pair (A T : Finset (Fin 8)) (hT : T.card=2) :
    (∏ j ∈ T, if j ∈ A then (5/4:ℝ) else 3/4) = 15/16 +
      (if T ⊆ A then 10/16 else 0) + (if T ⊆ Aᶜ then -(6/16) else 0) := by
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hT
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    norm_num [Finset.prod_insert, Finset.insert_subset_iff, Finset.singleton_subset_iff, hij,hi,hj]

private theorem color_count (A : Finset (Fin 8)) (c : ℝ) :
    (∑ T ∈ (Finset.univ : Finset (Fin 8)).powersetCard 2,
      if T ⊆ A then c else 0) = (A.card.choose 2 : ℝ) * c := by
  classical
  rw [←Finset.sum_filter]
  have eq : ((Finset.univ : Finset (Fin 8)).powersetCard 2).filter
      (fun T => T ⊆ A) = A.powersetCard 2 := by
    ext T
    simp [Finset.mem_powersetCard,and_comm]
  rw [eq]
  simp [Finset.card_powersetCard]

theorem denom_card (A : Finset (Fin 8)) :
    elementary 2 (fun i => if i ∈ A then (5/4:ℝ) else 3/4) =
    ((8-A.card).choose 2 : ℝ)*(3/4)^2 +
    (A.card:ℝ)*((8-A.card:ℕ):ℝ)*(15/16) + (A.card.choose 2:ℝ)*(5/4)^2 := by
  classical
  unfold elementary
  calc
    _ = ∑ T ∈ (Finset.univ : Finset (Fin 8)).powersetCard 2,
        (15/16+(if T ⊆ A then 10/16 else 0)+(if T ⊆ Aᶜ then -(6/16) else 0) : ℝ) := by
      apply Finset.sum_congr rfl
      intro T hT
      exact color_pair A T (Finset.mem_powersetCard.mp hT).2
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,color_count,color_count]
      simp only [Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,Finset.card_compl]
      have ha : A.card ≤ 8 := by simpa using Finset.card_le_univ A
      interval_cases h : A.card <;> norm_num [Nat.choose]
end OMA.S_mo_114101

namespace OMA.S_mo_114101

open Finset Matrix
open scoped symmDiff

private lemma parity_character {α : Type*} [DecidableEq α] (A B : Finset α) :
    (-1 : ℝ)^A.card * (-1 : ℝ)^B.card = (-1 : ℝ)^(A ∆ B).card := by
  have h₁ := card_union_add_card_inter A B
  have h₂ := card_sdiff_add_card_eq_card (show A ∩ B ⊆ A ∪ B from
    inter_subset_left.trans subset_union_left)
  have h₃ : A.card+B.card = (A ∆ B).card+2*(A ∩ B).card := by
    rw [symmDiff_eq_sup_sdiff_inf]
    change A.card+B.card = ((A ∪ B) \ (A ∩ B)).card+2*(A ∩ B).card
    omega
  rw [← pow_add, h₃, pow_add, pow_mul]
  norm_num

/-- The top Walsh character on the eight-dimensional cube detects a negative
quadratic form whenever the alternating binomial transform of the kernel is negative. -/
theorem not_psd_of_walsh (k : ℕ → ℝ)
    (h : (∑ j ∈ Finset.range 9, (Nat.choose 8 j : ℝ) * (-1:ℝ)^j * k j) < 0) :
    ¬ Matrix.PosSemidef (fun A B : Finset (Fin 8) => k (A ∆ B).card) := by
  classical
  let w (A : Finset (Fin 8)) : ℝ := (-1)^A.card
  let eig := ∑ j ∈ Finset.range 9, (Nat.choose 8 j : ℝ) * (-1:ℝ)^j * k j
  have transform (A : Finset (Fin 8)) :
      (∑ B : Finset (Fin 8), (-1:ℝ)^(A ∆ B).card * k (A ∆ B).card) = eig := by
    let e : Finset (Fin 8) ≃ Finset (Fin 8) :=
      ⟨fun B => A ∆ B, fun B => A ∆ B, symmDiff_symmDiff_cancel_left A,
        symmDiff_symmDiff_cancel_left A⟩
    calc
      _ = ∑ B : Finset (Fin 8), (-1:ℝ)^B.card*k B.card :=
        Fintype.sum_equiv e _ _ fun _ => rfl
      _ = eig := by
        simpa [eig, nsmul_eq_mul, mul_assoc] using
          (Finset.sum_powerset_apply_card (fun j => (-1:ℝ)^j*k j)
            (x := (Finset.univ : Finset (Fin 8))))
  intro hp
  have hq := hp.dotProduct_mulVec_nonneg w
  change 0 ≤ ∑ A : Finset (Fin 8), star (w A) * ∑ B : Finset (Fin 8), k (A ∆ B).card * w B at hq
  have row (A : Finset (Fin 8)) :
      star (w A) * ∑ B : Finset (Fin 8), k (A ∆ B).card * w B = eig := by
    rw [Finset.mul_sum, ← transform A]
    apply Finset.sum_congr rfl
    intro B _
    simp only [star_trivial, w, ← parity_character]
    ring
  simp only [row, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hq
  have hcard : 0 < (Fintype.card (Finset (Fin 8)) : ℝ) := by positivity
  exact (mul_neg_of_pos_of_neg hcard h).not_ge hq

end OMA.S_mo_114101

namespace OMA.S_mo_114101
open scoped symmDiff
noncomputable section

private def entry (j : ℕ) : ℝ :=
  ((Nat.choose (8-j) 2 : ℝ)*(3/4)^2 + (j:ℝ)*((8-j : ℕ):ℝ)*(15/16) +
    (Nat.choose j 2 : ℝ)*(5/4)^2)⁻¹

theorem negative_eigenvalue :
    (∑ j ∈ Finset.range 9, (Nat.choose 8 j : ℝ)*(-1:ℝ)^j*entry j) =
      -190592/1063516360725 := by
  norm_num [Finset.sum_range_succ,entry,Nat.choose]

private def vertex (A : Finset (Fin 8)) (i : Fin 8) : ℝ := if i∈A then -1/2 else 1/2

private lemma vertex_inside (A : Finset (Fin 8)) (i : Fin 8) : |vertex A i|<1 := by
  unfold vertex
  split_ifs <;> norm_num

private lemma matrix_entry (A B : Finset (Fin 8)) :
    (elementary 2 (fun i => 1-vertex A i * vertex B i))⁻¹ = entry (A ∆ B).card := by
  have h : (fun i => 1-vertex A i*vertex B i) =
      (fun i => if i ∈ A ∆ B then (5/4:ℝ) else 3/4) := by
    funext i
    by_cases ha : i∈A <;> by_cases hb : i∈B <;>
      norm_num [vertex,Finset.mem_symmDiff,ha,hb]
  rw [h,denom_card]
  rfl

end
end OMA.S_mo_114101

theorem OMA.solution : type_of% @OMA.S_mo_114101.main := by
  classical
  open OMA.S_mo_114101 in
    let e := Fintype.equivFinOfCardEq (show Fintype.card (Finset (Fin 8))=256 by simp)
    let v : Fin 256 → Fin 8 → ℝ := fun a => vertex (e.symm a)
    refine ⟨256,8,2,v,by decide,by decide,by decide,fun a i => vertex_inside _ _,?_⟩
    intro h
    apply not_psd_of_walsh entry (by rw [negative_eigenvalue]; norm_num)
    have eq : (cauchy 2 v).submatrix e e =
        (fun A B : Finset (Fin 8) => entry (symmDiff A B).card) := by
      ext A B
      simpa only [Matrix.submatrix_apply,cauchy,v,Equiv.symm_apply_apply] using matrix_entry A B
    rw [← eq]
    exact h.submatrix e
