import OMAStatements.S_mo_472881
import Mathlib

namespace OMA.S_mo_472881
open MvPolynomial

private lemma separate {d : ℕ} (u v : V d) (h : u ≠ v) :
    ∃ p : P d, eval u p = 1 ∧ eval v p = 0 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, u j ≠ v j := by
    by_contra! he
    exact h (funext he)
  refine ⟨C (u j-v j)⁻¹ * (X j-C (v j)), ?_, ?_⟩ <;> simp [sub_ne_zero.mpr hj]

private lemma indicator {d : ℕ} (S : Finset (V d)) (u : V d) :
    ∃ p : P d, ∀ v ∈ S, eval v p = if v = u then 1 else 0 := by
  classical
  choose L hone hzero using fun v : ↥(S.erase u) => separate u v.val
    (Finset.ne_of_mem_erase v.property).symm
  refine ⟨∏ v, L v, ?_⟩
  intro v hv
  by_cases he : v=u
  · subst v
    simp [hone]
  · simp only [he, if_false, map_prod]
    let j : ↥(S.erase u) := ⟨v,Finset.mem_erase.mpr ⟨he,hv⟩⟩
    have hz : eval v (L j) = 0 := hzero j
    exact Finset.prod_eq_zero (f := fun k : ↥(S.erase u) => eval v (L k)) (Finset.mem_univ j) hz

lemma pointwise {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : Representation ℂ G (V d)) (H : Subgroup G) (v : V d) (hv : Admissible ρ H v) :
    ∃ p : P d, Selects ρ H v p := by
  classical
  let O := Finset.univ.image (fun g : G => ρ g v)
  let I := Finset.univ.image (fun g : H => ρ g.val v)
  choose L hL using indicator O
  refine ⟨∑ q ∈ I, L q, ?_⟩
  have hsum (g : G) : eval (ρ g v) (∑ q ∈ I, L q) = if ρ g v ∈ I then 1 else 0 := by
    simp [hL _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ g) : ρ g v ∈ O)]
  constructor
  · intro g hg
    rw [hsum, if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨g,hg⟩ : H)))]
  · intro g hg
    rw [hsum, if_neg]
    intro hin
    obtain ⟨h,_,hh⟩ := Finset.mem_image.mp hin
    apply hg
    have hfix : ρ (h.val⁻¹*g) v = v := by
      rw [map_mul, Module.End.mul_apply, ← hh, ← Module.End.mul_apply, ← map_mul]
      simp
    simpa using H.mul_mem h.property (hv _ hfix)

end OMA.S_mo_472881

namespace OMA.S_mo_472881
open Polynomial

private lemma on_line {d : ℕ} (c : P d) (v : V d) :
    ∃ q : ℂ[X], ∀ t : ℂ, q.eval t = MvPolynomial.eval (t • v) c := by
  let q := MvPolynomial.eval₂Hom Polynomial.C (fun i => X*C (v i)) c
  refine ⟨q, fun t => ?_⟩
  change (Polynomial.evalRingHom t) (MvPolynomial.eval₂Hom _ _ _) = _
  rw [MvPolynomial.map_eval₂Hom]
  congr 1
  ext <;> simp [MvPolynomial.eval]
  apply mul_comm

private lemma simultaneous {I : Type} [Countable I] (q : I → ℂ[X]) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ i, q i ≠ 0 → (q i).eval t ≠ 0 := by
  classical
  let B : Set ℂ := {0} ∪ ⋃ i, ((q i).roots.toFinset : Set ℂ)
  have hB : B.Countable := (Set.countable_singleton _).union
    (Set.countable_iUnion fun i => (q i).roots.toFinset.finite_toSet.countable)
  have hn : ∃ t, t ∉ B := by
    by_contra! h
    exact not_countable_complex (hB.mono (fun t _ => h t))
  obtain ⟨t,ht⟩ := hn
  refine ⟨t, fun h => ht (Or.inl h), fun i hi hz => ht (Or.inr (Set.mem_iUnion.mpr ⟨i,?_⟩))⟩
  simpa [Polynomial.mem_roots hi, Polynomial.IsRoot] using hz

lemma obstruction {G : Type} [Group G] {d : ℕ} (ρ : Representation ℂ G (V d))
    (H : Subgroup G) (v : V d) (hH : H ≠ ⊤) (hv : Admissible ρ H v)
    (p : V d → P d) (hp : ∀ x, Admissible ρ H x → Selects ρ H x (p x))
    (hc : ∀ m : Fin d →₀ ℕ, ∃ c : P d, ∀ x, Admissible ρ H x →
      MvPolynomial.coeff m (p x) = MvPolynomial.eval x c) : False := by
  classical
  have had (t : ℂ) (ht : t ≠ 0) : Admissible ρ H (t • v) := by
    intro g he
    apply hv g
    rw [map_smul] at he
    exact (smul_right_injective _ ht) he
  choose c hc using hc
  choose q hq using fun m => on_line (c m) v
  have hcoeff (m : Fin d →₀ ℕ) (t : ℂ) (ht : t ≠ 0) :
      (p (t • v)).coeff m = (q m).eval t := (hc m _ (had t ht)).trans (hq m t).symm
  obtain ⟨t₀,ht₀,hgen⟩ := simultaneous q
  let S := (p (t₀ • v)).support
  have hs (t : ℂ) (ht : t ≠ 0) : (p (t • v)).support ⊆ S := by
    intro m hm
    apply MvPolynomial.mem_support_iff.mpr
    rw [hcoeff m t₀ ht₀]
    apply hgen m
    intro hz
    apply MvPolynomial.mem_support_iff.mp hm
    simp [hcoeff m t ht, hz]
  let f (w : V d) : ℂ[X] := ∑ m ∈ S, q m * ∏ j, (X*C (w j))^(m j)
  have hval (w : V d) (t : ℂ) (ht : t ≠ 0) :
      (f w).eval t = MvPolynomial.eval (t • w) (p (t • v)) := by
    rw [MvPolynomial.eval_eq']
    simp only [f, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Pi.smul_apply, smul_eq_mul]
    simp_rw [← hcoeff _ t ht]
    exact (Finset.sum_subset (hs t ht) (by intro m _ hm; simp [MvPolynomial.notMem_support_iff.mp hm])).symm
  have hconst (w : V d) (b : ℂ) (hb : ∀ t : ℂ, t ≠ 0 → (f w).eval t = b) : f w = C b := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.finite_singleton (0 : ℂ)).infinite_compl.mono
    intro t ht
    simpa using hb t ht
  obtain ⟨g,hg⟩ : ∃ g, g ∉ H := by
    by_contra! hall
    exact hH (top_unique fun x _ => hall x)
  have h1 : f v = C 1 := hconst v 1 fun t ht => by
    rw [hval _ _ ht]
    simpa using (hp _ (had t ht)).1 1 H.one_mem
  have h0 : f (ρ g v) = C 0 := hconst _ 0 fun t ht => by
    rw [hval _ _ ht, ← map_smul]
    exact (hp _ (had t ht)).2 _ hg
  have he : (f v).eval 0 = (f (ρ g v)).eval 0 := by
    simp [f, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  simp [h1, h0] at he

end OMA.S_mo_472881


theorem OMA.solution : type_of% @OMA.S_mo_472881.main := by
  intro G _ _ d ρ H v _ hH hv
  refine ⟨OMA.S_mo_472881.pointwise ρ H v hv, ?_⟩
  rintro ⟨p, hp, hc⟩
  exact OMA.S_mo_472881.obstruction ρ H v hH hv p hp hc
