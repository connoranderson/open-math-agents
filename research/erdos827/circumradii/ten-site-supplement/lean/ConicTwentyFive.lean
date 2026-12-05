import SevenGood
import GeometryBridge

/-! Every twenty-five points on the normalized rectangular hyperbola
contain five points with pairwise distinct circumradii. -/
namespace RectangularCircumradii
open Erdos827

private theorem h_inv (x : ℝ) : h x⁻¹ = h x := by simp [h, one_div, add_comm]

theorem F_inv (a b c : ℝ) : F a⁻¹ b⁻¹ c⁻¹ = F a b c := by
  simp only [F, ← mul_inv_rev, h_inv]
  congr 1 <;> ring_nf

private theorem five_inv (v : Fin 5 → ℝ) :
    FiveGood (fun i => (v i)⁻¹) ↔ FiveGood v := by simp [FiveGood, F_inv]

private theorem large_half (S : Finset ℝ) (P : ℝ → Prop) (n : ℕ) (hn : 2*n-1 ≤ S.card) :
    ∃ A ⊆ S, n ≤ A.card ∧ ((∀ x ∈ A, P x) ∨ (∀ x ∈ A, ¬ P x)) := by
  classical
  have h := S.card_filter_add_card_filter_not P
  by_cases k : n ≤ (S.filter P).card
  · exact ⟨_,Finset.filter_subset _ _,k,Or.inl (fun x hx => (Finset.mem_filter.mp hx).2)⟩
  · exact ⟨S.filter (fun x => ¬ P x),Finset.filter_subset _ _,by omega,
      Or.inr (fun x hx => (Finset.mem_filter.mp hx).2)⟩

private theorem from_seven (T : Finset ℝ) (nz : ∀ t∈T, t≠0)
    (g : ℝ → ℝ) (lower : ∀ t∈T, 1≤g t) (enough : 7 ≤ (T.image g).card)
    (mode : (∀ t, g t=t^2) ∨ (∀ t, g t=(t^2)⁻¹)) :
    ∃ Y ⊆ T.image point, Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  obtain ⟨S,sub,hcard⟩ := Finset.exists_subset_card_eq enough
  let v := S.orderEmbOfFin hcard
  have hpre (i : Fin 7) : ∃ t ∈ T, g t=v i :=
    Finset.mem_image.mp (sub (S.orderEmbOfFin_mem hcard i))
  choose t ht hv using hpre
  have htinj : Function.Injective t := by
    intro i j e
    exact v.injective ((hv i).symm.trans ((congrArg g e).trans (hv j)))
  obtain ⟨sel,hsel,good⟩ := seven_good v (fun i => (hv i) ▸ lower _ (ht i)) v.strictMono
  let u (i : Fin 5) := t (sel i)
  have hu : Function.Injective u := htinj.comp hsel.injective
  have inT (i : Fin 5) : u i∈T := ht _
  have formula : FiveGood (fun i => (u i)^2) := by
    change FiveGood (fun i => v (sel i)) at good
    rcases mode with direct | reciprocal
    · have he : (fun i => v (sel i)) = (fun i => (u i)^2) :=
        funext (fun i => (hv (sel i)).symm.trans (direct _))
      rwa [he] at good
    · have he : (fun i => v (sel i)) = (fun i => ((u i)^2)⁻¹) :=
        funext (fun i => (hv (sel i)).symm.trans (reciprocal _))
      rw [he] at good
      exact (five_inv _).mp good
  refine ⟨Finset.univ.image (fun i => point (u i)), ?_, ?_, squared_parameters_good u
    (fun i => nz _ (inT i)) hu formula⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image_of_mem _ (inT i)
  · rw [Finset.card_image_of_injective]
    · simp
    · intro i j e
      exact hu (congrArg (fun (p : Plane) => p 0) e)

theorem twenty_five_on_hyperbola (T : Finset ℝ) (nz : ∀ t∈T, t≠0) (size : 25≤T.card) :
    ∃ Y ⊆ T.image point, Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  obtain ⟨A,hA,ha,sign⟩ := large_half T (fun t => 0 ≤ t) 13 size
  obtain ⟨B,hB,hb,side⟩ := large_half A (fun t => 1 ≤ t^2) 7 ha
  have bT : B⊆T := hB.trans hA
  have bnz (z) (hz : z∈B) := nz _ (bT hz)
  have inj : Set.InjOn (fun t : ℝ => t^2) (B : Set ℝ) := by
    intro i hi j hj eq
    have ab := (sq_eq_sq_iff_abs_eq_abs i j).mp eq
    rcases sign with pos | neg
    · simpa [abs_of_nonneg (pos _ (hB hi)),abs_of_nonneg (pos _ (hB hj))] using ab
    · simpa [abs_of_neg (lt_of_not_ge (neg _ (hB hi))),abs_of_neg (lt_of_not_ge (neg _ (hB hj)))] using ab
  have found : ∃ Y ⊆ B.image point, Y.card=5 ∧ HasDistinctCircumradii Y := by
    rcases side with direct | recip
    · apply from_seven B bnz (fun t => t^2) direct _ (Or.inl (fun _ => rfl))
      rwa [Finset.card_image_of_injOn inj]
    · let g (t : ℝ) := (t^2)⁻¹
      have gi : Set.InjOn g (B : Set ℝ) := fun _ hi _ hj h => inj hi hj (inv_injective h)
      apply from_seven B bnz g _ _ (Or.inr (fun _ => rfl))
      · intro t ht
        exact (one_le_inv₀ (sq_pos_of_ne_zero (bnz t ht))).mpr (le_of_not_ge (recip t ht))
      · rwa [Finset.card_image_of_injOn gi]
  obtain ⟨Y,sub,hy⟩ := found
  exact ⟨Y,sub.trans (Finset.image_subset_image bT),hy⟩

end RectangularCircumradii
#print axioms RectangularCircumradii.twenty_five_on_hyperbola
