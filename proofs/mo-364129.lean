import OMAStatements.S_mo_364129

namespace OMA.S_mo_364129

lemma relations (N : ℕ) [NeZero N] (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N)
    (Γ : Subgroup (ZMod N)ˣ) (v : ZMod N → ℚ) :
    (∀ n : ZMod N, n ≠ 0 → ∀ r ∈ Γ,
      ∑ i : ZMod N, (v i : ℂ) * (ζ^((r : ZMod N)*i*n).val - ζ^(i*n).val) = 0) ↔
    ∀ r ∈ Γ, ∀ i : ZMod N, v ((r : ZMod N)*i) = v i := by
  classical
  let χ := AddChar.zmodChar N hζ.pow_eq_one
  have hinj : Function.Injective (fun i : ZMod N => χ.mulShift i) := by
    intro i j hij
    have h := congrArg (fun e : AddChar (ZMod N) ℂ => e 1) hij
    simp only [AddChar.mulShift_apply,mul_one,χ,AddChar.zmodChar_apply] at h
    exact (ZMod.val_injective N) (hζ.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h)
  have reindex (r : (ZMod N)ˣ) (n : ZMod N) :
      ∑ i : ZMod N, (v ((r:ZMod N)*i) : ℂ) * ζ^((r:ZMod N)*i*n).val =
      ∑ i : ZMod N, (v i : ℂ) * ζ^(i*n).val :=
    Equiv.sum_comp r.mulLeft (fun i => (v i : ℂ)*ζ^(i*n).val)
  simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  constructor
  · intro h r hr
    let g (i : ZMod N) : AddChar (ZMod N) ℂ := χ.mulShift ((r:ZMod N)*i)
    have hi : LinearIndependent ℂ (fun i => (g i : ZMod N → ℂ)) :=
      (AddChar.linearIndependent (ZMod N) ℂ).comp g (hinj.comp r.mulLeft.injective)
    have he : ∑ i : ZMod N, (v i : ℂ) • (g i : ZMod N → ℂ) =
        ∑ i : ZMod N, (v ((r:ZMod N)*i) : ℂ) • (g i : ZMod N → ℂ) := by
      funext n
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,g,AddChar.mulShift_apply,
        χ,AddChar.zmodChar_apply, reindex]
      by_cases hn : n=0
      · simp [hn]
      · exact h n hn r hr
    intro i
    exact_mod_cast (Fintype.linearIndependent_iffₛ.mp hi _ _ he i).symm
  · intro h n _ r hr
    rw [← reindex r n]
    simp_rw [h r hr]
end OMA.S_mo_364129

theorem OMA.solution : type_of% @OMA.S_mo_364129.main := by
  intro N _ ζ hζ Γ v _
  exact OMA.S_mo_364129.relations N ζ hζ Γ v
