import OMAStatements.S_mo_338405

namespace OMA.S_mo_338405
open Matrix Finset
private lemma radix (L d : ℕ) (hL : 0 < L) (t : ℕ) (ht : t < L^d) :
    ∃ u : Fin d → Fin L, ∑ i, (u i).val*L^i.val=t := by
  induction d generalizing t with
  | zero =>
    have ht' : t=0 := by simpa using ht
    exact ⟨Fin.elim0,by simp [ht']⟩
  | succ d ih =>
    have hq : t/L < L^d := (Nat.div_lt_iff_lt_mul hL).mpr (by rwa [pow_succ] at ht)
    obtain ⟨v,hv⟩ := ih (t/L) hq
    let u : Fin (d+1) → Fin L := Fin.cons ⟨t%L,Nat.mod_lt _ hL⟩ v
    refine ⟨u,?_⟩
    rw [Fin.sum_univ_succ]
    simp only [u,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ,
      ← mul_assoc,←sum_mul,hv]
    rw [Nat.mul_comm, Nat.mod_add_div]

private lemma singular_box (p d L : ℕ) [Fact p.Prime] (hd : 0 < d) (hL : 0 < L) (hp : p ≤ L^d)
    (M : Mat d (ZMod p)) : ∃ e : Mat d (Fin L), (M+offset e).det=0 := by
  classical
  let v := fun i : Fin d => (L : ZMod p)^i.val
  have hv : v ≠ 0 := by
    intro h
    have he := congrFun h ⟨0,hd⟩
    simp [v] at he
  have hrow (i : Fin d) : ∃ u : Fin d → Fin L,
      (∑ j, ((u j).val : ZMod p)*v j) = -((M*ᵥv) i) := by
    let a := -((M*ᵥv) i)
    obtain ⟨u,hu⟩ := radix L d hL a.val ((ZMod.val_lt a).trans_le hp)
    refine ⟨u,?_⟩
    have he := congrArg (fun k : ℕ => (k:ZMod p)) hu
    simpa [v,a] using he
  choose e he using hrow
  have hk : (M+offset e)*ᵥv=0 := by
    ext i
    rw [add_mulVec]
    change (M*ᵥv) i + (∑ j, ((e i j).val:ZMod p)*v j) = 0
    rw [he,add_neg_cancel]
  refine ⟨e,?_⟩
  by_contra hn
  have hi := Matrix.mulVec_injective_of_isUnit ((M+offset e).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hn))
  exact hv (hi (hk.trans (mulVec_zero _).symm))
end OMA.S_mo_338405

namespace OMA.S_mo_338405
open Matrix Finset
private lemma det_bounded {d : ℕ} (A : Mat d ℤ) (B : ℤ) (h : ∀ i j, |A i j|≤B) :
    |A.det| ≤ (d.factorial:ℤ)*B^d := by
  rw [Matrix.det_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hprod (σ : Equiv.Perm (Fin d)) : |∏ i, A (σ i) i| ≤ B^d := by
    rw [Finset.abs_prod]
    exact (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => h (σ i) i)).trans_eq (by simp)
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), B^d := by
      apply sum_le_sum
      intro σ _
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ|hσ <;> simpa [hσ,Units.smul_def] using hprod σ
    _ = _ := by simp [Fintype.card_perm]

private lemma nonsingular_box (p d L : ℕ) [Fact p.Prime] (hp : p≠2)
    (hsize : d.factorial*L^d < p) :
    ∃ M : Mat d (ZMod p), ∀ e : Mat d (Fin L), (M+offset e).det≠0 := by
  let M : Mat d (ZMod p) := (2:ZMod p)⁻¹ • 1 - Matrix.of (fun _ _ => ((L/2:ℕ):ZMod p))
  have h2 : (2:ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · exact (Fact.out : p.Prime).ne_one h
    · exact hp h
  refine ⟨M,?_⟩
  intro e
  let E : Mat d ℤ := .of fun i j => ((e i j).val:ℤ)-((L/2:ℕ):ℤ)
  let A : Mat d ℤ := 1+(2:ℤ) • E
  have hpar : A.map (fun a : ℤ => (a : ZMod 2))=1 := by
    ext i j
    simp only [A,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Int.cast_add,Int.cast_mul,Int.cast_ofNat, Matrix.one_apply]
    split <;> simp [show (2:ZMod 2)=0 from rfl]
  have ha : A.det ≠ 0 := by
    intro h
    have he := congrArg Matrix.det hpar
    rw [←Int.cast_det,h,Int.cast_zero,det_one] at he
    exact zero_ne_one he
  have hb : |A.det| ≤ (d.factorial:ℤ)*(L:ℤ)^d := by
    apply det_bounded
    intro i j
    have ht := (e i j).isLt
    simp only [A,E,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Matrix.of_apply]
    split <;> apply abs_le.mpr <;> omega
  have hmod : (A.det : ZMod p) ≠ 0 := by
    intro hz
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd A.det p).mp hz
    have hdvd : p ∣ A.det.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdiv
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hdvd
    have habs := Int.natCast_natAbs A.det
    have hp' : (d.factorial:ℤ)*(L:ℤ)^d < p := by exact_mod_cast hsize
    omega
  have hmat : A.map (fun a : ℤ => (a : ZMod p)) = (2:ZMod p) • (M+offset e) := by
    ext i j
    simp only [A,E,M,Matrix.map_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,offset,Matrix.of_apply,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,
      Matrix.one_apply]
    split <;> simp [mul_add,mul_sub,h2] <;> ring
  intro hz
  have he := congrArg Matrix.det hmat
  rw [←Int.cast_det,det_smul,hz,mul_zero] at he
  exact hmod he
end OMA.S_mo_338405

namespace OMA.S_mo_338405
open Matrix
lemma solve : ∀ (p d L : ℕ) [Fact p.Prime], 0 < d → 0 < L →
    ((p ≤ L^d → ∀ M : Mat d (ZMod p), ∃ e : Mat d (Fin L), (M+offset e).det=0) ∧
     (L=1 ∨ d.factorial*L^d < p → ∃ M : Mat d (ZMod p), ∀ e : Mat d (Fin L), (M+offset e).det≠0)) := by
  intro p d L _ hd hL
  refine ⟨singular_box p d L hd hL,?_⟩
  intro h
  by_cases he : L=1
  · subst L
    refine ⟨1,fun e => ?_⟩
    have hz : offset (p:=p) e = 0 := by ext i j; simp [offset]
    simp [hz]
  · have hp : p≠2 := by
      have hpow : L ≤ L^d := by
        simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ d from hd)
      have hfact : 1 ≤ d.factorial := Nat.factorial_pos _
      have hb : L ≤ d.factorial*L^d := by nlinarith
      omega
    exact nonsingular_box p d L hp (h.resolve_left he)
end OMA.S_mo_338405

open OMA.S_mo_338405 in
theorem OMA.solution : type_of% @OMA.S_mo_338405.main := solve
