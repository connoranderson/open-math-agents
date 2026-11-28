import OMAStatements.S_mo_342993

namespace OMA.S_mo_342993
open Polynomial
variable {K : Type*} [Field K] {k s : ℕ} (x : Fin k → K)

private lemma local_at (hx : Function.Injective x) (i : Fin k) :
    (localFactor x s i).eval (x i)=1 := by
  have h : ∏ j ∈ Finset.univ.erase i, (x i-x j)^s ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact pow_ne_zero _ (sub_ne_zero.mpr (hx.ne (Ne.symm (Finset.ne_of_mem_erase hj))))
  simp [localFactor,eval_prod,h]

private lemma pw_dvd (i : Fin k) : (X-C (x i))^s ∣ nodal x s :=
  Finset.dvd_prod_of_mem (fun j => (X-C (x j))^s) (Finset.mem_univ i)

private lemma cardinal_dvd (hx : Function.Injective x) (i j : Fin k) (t : ℕ) :
    (X-C (x j))^s ∣ cardinalPoly x s i t - (if i=j then (X-C (x i))^t else 0) := by
  classical
  let Y := X-C (x i)
  let L := localFactor x s i
  let raw := Y^t*(1-(1-L)^s)
  have hrem : (X-C (x j))^s ∣ cardinalPoly x s i t - raw :=
    (pw_dvd x j).trans (dvd_modByMonic_sub raw (nodal x s))
  have hraw : (X-C (x j))^s ∣ raw - (if i=j then Y^t else 0) := by
    split_ifs with hij
    · subst j
      have hh : Y ∣ 1-L := by
        apply dvd_iff_isRoot.mpr
        simp [L,IsRoot.def,local_at x hx]
      have he : raw-Y^t = -(Y^t*(1-L)^s) := by dsimp [raw];ring
      rw [he,dvd_neg]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hh s) _
    · have hL : (X-C (x j))^s ∣ L := by
        apply dvd_mul_of_dvd_right
        exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
      have hd : L ∣ 1-(1-L)^s := by
        convert! sub_dvd_pow_sub_pow (1:K[X]) (1-L) s using 1 <;> simp
      dsimp only [raw];rw [sub_zero]
      exact dvd_mul_of_dvd_right (hL.trans hd) _
  simpa only [sub_add_sub_cancel] using dvd_add hrem hraw

private lemma cardinal_jet (hx : Function.Injective x) (i j : Fin k) (t h : Fin s) :
    (taylor (x j) (cardinalPoly x s i t.val)).coeff h.val = if (t,i)=(h,j) then 1 else 0 := by
  classical
  have hd := map_dvd (taylorAlgHom (x j)) (cardinal_dvd (s := s) x hx i j t.val)
  have hxj : (taylorAlgHom (x j)) (X-C (x j)) = X := by simp
  rw [map_pow,hxj,map_sub] at hd
  have hh := (X_pow_dvd_iff.mp hd) h.val h.isLt
  rw [coeff_sub,sub_eq_zero] at hh
  refine hh.trans ?_
  by_cases hji : i=j
  · subst j
    simp [coeff_X_pow,Fin.ext_iff,eq_comm]
  · simp [hji]

private lemma cardinal_deg (hk : 0<k) (hs : 0<s) (i : Fin k) (t : Fin s) :
    (cardinalPoly x s i t.val).natDegree < k*s := by
  have hm : (nodal x s).Monic := monic_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (x i)).pow s)
  have hd : (nodal x s).natDegree = k*s := by
    simp only [nodal,natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (x i)).pow s),
      natDegree_pow,natDegree_X_sub_C,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_id]
  have hn : nodal x s ≠ 1 := by intro hh;rw [hh,natDegree_one] at hd;exact (Nat.mul_pos hk hs).ne hd
  rw [←hd]
  exact natDegree_modByMonic_lt _ hm hn

private lemma jet_expansion {N : ℕ} (p : K[X]) (hp : p.natDegree<N) (a : K) (t : ℕ) :
    (taylor a p).coeff t = ∑ r : Fin N, p.coeff r.val*((r.val.choose t : K)*a^(r.val-t)) := by
  rw [taylor_coeff]
  conv_lhs => rw [p.as_sum_range' N hp]
  simp only [map_sum,eval_finsetSum,hasseDeriv_monomial,eval_monomial,Finset.sum_range]
  apply Finset.sum_congr rfl
  intro r _
  ring

lemma inverse_left (hk : 0<k) (hs : 0<s) (hx : Function.Injective x) :
    inverseFormula x s * confluent x s = 1 := by
  ext p q
  rw [Matrix.mul_apply]
  change (∑ r : Fin (k*s), (cardinalPoly x s p.2 p.1.val).coeff r.val *
    ((r.val.choose q.1.val : K)*(x q.2)^(r.val-q.1.val))) = _
  rw [←jet_expansion _ (cardinal_deg x hk hs _ _) _ _,cardinal_jet x hx]
  rfl

end OMA.S_mo_342993

theorem OMA.solution : type_of% @OMA.S_mo_342993.main := by
  intro K _ k s hk hs x hx
  have h := OMA.S_mo_342993.inverse_left x hk hs hx
  have e : (Fin s × Fin k) ≃ Fin (k*s) := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  have hg := (Matrix.mul_eq_one_comm_of_equiv e).mp h
  refine ⟨h,hg,fun b v => ⟨?_,?_⟩⟩
  · intro hv
    rw [←hv,Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec,hg,Matrix.one_mulVec]
