import FanSize
import FirstReturn
/-! The rooted boundary triangle determines the fan-distance distribution by the ballot first-return sum. -/
open Finset OMA.S_mo_511219 EarDistance AssocShell
namespace AssocEnum

abbrev Pieces (m : ℕ) := Σ s : Fin (m+1), Tri (m+2-s.val) × Tri (s.val+2)

structure RootSplit (m : ℕ) where
  split : Tri (m+3) ≃ Pieces m
  raw_eq : ∀ U,raw U=raw (split U).2.1+(split U).1.val

private instance (n : ℕ) : Finite (Tri n) := by unfold Tri;infer_instance

private theorem noDiag2 (d : Fin 2 × Fin 2) : ¬IsDiag 2 d := by
  intro h; have inc := h.1; have fin := d.2.isLt; omega

private def base : Tri 2 := ⟨∅,by
  refine ⟨by simp,by simp,?_⟩
  intro d hd;exact (noDiag2 _ hd).elim⟩

private theorem empty2 (U : Tri 2) : U.val=∅ := eq_empty_iff_forall_notMem.mpr
  (fun d hd => noDiag2 d (U.prop.1 _ hd))

private theorem base_unique (U : Tri 2) : U=base := Subtype.ext (empty2 U)

theorem polygon_card (splits : ∀m,RootSplit m) (a : ℕ) : Nat.card (Tri (a+2))=catalan a := by
  classical
  induction a using Nat.strong_induction_on with
  | h a smaller =>
    cases a with
    | zero =>
      rw [catalan_zero]
      apply Nat.card_eq_one_iff_unique.mpr
      exact ⟨⟨fun x y => (base_unique x).trans (base_unique y).symm⟩,⟨base⟩⟩
    | succ m =>
      change Nat.card (Tri (m+3))=_
      rw [Nat.card_congr (splits m).split,Nat.card_sigma,catalan_succ]
      apply sum_congr rfl
      intro s _
      have hs := s.isLt
      rw [Nat.card_prod,show m+2-s.val=m-s.val+2 by omega,smaller _ (by omega),smaller _ (by omega)]
      exact mul_comm _ _

private def fiberSigma {ι : Type*} {B : ι→Type*} (p : ∀i,B i→Prop) :
    {x : Sigma B // p x.1 x.2} ≃ Σ i,{b : B i // p i b} where
  toFun x := ⟨x.val.1,x.val.2,x.property⟩
  invFun x := ⟨⟨x.1,x.2.val⟩,x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem fiberPair (a b s k : ℕ) :
    Nat.card {x : Tri a × Tri b // raw x.1+s=k} =
    if s≤k then Nat.card {U : Tri a // raw U=k-s}*Nat.card (Tri b) else 0 := by
  classical
  split_ifs with le
  · let e : {x : Tri a × Tri b // raw x.1+s=k} ≃ {U : Tri a // raw U=k-s} × Tri b :=
      { toFun := fun x => ⟨⟨x.val.1,by have h := x.property;omega⟩,x.val.2⟩
        invFun := fun x => ⟨(x.1.val,x.2),by have h := x.1.property; change raw x.1.val+s=k; omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (Nat.card_prod _ _)
  · let _ : IsEmpty {x : Tri a × Tri b // raw x.1+s=k} := ⟨fun x => by have h := x.property;omega⟩
    exact Nat.card_of_isEmpty

private theorem fan_rec (splits : ∀m,RootSplit m) (m k : ℕ) :
    Nat.card {U : Tri (m+3) // raw U=k} =
      ∑ s∈range (m+1), if s≤k then Nat.card {U : Tri (m+2-s) // raw U=k-s}*catalan s else 0 := by
  classical
  let es := (splits m).split.subtypeEquiv (p:=fun U => raw U=k)
    (q:=fun x => raw x.2.1+x.1.val=k) (fun U => by rw [(splits m).raw_eq])
  rw [Nat.card_congr es,Nat.card_congr (fiberSigma (fun (s : Fin (m+1)) (x : Tri (m+2-s.val) × Tri (s.val+2)) => raw x.1+s.val=k)),Nat.card_sigma]
  simp_rw [fiberPair,polygon_card splits]
  rw [←Fin.sum_univ_eq_sum_range]

theorem fan_of_splits (splits : ∀m,RootSplit m) {n : ℕ} (hn : 2≤n) (k : ℕ) :
    (Set.ncard {U : Tri n | raw U=k} : ℤ)=F n k := by
  classical
  change (Nat.card {U : Tri n // raw U=k} : ℤ)=F n k
  induction n using Nat.strong_induction_on generalizing k with
  | h n smaller =>
    by_cases two : n=2
    · subst n
      have raw0 (x : Tri 2) : raw x=0 := by simp [raw,empty2 x]
      by_cases zero : k=0
      · subst k; rw [F_zero]
        exact_mod_cast (Nat.card_eq_one_iff_unique.mpr
          ⟨⟨fun x y => Subtype.ext ((base_unique x.val).trans (base_unique y.val).symm)⟩,
            ⟨⟨base,raw0 base⟩⟩⟩ : Nat.card {U : Tri 2 // raw U=0}=1)
      · let _ : IsEmpty {U : Tri 2 // raw U=k} := ⟨fun u => zero (u.property.symm.trans (raw0 _))⟩
        simp [F,zero,Nat.card_of_isEmpty]
    obtain ⟨m,rfl⟩ : ∃m,n=m+3 := ⟨n-3,by omega⟩
    by_cases excess : m<k
    · have no (U : Tri (m+3)) : raw U≠k := by
        have bound := card_le_card (filter_subset (fun e : Fin (m+3) × Fin (m+3) => e.1.val≠0) U.val)
        rw [size_tri (by omega)] at bound
        change raw U ≤ _ at bound
        omega
      let _ : IsEmpty {U : Tri (m+3) // raw U=k} := ⟨fun u => no _ u.property⟩
      rw [Nat.card_of_isEmpty,AssocTail.dead excess];rfl
    rw [fan_rec splits,Nat.cast_sum]
    have sub : range (k+1)⊆range (m+1) := range_mono (by omega)
    have crop := sum_subset sub (f:=fun s => ((if s≤k then Nat.card {U : Tri (m+2-s) // raw U=k-s}*catalan s else 0 : ℕ):ℤ))
      (fun s _ miss => by have ns : ¬s≤k := fun h => miss (mem_range.mpr (by omega));simp [ns])
    rw [←crop]
    apply Eq.trans _ (AssocFirstReturn.first_return (v:=m+3) (u:=k) (by omega))
    apply sum_congr rfl
    intro s hs
    have lt := mem_range.mp hs
    rw [if_pos (by omega : s≤k),Nat.cast_mul,smaller _ (by omega) (by omega)]
    rw [show m+3-s-1=m+2-s by omega]
    exact mul_comm _ _
end AssocEnum
#print axioms AssocEnum.polygon_card
#print axioms AssocEnum.fan_of_splits
