import OMAStatements.S_mo_210872

namespace OMA.S_mo_210872
open Finset Polynomial
noncomputable section
private theorem coeffProd {ι A G : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [AddCommMonoid G]
    [DecidableEq G] (f : ι → A → G) :
    (∏ i, ∑ a, (AddMonoidAlgebra.single (f i a) 1 : AddMonoidAlgebra ℕ G)).coeff 0 =
      (univ.filter (fun x : ι → A => (∑ i, f i (x i))=0)).card := by
  classical
  simp [Fintype.prod_sum,AddMonoidAlgebra.prod_single,
    AddMonoidAlgebra.coeff_sum,Finsupp.single_apply,Finset.sum_boole]

private theorem jointEq {n L : ℕ} (T : Finset (Mask n)) (hT : T ⊆ labels n) :
    joint L T = (univ.filter (fun x : Box n L => T ⊆ hits x)).card := by
  classical
  rw [joint,coeffProd]
  congr 1
  ext x
  simp only [Finset.mem_filter,mem_univ,true_and]
  have h (s : Mask n) : (∑ i, col T i (x i)) s = if s∈T then summ x s else 0 := by
    by_cases h : s∈T <;> simp [col,h,summ,Finset.sum_apply]
  constructor
  · intro he s hs
    refine mem_filter.mpr ⟨hT hs,?_⟩
    simpa [h,hs] using congrFun he s
  · intro he
    funext s
    by_cases hs : s∈T
    · simpa [h,hs] using (mem_filter.mp (he hs)).2
    · simp [h,hs]

private theorem expansion {n L : ℕ} (x : Box n L) :
    (X : ℤ[X])^(hits x).card =
      ∑ T ∈ (labels n).powerset, if T ⊆ hits x then (X-1)^T.card else 0 := by
  classical
  have sub : hits x ⊆ labels n := filter_subset .. 
  have h : ∏ _i ∈ hits x, (1+((X:ℤ[X])-1)) = (X:ℤ[X])^(hits x).card := by simp
  rw [←h,Finset.prod_one_add]
  simp only [Finset.prod_const]
  rw [←Finset.sum_filter]
  congr 1
  ext T
  simp only [mem_powerset,mem_filter]
  exact ⟨fun ht => ⟨ht.trans sub,ht⟩,And.right⟩

private theorem fullLaw (n L : ℕ) (m : ℕ) : (mass n L m:ℤ)=(law n L).coeff m := by
  classical
  have h : (∑ x : Box n L,(X : ℤ[X])^(hits x).card) = law n L := by
    simp_rw [expansion]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T hT
    rw [jointEq T (mem_powerset.mp hT)]
    simp [Finset.sum_ite,nsmul_eq_mul]
  rw [←h,Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_X_pow,mass,eq_comm,Finset.sum_boole]
end
end OMA.S_mo_210872

namespace OMA.S_mo_210872
open Finset
noncomputable section
private theorem oneCount {n L : ℕ} (s : Mask n) :
    (univ.filter (fun x : Box n L => summ x s=0)).card =
      ((step L)^s.card).coeff 0 * (2*L+1)^(n-s.card) := by
  classical
  let f (i : Fin n) (v : Fin (2*L+1)) : ℤ := if i∈s then val v else 0
  have h (x : Box n L) : (∑ i, f i (x i))=summ x s := by simp [f,summ]
  have pp (i : Fin n) : (∑ v, (AddMonoidAlgebra.single (f i v) 1 : AddMonoidAlgebra ℕ ℤ)) =
      if i∈s then step L else AddMonoidAlgebra.single 0 (2*L+1) := by
    by_cases hi : i∈s <;> simp [f,hi,step]
  have hc := coeffProd f
  simp only [h,pp] at hc
  rw [←hc,Finset.prod_ite]
  simp only [prod_const,AddMonoidAlgebra.single_pow,nsmul_zero,AddMonoidAlgebra.coeff_mul_single_zero]
  simp [Finset.filter_not,Finset.card_sdiff_of_subset (Finset.subset_univ s)]
private theorem meanEq (n L : ℕ) : (∑ x : Box n L,(hits x).card)=meanCount n L := by
  classical
  have h (x : Box n L) : (hits x).card = ∑ s ∈ labels n, if summ x s=0 then 1 else 0 := by
    simp [hits,Finset.sum_boole]
  simp only [h,meanCount]
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun s _ => by simpa [Finset.sum_boole] using oneCount (L := L) s)
end
end OMA.S_mo_210872

namespace OMA.S_mo_210872
open Finset
noncomputable section
private theorem pinOne {n L : ℕ} (s : Mask n) (j : Fin n) (hj : j∈s) {x y : Box n L}
    (hx : summ x s=0) (hy : summ y s=0) (hfree : ∀ k∈s,k≠j → x k=y k) : x j=y j := by
  have hsum : (∑ k ∈ s.erase j,val (x k)) = ∑ k ∈ s.erase j,val (y k) := by
    exact sum_congr rfl (fun k hk => congrArg val (hfree k (mem_of_mem_erase hk) (ne_of_mem_erase hk)))
  have h₁ := sum_erase_add (s := s) (fun k => val (x k)) hj
  have h₂ := sum_erase_add (s := s) (fun k => val (y k)) hj
  change _ = summ x s at h₁
  change _ = summ y s at h₂
  rw [hsum,hx] at h₁
  rw [hy] at h₂
  apply Fin.ext
  have hc : val (x j)=val (y j) := by linarith
  unfold val at hc
  omega

private theorem pairOriented {n L : ℕ} (s t : Mask n) (i j : Fin n)
    (his : i∈s) (hit : i∉t) (hjt : j∈t) :
    (univ.filter (fun x : Box n L => summ x s=0 ∧ summ x t=0)).card ≤ (2*L+1)^(n-2) := by
  classical
  have hij : i≠j := fun h => hit (h ▸ hjt)
  let R := (univ.erase i).erase j
  have hcard : R.card=n-2 := by
    have hj : j∈(univ.erase i) := by simp [Ne.symm hij]
    simp [R,card_erase_of_mem hj,card_erase_of_mem (mem_univ i),Nat.sub_sub]
  let U := {x : Box n L // summ x s=0 ∧ summ x t=0}
  let f (x : U) (k : R) := x.1 k.1
  have hinj : Function.Injective f := by
    intro x y he
    have hfree (k : Fin n) (hi : k≠i) (hj : k≠j) : x.1 k=y.1 k := by
      exact congrFun he ⟨k,by simp [R,hi,hj]⟩
    have hje : x.1 j=y.1 j := pinOne t j hjt x.2.2 y.2.2
      (fun k hk hj => hfree k (fun hh => hit (hh ▸ hk)) hj)
    have hie : x.1 i=y.1 i := pinOne s i his x.2.1 y.2.1 (fun k _ hk => by
      by_cases h : k=j
      · simpa [h] using hje
      · exact hfree k hk h)
    apply Subtype.ext
    funext k
    by_cases h : k=i
    · simpa [h] using hie
    by_cases h' : k=j
    · simpa [h'] using hje
    exact hfree k h h'
  have h := Fintype.card_le_of_injective f hinj
  simpa [U,Fintype.card_subtype,Fintype.card_fun,hcard] using h

private theorem pairBound {n L : ℕ} {s t : Mask n} (hs : s ∈ labels n) (ht : t∈labels n) (hne : s≠t) :
    (univ.filter (fun x : Box n L => summ x s=0 ∧ summ x t=0)).card ≤ (2*L+1)^(n-2) := by
  have hsn : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (ne_of_mem_erase hs)
  have htn : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr (ne_of_mem_erase ht)
  by_cases h : s ⊆ t
  · obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp (fun h' => hne (Subset.antisymm h h'))
    obtain ⟨j,hj⟩ := hsn
    simpa [and_comm] using pairOriented (L := L) t s i j hi hi' hj
  · obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp h
    obtain ⟨j,hj⟩ := htn
    exact pairOriented s t i j hi hi' hj
end
end OMA.S_mo_210872

namespace OMA.S_mo_210872
open Finset
noncomputable section
private theorem pairMoment (n L : ℕ) :
    (∑ x : Box n L,(hits x).card*((hits x).card-1)) ≤
      (labels n).card*((labels n).card-1)*(2*L+1)^(n-2) := by
  classical
  let A := labels n
  let I (x : Box n L) (s t : Mask n) := if summ x s=0 ∧ summ x t=0 then 1 else 0
  have inner (x : Box n L) (s : Mask n) (hs : s ∈ A) :
      (∑ t ∈ A.erase s, I x s t) = if s∈hits x then (hits x).card-1 else 0 := by
    by_cases hh : summ x s=0
    · have hm : s∈hits x := mem_filter.mpr ⟨hs,hh⟩
      rw [if_pos hm,←card_erase_of_mem hm]
      have he : (A.erase s).filter (fun t => summ x t=0) = (hits x).erase s := by
        ext t
        simp [A,hits,and_assoc]
      simp [I,hh,Finset.sum_boole,he]
    · have hm : s∉hits x := fun h => hh (mem_filter.mp h).2
      simp [I,hh,hm]
  have counts (x : Box n L) : (hits x).card*((hits x).card-1) =
      ∑ s ∈ A,∑ t ∈ A.erase s,I x s t := by
    simp only [sum_congr rfl (inner x)]
    have hh : A.filter (fun s => s∈hits x) = hits x := by
      ext s
      exact (mem_filter.trans ⟨And.right,fun h => ⟨(mem_filter.mp h).1,h⟩⟩)
    rw [← Finset.sum_filter,hh,Finset.sum_const]
    rfl
  calc
    _ = ∑ s ∈ A,∑ t ∈ A.erase s,∑ x : Box n L,I x s t := by
      simp_rw [counts]
      rw [Finset.sum_comm]
      exact sum_congr rfl (fun s _ => Finset.sum_comm)
    _ ≤ ∑ s ∈ A,∑ _t ∈ A.erase s,(2*L+1)^(n-2) := by
      apply sum_le_sum
      intro s hs
      apply sum_le_sum
      intro t ht
      simpa [I,Finset.sum_boole] using pairBound (L := L) hs (mem_of_mem_erase ht)
        (Ne.symm (ne_of_mem_erase ht))
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul]
      calc
        _ = ∑ _s ∈ A,(A.card-1)*(2*L+1)^(n-2) :=
          sum_congr rfl (fun s hs => by rw [card_erase_of_mem hs]; simp)
        _ = _ := by simp [A,mul_assoc]
end
end OMA.S_mo_210872

open OMA.S_mo_210872 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_210872.main := by
  intro n L
  classical
  let Y (x : Box n L) := (hits x).card
  have m1 : mass n L 1 = ∑ x : Box n L, if Y x=1 then 1 else 0 := by simp [mass,Y,Finset.sum_boole]
  have mt : tail n L = ∑ x : Box n L, if 2≤Y x then 1 else 0 := by simp [tail,Y,Finset.sum_boole]
  have hm := pairMoment n L
  have h (y : ℕ) : 2*(if 2≤y then 1 else 0) ≤ y*(y-1) ∧
      (if y=1 then 1 else 0) ≤ y ∧ y ≤ (if y=1 then 1 else 0)+y*(y-1) := by
    rcases y with _|(_|z)
    · decide
    · decide
    · have hh : 1 ≤ z+2-1 := by omega
      have hprod : z+2 ≤ (z+2)*(z+2-1) := (Nat.mul_one (z+2)).symm.le.trans (Nat.mul_le_mul_left _ hh)
      change 2*(if 2≤z+2 then 1 else 0) ≤ (z+2)*(z+2-1) ∧
        (if z+2=1 then 1 else 0) ≤ z+2 ∧ z+2 ≤ (if z+2=1 then 1 else 0)+(z+2)*(z+2-1)
      simp only [show 2 ≤ z+2 by omega,if_true,show z+2 ≠ 1 by omega,if_false,Nat.mul_one,Nat.zero_add]
      exact ⟨(by omega : 2 ≤ z+2).trans hprod,Nat.zero_le _,hprod⟩
  refine ⟨fullLaw n L,meanEq n L,?_,?_,?_⟩
  · rw [mt,Finset.mul_sum]
    exact (sum_le_sum (fun x _ => (h (Y x)).1)).trans hm
  · rw [m1,←meanEq]
    exact sum_le_sum (fun x _ => (h (Y x)).2.1)
  · rw [←meanEq,m1]
    exact (sum_le_sum (s := univ) (fun x _ => (h (Y x)).2.2)).trans
      ((Finset.sum_add_distrib ..).le.trans (Nat.add_le_add_left hm _))
