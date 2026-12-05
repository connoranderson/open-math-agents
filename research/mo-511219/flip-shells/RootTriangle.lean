import Geom

/-! The triangle adjacent to the boundary edge joining the first and last vertices. -/
open Finset OMA.S_mo_511219
namespace AssocEnum

def Tip {n : ℕ} [NeZero n] (U : Tri n) (t : Fin n) : Prop :=
  1 ≤ t.val ∧ t.val+1<n ∧ (t.val=1 ∨ (0,t)∈U.val) ∧ ∀ j : Fin n,(0,j)∈U.val → j.val ≤ t.val

theorem tip_exists {n : ℕ} [NeZero n] (hn : 3≤n) (U : Tri n) : ∃ t : Fin n,Tip U t := by
  classical
  let first : Fin n := ⟨1,by omega⟩
  let vertices := insert first ((U.val.filter (fun e => e.1=0)).image Prod.snd)
  obtain ⟨t,ht,maximum⟩ := exists_max_image vertices Fin.val (insert_nonempty ..)
  have lo := maximum first (mem_insert_self ..)
  change 1 ≤ t.val at lo
  have choice : t.val=1 ∨ (0,t)∈U.val := by
    rcases mem_insert.mp ht with eq|more
    · exact Or.inl (congrArg Fin.val eq)
    · obtain ⟨⟨i,j⟩,ij,rfl⟩ := mem_image.mp more
      obtain ⟨inc,eq⟩ := mem_filter.mp ij
      exact Or.inr (eq ▸ inc)
  have hi : t.val+1<n := by
    rcases choice with eq|mem
    · omega
    · have diag := U.prop.1 _ mem
      simp only [IsDiag,Fin.val_zero,true_and] at diag
      have h := t.isLt
      omega
  refine ⟨t,lo,hi,choice,?_⟩
  intro j hj
  apply maximum _ (Finset.mem_insert_of_mem (mem_image.mpr ⟨(0,j),mem_filter.mpr ⟨hj,rfl⟩,rfl⟩))

theorem tip_unique {n : ℕ} [NeZero n] {U : Tri n} {t s : Fin n} (ht : Tip U t) (hs : Tip U s) : t=s := by
  apply Fin.ext
  obtain ⟨lt,_,tmem,tmax⟩ := ht
  obtain ⟨ls,_,smem,smax⟩ := hs
  exact le_antisymm (tmem.elim (fun eq => eq ▸ ls) (smax _)) (smem.elim (fun eq => eq ▸ lt) (tmax _))

theorem tip_classify {n : ℕ} [NeZero n] {U : Tri n} {t : Fin n} (tip : Tip U t)
    {d : Fin n × Fin n} (hd : d∈U.val) : d.2.val ≤ t.val ∨ t.val ≤ d.1.val := by
  obtain ⟨_,_,edge,bound⟩ := tip
  by_cases zero : d.1=0
  · exact Or.inl (bound d.2 (by simpa only [←zero,Prod.mk.eta] using hd))
  · have pos : 0<d.1.val := by have h : d.1.val≠0 := fun eq => zero (Fin.ext eq);omega
    rcases edge with one|mem
    · exact Or.inr (by omega)
    · have no := U.prop.2.1 _ mem _ hd
      simp only [Crosses,Fin.lt_def,Fin.val_zero] at no
      omega

theorem tip_right {n : ℕ} [NeZero n] {U : Tri n} {t last : Fin n}
    (ht : Tip U t) (hl : last.val+1=n) :
    t.val+1=last.val ∨ (t,last)∈U.val := by
  have tlo := ht.1
  have thi := ht.2.1
  by_cases adj : t.val+1=last.val
  · exact Or.inl adj
  right
  by_contra miss
  have diag : IsDiag n (t,last) := by change t.val+2 ≤ last.val ∧ ¬(t.val=0 ∧ last.val+1=n);omega
  obtain ⟨e,he,cross⟩ := U.prop.2.2 _ diag miss
  have pos := tip_classify ht he
  have fin := e.2.isLt
  have inc := (U.prop.1 _ he).1
  simp only [Crosses,Fin.lt_def] at cross
  omega

end AssocEnum
#print axioms AssocEnum.tip_exists
#print axioms AssocEnum.tip_right
