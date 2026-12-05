import PolymerFactorization
import PolymerComponents

open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar PolygonShell
noncomputable section
namespace PolygonPolymer

def anchored {n} (T : Tri n) (U : Finset (Diag n)) (x : Diag n) : Finset (Finset (Diag n)) := by
  classical
  exact U.powerset.filter (fun C=>x∈C ∧ linked T C)

private noncomputable def chooseComponent {n} (T : Tri n) (S : Finset (Diag n)) (x : Diag n) : Finset (Diag n) :=
  if h : x∈S then (component_exists T S h).choose else ∅

private theorem chosen {n} (T : Tri n) (S) {x} (h : x∈S) :
    componentOf T S x (chooseComponent T S x) := by
  simpa only [chooseComponent,dif_pos h] using (component_exists T S h).choose_spec

private theorem anchored_sum {n} (hn : 3≤n) (T : Tri n) (U : Finset (Diag n)) (sub : U⊆T.val) (x : Diag n) :
    (∑S∈U.powerset.filter (fun S=>x∈S),activity T S)=
      ∑C∈anchored T U x,activity T C*partition T (U\closedN T C) := by
  classical
  simp only [partition,mul_sum]
  rw [sum_sigma']
  let go (S : Finset (Diag n)) : Σ_:Finset (Diag n),Finset (Diag n) :=
    ⟨chooseComponent T S x,S\chooseComponent T S x⟩
  let back (p : Σ_:Finset (Diag n),Finset (Diag n)) := p.1∪p.2
  refine Finset.sum_bij' (fun S _=>go S) (fun p _=>back p) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨su,xs⟩:=mem_filter.mp hS
    have c:=chosen T S xs
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (c.1.trans (mem_powerset.mp su)),c.2.1,c.2.2.1⟩,
      mem_powerset.mpr (remainder_subset c (mem_powerset.mp su))⟩
  · rintro ⟨C,B⟩ h
    obtain ⟨hc,hb⟩:=mem_sigma.mp h
    obtain ⟨cu,xc,_⟩:=mem_filter.mp hc
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp cu)
      ((mem_powerset.mp hb).trans sdiff_subset)),mem_union_left B xc⟩
  · intro S hs
    change chooseComponent T S x ∪ S\chooseComponent T S x=S
    rw [union_comm,sdiff_union_of_subset (chosen T S (mem_filter.mp hs).2).1]
  · rintro ⟨C,B⟩ h
    obtain ⟨hc,hb⟩:=mem_sigma.mp h
    obtain ⟨_,xc,con⟩:=mem_filter.mp hc
    obtain ⟨c,rest⟩:=component_union sub xc con (mem_powerset.mp hb)
    have eq:=component_unique (chosen T (C∪B) (mem_union_left B xc)) c
    change (⟨chooseComponent T (C∪B) x,(C∪B)\chooseComponent T (C∪B) x⟩ : Σ_:Finset (Diag n),Finset (Diag n))=⟨C,B⟩
    rw [eq,rest]
  · intro S hs
    have c:=chosen T S (mem_filter.mp hs).2
    have eq : chooseComponent T S x ∪ S\chooseComponent T S x=S := (union_comm ..).trans (sdiff_union_of_subset c.1)
    change activity T S=activity T (chooseComponent T S x)*activity T (S\chooseComponent T S x)
    have both : chooseComponent T S x ∪ S\chooseComponent T S x⊆T.val := by
      rw [eq]; exact (mem_powerset.mp (mem_filter.mp hs).1).trans sub
    exact (congrArg (activity T) eq.symm).trans (activity_union hn T _ _ both
      disjoint_sdiff_self_right c.2.2.2)

theorem partition_delete {n} (hn : 3≤n) (T : Tri n) (U : Finset (Diag n)) (sub : U⊆T.val) (x : Diag n) :
    partition T U=partition T (U.erase x)+
      ∑C∈anchored T U x,activity T C*partition T (U\closedN T C) := by
  classical
  have rest : U.powerset.filter (fun S=>x∉S)=(U.erase x).powerset := by
    ext S
    simp only [mem_filter,mem_powerset]
    exact ⟨fun ⟨su,nx⟩ a ha=>mem_erase.mpr ⟨fun ax=>nx (ax ▸ ha),su ha⟩,
      fun h=>⟨h.trans (erase_subset ..),fun xs=>notMem_erase _ _ (h xs)⟩⟩
  rw [←anchored_sum hn T U sub x,add_comm,partition,partition,←rest,
    sum_filter_add_sum_filter_not U.powerset (fun S=>x∈S) (activity T)]

end PolygonPolymer
#print axioms PolygonPolymer.partition_delete
