import PolymerQuotient
open Classical Finset OMA.S_mo_511219 AssocFar AssocCuts
noncomputable section
namespace PolygonPolymer.Bernoulli

private noncomputable def chooseComponent {n} (T : Tri n) (S : Finset (Diag n)) (x : Diag n) : Finset (Diag n) :=
  if h : x∈S then (component_exists T S h).choose else ∅

private theorem chosen {n} (T : Tri n) (S) {x} (h : x∈S) :
    componentOf T S x (chooseComponent T S x) := by
  simpa only [chooseComponent,dif_pos h] using (component_exists T S h).choose_spec

theorem anchored_reindex {n} (T : Tri n) (U : Finset (Diag n)) (sub : U⊆T.val) (x : Diag n)
    (f : Finset (Diag n)→ℝ) : (∑S∈U.powerset.filter (fun S=>x∈S),f S) =
      ∑C∈anchored T U x,∑R∈(U\closedN T C).powerset, f (C∪R) := by
  classical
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
    exact congrArg f eq.symm

abbrev p : ℝ := 1/10
abbrev q : ℝ := 9/10
abbrev sharpRadius : ℝ := 1/56

def exteriorCount {n} (T : Tri n) (U C : Finset (Diag n)) : ℕ :=
  U.card - (C.card+(U\closedN T C).card)

def probability {n} (T : Tri n) (U C : Finset (Diag n)) : ℝ :=
  p^(C.card-1)*q^(exteriorCount T U C)

private theorem bernoulli_all {α : Type*} (V : Finset α) :
    (∑R∈V.powerset,p^R.card*q^(V.card-R.card))=1 := by
  rw [sum_pow_mul_eq_add_pow,show p+q=1 by norm_num,one_pow]

private theorem bernoulli_root {α : Type*} [DecidableEq α] (U : Finset α) (x : α) (xu : x∈U) :
    (∑S∈U.powerset.filter (fun S=>x∈S),p^(S.card-1)*q^(U.card-S.card))=1 := by
  classical
  rw [←bernoulli_all (U.erase x)]
  refine sum_bij' (fun S _=>S.erase x) (fun R _=>insert x R) ?_ ?_ ?_ ?_ ?_
  · intro S hs
    exact mem_powerset.mpr (erase_subset_erase _ (mem_powerset.mp (mem_filter.mp hs).1))
  · intro R hr
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset xu ((mem_powerset.mp hr).trans (erase_subset ..))),mem_insert_self ..⟩
  · intro S hs;exact insert_erase (mem_filter.mp hs).2
  · intro R hr;exact erase_insert (fun h=>notMem_erase _ _ (mem_powerset.mp hr h))
  · intro S hs
    obtain ⟨su,xs⟩:=mem_filter.mp hs
    have le:=card_le_card (mem_powerset.mp su)
    have pos:=card_pos.mpr (show S.Nonempty from ⟨x,xs⟩)
    rw [card_erase_of_mem xs,card_erase_of_mem xu,show U.card-1-(S.card-1)=U.card-S.card by omega]

theorem total {n} (T : Tri n) (U : Finset (Diag n)) (sub : U⊆T.val) (x : Diag n) (xu : x∈U) :
    ∑C∈anchored T U x,probability T U C=1 := by
  classical
  rw [←bernoulli_root U x xu,anchored_reindex T U sub x]
  apply sum_congr rfl
  intro C hc
  obtain ⟨cu,xc,_⟩:=mem_filter.mp hc
  have cs:=mem_powerset.mp cu
  let W:=U\closedN T C
  have dis : Disjoint C W:=disjoint_left.mpr (fun a ac aw=>(mem_sdiff.mp aw).2 (mem_union_left _ ac))
  have joined : C∪W⊆U:=union_subset cs sdiff_subset
  have fit:=card_le_card joined
  rw [card_union_of_disjoint dis] at fit
  have pos:=card_pos.mpr (show C.Nonempty from ⟨x,xc⟩)
  change probability T U C=∑R∈W.powerset,p^((C∪R).card-1)*q^(U.card-(C∪R).card)
  calc
    _ = probability T U C*(∑R∈W.powerset,p^R.card*q^(W.card-R.card)) := by rw [bernoulli_all,mul_one]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro R hr
      have rs:=mem_powerset.mp hr
      have rle:=card_le_card rs
      rw [card_union_of_disjoint (dis.mono_right rs)]
      change p^(C.card-1)*q^(U.card-(C.card+W.card))*(p^R.card*q^(W.card-R.card))=_
      rw [show C.card+R.card-1=C.card-1+R.card by omega,
        show U.card-(C.card+R.card)=U.card-(C.card+W.card)+(W.card-R.card) by omega,pow_add,pow_add]
      ring

theorem exterior_le {n} (T : Tri n) (U C : Finset (Diag n)) (sub : C⊆T.val) {x} (xc : x∈C)
    (xu : x∈U) (con : linked T C) : exteriorCount T U C≤2*C.card+2 := by
  obtain ⟨inc,loss⟩:=neighborhood_loss T U C sub xc con
  rw [card_sdiff_of_subset inc,card_erase_of_mem xu] at loss
  unfold exteriorCount
  omega

end PolygonPolymer.Bernoulli
#print axioms PolygonPolymer.Bernoulli.total
