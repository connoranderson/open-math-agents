import PolymerGrowth
open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar PolygonPolymer
namespace PolygonShell.ClusterSizes
noncomputable section

private theorem linked_single {n} (T:Tri n) (x:Diag n) : linked T {x} := by
  obtain ⟨C,sub,xc,con,_⟩:=component_exists T {x} (mem_singleton_self x)
  exact Subset.antisymm sub (singleton_subset_iff.mpr xc) ▸ con

private theorem linked_grow {n} (T:Tri n) {A:Finset (Diag n)} (con:linked T A) {a b} (aA:a∈A)
    (cross:Crosses (replacement T a) (replacement T b)) : linked T (insert b A) := by
  obtain ⟨C,hC⟩:=component_exists T (insert b A) (mem_insert_of_mem aA)
  have all:=component_contains hC (subset_insert b A) aA con
  have bC:b∈C:=by
    by_contra bn
    exact hC.2.2.2 a (all aA) b (mem_sdiff.mpr ⟨mem_insert_self ..,bn⟩) cross
  exact Subset.antisymm hC.1 (insert_subset bC all) ▸ hC.2.2.1

private theorem removable {n} (T:Tri n) {C:Finset (Diag n)} (con:linked T C) {x} (xc:x∈C)
    (size : 2≤C.card) : ∃y∈C,y≠x ∧ linked T (C.erase y) := by
  have result:=grow_connected T con xc
    (fun A=>linked T A ∧ (2≤A.card → ∃y∈A,y≠x ∧ linked T (A.erase y)))
    (show linked T {x} ∧ _ from ⟨linked_single T x,by simp⟩) (fun A _ xa ih a aa b hb cr=>by
      have fresh:=(mem_sdiff.mp hb).2
      exact ⟨linked_grow T ih.1 aa cr,fun _=>⟨b,mem_insert_self ..,fun eq=>fresh (eq ▸ xa),
        by rw [erase_insert fresh];exact ih.1⟩⟩)
  exact result.2 size

def family {n} (T:Tri n) (r:ℕ) := (T.val.powersetCard r).filter (linked T)

theorem step {n} (T:Tri n) (k:ℕ) (pos:1≤k) :
    (family T (k+1)).card ≤ (k+1)*(family T k).card := by
  classical
  let L:=family T (k+1)
  let R:=family T k
  let rel (A B:Finset (Diag n)):=B⊆A
  have lower (A) (left:A∈L) : 2≤(R.bipartiteAbove rel A).card := by
    obtain ⟨ac,con⟩:=mem_filter.mp left
    obtain ⟨at',sz⟩:=mem_powersetCard.mp ac
    obtain ⟨x,xa⟩:=con.1
    obtain ⟨y,ya,_,cy⟩:=removable T con xa (by omega)
    obtain ⟨z,za,zy,cz⟩:=removable T con ya (by omega)
    have row (u) (ua:u∈A) (c:linked T (A.erase u)) : A.erase u ∈R.bipartiteAbove rel A :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset u A).trans at',
        by rw [card_erase_of_mem ua];omega⟩,c⟩,erase_subset ..⟩
    have ne:A.erase y≠A.erase z:=by
      intro eq
      exact (notMem_erase y A) (eq ▸ (mem_erase.mpr ⟨zy.symm,ya⟩))
    have inc: {A.erase y,A.erase z}⊆R.bipartiteAbove rel A:=by
      intro B hb
      rcases mem_insert.mp hb with rfl|h
      · exact row y ya cy
      · exact mem_singleton.mp h ▸ row z za cz
    simpa only [card_insert_of_notMem (show A.erase y∉{A.erase z} by simpa),card_singleton] using card_le_card inc
  have upper (B) (right:B∈R) : (L.bipartiteBelow rel B).card≤2*k+2 := by
    obtain ⟨bc,con⟩:=mem_filter.mp right
    obtain ⟨bt,sz⟩:=mem_powersetCard.mp bc
    let D:=closedN T B\B
    have inc : L.bipartiteBelow rel B ⊆ D.image (fun x=>insert x B) := by
      intro A ha
      obtain ⟨a,ba⟩:=mem_filter.mp ha
      change B⊆A at ba
      obtain ⟨ac,ca⟩:=mem_filter.mp a
      obtain ⟨at',sc⟩:=mem_powersetCard.mp ac
      have diff:(A\B).card=1:=by rw [card_sdiff_of_subset ba,sc,sz];omega
      obtain ⟨x,one⟩:=card_eq_one.mp diff
      have xa : x∈A\B:=one ▸ mem_singleton_self x
      have all:B∪(A\B)=A:=(union_comm ..).trans (sdiff_union_of_subset ba)
      obtain ⟨b,bb,y,yy,cr⟩:=ca.2 B (A\B) all disjoint_sdiff_self_right con.1 ⟨x,xa⟩
      have yx : y=x:=mem_singleton.mp (one ▸ yy)
      subst y
      have near:x∈closedN T B:=mem_union_right _ (mem_filter.mpr ⟨at' (mem_sdiff.mp xa).1,b,bb,cr⟩)
      exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨near,(mem_sdiff.mp xa).2⟩,by simpa [one] using all⟩
    have close:=closedN_card T B bt con
    have sub:B⊆closedN T B:=subset_union_left
    have dn : D.card≤2*k+2:=by dsimp only [D];rw [card_sdiff_of_subset sub];omega
    exact (card_le_card inc).trans (card_image_le.trans dn)
  have count:=Finset.card_mul_le_card_mul rel lower upper
  change L.card*2≤R.card*(2*k+2) at count
  change L.card≤(k+1)*R.card
  nlinarith only [count]

theorem total {n} (T:Tri n) (k:ℕ) (pos:1≤k) : (family T k).card≤T.val.card*k.factorial := by
  induction k with
  | zero=>omega
  | succ k ih=>
    by_cases z:k=0
    · subst k
      have h:=card_le_card (filter_subset (linked T) (T.val.powersetCard 1))
      simpa [family,card_powersetCard] using h
    have prior:=ih (by omega)
    have s:=step T k (by omega)
    rw [Nat.factorial_succ]
    exact s.trans (by simpa [mul_left_comm,mul_assoc] using Nat.mul_le_mul_left (k+1) prior)

end
end PolygonShell.ClusterSizes
#print axioms PolygonShell.ClusterSizes.total
