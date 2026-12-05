import Erdos827Bound.ConflictCover
import Erdos827Bound.FanBudget

/-! An uncovered singleton collision lives on the ground set obtained by deleting
every poor extension of its marked triangle. -/
open Finset LinkWedges
namespace Erdos827Bound

variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

private def excluded (X : Finset α) (F : Finset (Finset α)) (T : Finset α) :=
  (X \ T).filter fun x => insert x T ∈ F

private theorem card_excluded {X : Finset α} {F : Finset (Finset α)}
    (hF : F ⊆ X.powersetCard 4) {T : Finset α} (hT : T ∈ X.powersetCard 3) :
    #(excluded X F T)=#(F.filter (T ⊆ ·)) := by
  classical
  have img : (excluded X F T).image (fun x => insert x T) = F.filter (T ⊆ ·) := by
    ext Q
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2,subset_insert _ _⟩
    · intro h
      obtain ⟨hQ,sub⟩ := mem_filter.mp h
      obtain ⟨hx,h4⟩ := mem_powersetCard.mp (hF hQ)
      have h1 : #(Q \ T)=1 := by
        rw [card_sdiff_of_subset sub,h4,(mem_powersetCard.mp hT).2]
      obtain ⟨x,eq⟩ := card_eq_one.mp h1
      have hmem := mem_sdiff.mp (show x∈Q \ T from eq ▸ mem_singleton_self x)
      have e : insert x T=Q := by rw [insert_eq,←eq,sdiff_union_of_subset sub]
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx hmem.1,hmem.2⟩,e ▸ hQ⟩,e⟩
  rw [←img]
  apply Eq.symm
  apply card_image_of_injOn
  intro x hx y hy eq
  have outside := (mem_sdiff.mp (mem_filter.mp hx).1).2
  change insert x T = insert y T at eq
  have hxy : x∈insert y T := by rw [←eq];exact mem_insert_self x T
  exact (mem_insert.mp hxy).resolve_right outside

private theorem cap_on_subset {c : Finset α → κ} {X Y : Finset α} (cap : PairCap c X)
    (sub : Y⊆X) : PairCap c Y := by
  intro Q hQ q k
  apply le_trans (card_le_card ?_) (cap Q (hQ.trans sub) q k)
  intro x hx
  obtain ⟨h,hc⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨sub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩,hc⟩

private theorem uncovered_at {X : Finset α} {c : Finset α → κ} (cap : PairCap c X)
    {T : Finset α} (hT : T ∈ X.powersetCard 3) :
    #(((samePairs c X 5) \ covered c X).filter (T ∈ ·))+
        3*#((poor4 c X).filter (T ⊆ ·)) ≤ 3*(#X-3) := by
  classical
  let B := excluded X (poor4 c X) T
  let Y := X \ B
  have bx : B⊆X := fun x hx => (mem_sdiff.mp (mem_filter.mp hx).1).1
  have ty : T⊆Y := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_powersetCard.mp hT).1 hx,fun hb =>
      (mem_sdiff.mp (mem_filter.mp hb).1).2 hx⟩
  have bcard := card_excluded (poor4_subset (X:=X) (c:=c)) hT
  change #B=_ at bcard
  let A := (Y.powersetCard 3).filter (fun U => #(T ∩ U)=1 ∧ c U=c T)
  have bound := card_vertex_sharing_le (cap_on_subset cap (sdiff_subset : Y⊆X)) ty (mem_powersetCard.mp hT).2
  change #A ≤ 3*(#Y-3) at bound
  have subset : ((samePairs c X 5 \ covered c X).filter (T ∈ ·)) ⊆
      A.image (fun U => ({T,U} : Finset (Finset α))) := by
    intro p hp
    obtain ⟨hs,ht⟩ := mem_filter.mp hp
    obtain ⟨hs,hout⟩ := mem_sdiff.mp hs
    obtain ⟨tri,h2,mono,supp⟩ := mem_samePairs.mp hs
    have hone : #(p.erase T)=1 := by rw [card_erase_of_mem ht,h2]
    obtain ⟨U,hu⟩ := card_eq_one.mp hone
    have hum := mem_erase.mp (show U∈p.erase T from hu ▸ mem_singleton_self U)
    have eq : p={T,U} := by rw [←hu,insert_erase ht]
    have hU := tri U hum.2
    have hY : U⊆Y := by
      intro x hx
      refine mem_sdiff.mpr ⟨hU.1 hx,fun hb => hout ?_⟩
      apply mem_filter.mpr
      refine ⟨hs,insert x T,(mem_filter.mp hb).2,?_⟩
      exact insert_subset (subset_support hum.2 hx) (subset_support ht)
    have both : #(T ∪ U)=5 := by simpa [eq,support] using supp
    have sum := card_union_add_card_inter T U
    have deg := (mem_powersetCard.mp hT).2
    exact mem_image.mpr ⟨U,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hY,hU.2⟩,by omega,mono U hum.2 T ht⟩,eq.symm⟩
  have po := (card_le_card subset).trans card_image_le
  have bycard : #Y=#X-#B := card_sdiff_of_subset bx
  have ht3 := (mem_powersetCard.mp hT).2
  have h3 := card_le_card ty
  have hB := card_le_card bx
  omega

/-- Only triangles whose two new vertices avoid every poor extension of T can
represent a singleton collision in a five-set outside the poor-four shadow. -/
theorem uncovered_charge {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) :
    2*#(samePairs c X 5 \ covered c X)+12*#(poor4 c X) ≤ 3*(#X-3)*#(X.powersetCard 3) := by
  classical
  let Tr:=X.powersetCard 3
  let F:=poor4 c X
  let P:=samePairs c X 5 \ covered c X
  have trP : (∑T∈Tr,#(P.filter (T∈·)))=#P*2 := by
    change (∑T∈Tr,#(P.bipartiteAbove (fun T p => T∈p) T)) = _
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=Tr) (t:=P) (fun T p => T∈p)]
    apply sum_const_nat
    intro p hp
    obtain ⟨tri,two,_,_⟩:=mem_samePairs.mp (mem_sdiff.mp hp).1
    have eq : Tr.bipartiteBelow (fun T p => T∈p) p=p := by
      ext T
      exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨mem_powersetCard.mpr (tri T h),h⟩⟩
    rw [eq,two]
  have trF : (∑T∈Tr,#(F.filter (T⊆·)))=#F*4 := by
    change (∑T∈Tr,#(F.bipartiteAbove (fun T Q => T⊆Q) T)) = _
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=Tr) (t:=F) (fun T Q => T⊆Q)]
    apply sum_const_nat
    intro Q hQ
    obtain ⟨hx,h4⟩:=mem_powersetCard.mp (poor4_subset (c:=c) hQ)
    have eq : Tr.bipartiteBelow (fun T Q => T⊆Q) Q=Q.powersetCard 3 := by
      ext T
      simp only [Tr,bipartiteBelow,mem_filter,mem_powersetCard]
      exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨h.1.trans hx,h.2⟩,h.1⟩⟩
    rw [eq,card_powersetCard,h4]
    decide
  have total := sum_le_sum (s:=Tr) (fun T hT=>uncovered_at cap hT)
  change (∑T∈Tr,(#(P.filter (T∈·))+3*#(F.filter (T⊆·)))) ≤ _ at total
  rw [sum_add_distrib,←mul_sum,trP,trF] at total
  simp only [sum_const,nsmul_eq_mul] at total
  change 2*#P+12*#F≤3*(#X-3)*#Tr
  nlinarith only [total]

end Erdos827Bound
#print axioms Erdos827Bound.uncovered_charge
