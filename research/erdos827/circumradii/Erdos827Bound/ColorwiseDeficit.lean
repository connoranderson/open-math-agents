import Erdos827Bound.ColorwiseFan
import Erdos827Bound.Quantitative
/-! The global cost of missing triangles in the shared full colors. -/
open Finset LinkWedges Erdos827Bound
namespace FanStability
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]
private noncomputable def atApex (c : Finset α → κ) (X : Finset α) (a : α) := by
  classical
  exact (samePairs c X 4 ∪ samePairs c X 5).filter (fun p => ∀ T∈p,a∈T)

private theorem atApex_count {c : Finset α → κ} {X : Finset α} (a : α) : #(atApex c X a) ≤ fanSum c X a := by
  classical
  let K := (X.powersetCard 3).image c
  let F (k : κ) := (star c X a k).powersetCard 2
  have incl : atApex c X a ⊆ K.biUnion F := by
    intro p hp
    obtain ⟨hP,hA⟩ := mem_filter.mp hp
    obtain ⟨k,hk⟩ : ∃ k, p∈samePairs c X k := by
      rcases mem_union.mp hP with h|h
      · exact ⟨4,h⟩
      · exact ⟨5,h⟩
    obtain ⟨ht,h2,hm,_⟩ := mem_samePairs.mp hk
    obtain ⟨T,hT⟩ := card_pos.mp (by omega : 0 < #p)
    exact mem_biUnion.mpr ⟨c T,mem_image_of_mem _ (mem_powersetCard.mpr (ht T hT)),
      mem_powersetCard.mpr ⟨fun U hU => mem_filter.mpr ⟨mem_powersetCard.mpr (ht U hU),
        hA U hU,hm U hU T hT⟩,h2⟩⟩
  have halt := (card_le_card incl).trans card_biUnion_le
  simp only [F,card_powersetCard] at halt
  exact halt


private theorem missing_full {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) (sz : X.card=59) (k : κ) :
    2 ≤ ∑a∈X,(58-(star c X a k).card) := by
  classical
  have corr (a : α) (ha : a∈X) : (58-(star c X a k).card)+(star c X a k).card=58 := by
    have h := fan_count_le cap ha k
    change (star c X a k).card ≤ X.card-1 at h
    rw [sz] at h
    omega
  have h := sum_congr rfl corr
  rw [sum_add_distrib,color_star_sum,sum_const_nat (m:=58) (fun _ _ => rfl),sz] at h
  have upper := triangle_cap cap sz k
  omega

theorem colorwise_deficit {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) (sz : X.card=59) :
    (∑a∈X,fanSum c X a)+1064 ≤ 2754710 := by
  classical
  let D := X.filter (fun a => fanSum c X a ≤ 46662)
  by_cases many : 39 ≤ D.card
  · have loc (a : α) (ha : a∈X) : fanSum c X a+28*(if fanSum c X a ≤ 46662 then 1 else 0) ≤ 46690 := by
      split_ifs with low
      · omega
      · simpa using fanSum_le cap sz ha
    have h := sum_le_sum (s:=X) loc
    simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,sz,sum_boole] at h
    change (∑a∈X,fanSum c X a)+28*D.card ≤ 59*46690 at h
    omega
  obtain ⟨B,db,bX,b38⟩ := exists_subsuperset_card_eq (s:=D) (t:=X) (filter_subset _ _)
    (by omega : D.card ≤ 38) (by omega : 38 ≤ X.card)
  have norm (g : α) (hg : g∈X) (gb : g∉B) : Nonempty (LinkProfile c X g) :=
    profile_exists cap sz hg (by by_contra! low;exact gb (db (mem_filter.mpr ⟨hg,by omega⟩)))
  obtain ⟨A,ak,a28,r,hr,nr,control⟩ := control38 cap sz bX b38 norm
  let d (a : α) (k : κ) := 58-(star c X a k).card
  have localLoss (a : α) (ha : a∈X) :
      2*fanSum c X a+(∑k∈A,missingCost (d a k)) ≤ 2*46690 := by
    obtain ⟨keep,halfLow,partialBound,outside⟩ := control a ha
    apply colorwise_fan (colors c X) A ak a28 r hr nr (fun k => (star c X a k).card) _ _ keep halfLow partialBound outside
    · rw [star_mass c ha,sz];decide
    · intro k _
      have h := fan_count_le cap ha k
      rwa [sz] at h
  have swap : (∑a∈X,∑k∈A,missingCost (d a k))=∑k∈A,∑a∈X,missingCost (d a k) := sum_comm
  have cost (k : κ) (hk : k∈A) : 76 ≤ ∑a∈X,missingCost (d a k) := by
    apply cost_per_color X (fun a => d a k) _ (missing_full cap sz k)
    intro a ha
    have h := (control a ha).1 k hk
    change 58-(star c X a k).card ≤ 37
    omega
  have total := sum_le_sum cost
  rw [sum_const_nat (m:=76) (fun _ _ => rfl),a28,← swap] at total
  have h := sum_le_sum (s:=X) localLoss
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,sz] at h
  omega

theorem colorwise_fan_budget {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) (sz : X.card=59) :
    2*(samePairs c X 4).card+(samePairs c X 5).card ≤ 2753646 := by
  have h := colorwise_deficit cap sz
  have upper := sum_le_sum (s:=X) (fun a _ => atApex_count (c:=c) (X:=X) a)
  have incidence := fan_identity c X
  change (∑a∈X,(atApex c X a).card)=_ at incidence
  omega
end FanStability
