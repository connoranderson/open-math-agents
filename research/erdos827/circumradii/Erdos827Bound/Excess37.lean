import Erdos827Bound.FanSharp
import Erdos827Bound.Shadow37

/-! Count the ordered incidences appearing in the official low-excess 37-point reductions. -/
open Finset LinkWedges
namespace Erdos827Bound
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

/-- The official fan excess with triangle equality expressed as equality of colors. -/
def apexExcess (c : Finset α → κ) (X : Finset α) :=
  ∑ a∈X, ∑ T∈(X.powersetCard 3).filter (a∈·),
    (((X.powersetCard 3).filter (fun U => a∈U ∧ c T=c U)).card-12)

private noncomputable def bothAt (c : Finset α → κ) (X : Finset α) (a : α) := by
  classical
  exact (samePairs c X 4 ∪ samePairs c X 5).filter (fun p => ∀ T∈p,a∈T)

private theorem localInc {c : Finset α → κ} {X : Finset α} (a : α) :
    2*(bothAt c X a).card ≤ (∑ T∈(X.powersetCard 3).filter (a∈·),
      (((X.powersetCard 3).filter (fun U => a∈U ∧ c T=c U)).card-12)) +
        11*((X.powersetCard 3).filter (a∈·)).card := by
  classical
  let P := bothAt c X a
  let V := (X.powersetCard 3).filter (a∈·)
  let G (T : Finset α) := (X.powersetCard 3).filter (fun U => a∈U ∧ c T=c U)
  have pair {p} (hp : p∈P) : ∃ k, p∈samePairs c X k := by
    rcases mem_union.mp (mem_filter.mp hp).1 with h|h
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
  have deg (p : Finset (Finset α)) (hp : p∈P) : (V.filter (·∈p)).card=2 := by
    obtain ⟨k,hk⟩ := pair hp
    have hh := mem_samePairs.mp hk
    have e : V.filter (·∈p) = p := by
      ext T
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_powersetCard.mpr (hh.1 T h),(mem_filter.mp hp).2 T h⟩,h⟩⟩
    rw [e,hh.2.1]
  have swap : 2*P.card = ∑ T∈V,(P.filter (T∈·)).card := by
    calc _ = ∑ p∈P,(V.filter (·∈p)).card := by rw [sum_const_nat deg,Nat.mul_comm]
         _ = _ := by
           simp_rw [card_eq_sum_ones,sum_filter]
           exact sum_comm
  have fiber (T : Finset α) (ht : T∈V) : (P.filter (T∈·)).card≤(G T).card-12+11 := by
    have tg : T∈G T := mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2,rfl⟩
    have sub : P.filter (T∈·) ⊆ ((G T).erase T).image (fun U => ({T,U} : Finset (Finset α))) := by
      intro p hp
      obtain ⟨hP,htp⟩ := mem_filter.mp hp
      obtain ⟨k,hk⟩ := pair hP
      obtain ⟨htr,h2,hm,hs⟩ := mem_samePairs.mp hk
      have h1 : (p.erase T).card=1 := by rw [card_erase_of_mem htp,h2]
      obtain ⟨U,eu⟩ := card_eq_one.mp h1
      have hu : U∈p.erase T := eu ▸ mem_singleton_self U
      have up := (mem_erase.mp hu).2
      have eq : p={T,U} := by rw [← eu,insert_erase htp]
      exact mem_image.mpr ⟨U,mem_erase.mpr ⟨(mem_erase.mp hu).1,mem_filter.mpr
        ⟨mem_powersetCard.mpr (htr U up),(mem_filter.mp hP).2 U up,hm T htp U up⟩⟩,eq.symm⟩
    have h := (card_le_card sub).trans card_image_le
    rw [card_erase_of_mem tg] at h
    omega
  change 2*P.card ≤ (∑ T∈V,((G T).card-12))+11*V.card
  rw [swap]
  calc _ ≤ ∑ T∈V,((G T).card-12+11) := sum_le_sum fiber
       _ = _ := by simp [sum_add_distrib,Nat.mul_comm V.card 11]

/-- Twice the ordered-apex collision budget is at most the official excess plus 33 per triangle. -/
theorem excess_fan37 {X : Finset α} (c : Finset α → κ) (hX : X.card=37) :
    2*(2*(samePairs c X 4).card+(samePairs c X 5).card) ≤ apexExcess c X + 33*7770 := by
  classical
  have fi := fan_identity c X
  change (∑a∈X,(bothAt c X a).card) = _ at fi
  have h := sum_le_sum (s:=X) (fun a _ => localInc (c:=c) (X:=X) a)
  rw [← mul_sum,sum_add_distrib,← mul_sum,fi] at h
  have m (a : α) (ha : a∈X) : ((X.powersetCard 3).filter (a∈·)).card=630 := by
    have eq : (X.powersetCard 3).filter (a∈·) = (X.powersetCard 3).filter ({a}⊆·) := by ext T;simp
    rw [eq,card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp),
      card_singleton,hX]
    rfl
  rw [sum_const_nat m,hX] at h
  exact h

/-- An apex cap of sixteen yields the scalar contradiction with a margin of more than 654 five-sets. -/
theorem low_excess37 {X : Finset α} {c : Finset α → κ} (cap : PairCap c X)
    (hX : X.card=37) (ex : apexExcess c X ≤ 31968)
    (wedge : 20*(samePairs c X 4).card ≤ 5*(covered c X).card+
      172*((samePairs c X 4).card-(poor4 c X).card)+15*(X.powersetCard 3).card) :
    ∃ Y⊆X,Y.card=5 ∧ ∀ T⊆Y, ∀ U⊆Y,T.card=3 → U.card=3 → c T=c U → T=U := by
  classical
  by_contra! bad
  have cover := no_rainbow_coverage bad
  have shadow := shadow37 hX (poor4_subset (c:=c))
  have fan := excess_fan37 c hX
  have edge := edge_parity cap
  have D : (poor4 c X).card ≤ (samePairs c X 4).card := card_image_le
  have h3 : (X.powersetCard 3).card=7770 := by rw [card_powersetCard,hX];rfl
  have h5 : (X.powersetCard 5).card=435897 := by rw [card_powersetCard,hX];rfl
  rw [h5] at cover
  rw [h3] at shadow wedge
  rw [card_powersetCard,hX] at edge
  change _≤11322 at edge
  omega

end Erdos827Bound
