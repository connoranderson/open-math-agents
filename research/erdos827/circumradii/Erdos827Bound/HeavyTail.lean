import Erdos827Bound.OneHeavy
import Erdos827Bound.Frontier37

/-! A modular correction for the radius multiplicities at each apex of a 37-point set. -/
open Classical Finset EuclideanGeometry Erdos827 LinkWedges CircumradiusColour RectangularCircumradii

namespace ErdosThirtySeven

private def residueLoss (m : ℕ) : ℕ := m%12*(12-m%12)

/-- Each heavy radius contributes once per triangle beyond 12 and once more beyond 24. -/
def tailWeight (m : ℕ) : ℕ := (m-12)+(m-24)

private theorem residue_add (x y : ℕ) : residueLoss (x+y) ≤ residueLoss x+residueLoss y := by
  unfold residueLoss
  rw [Nat.add_mod]
  have hx := Nat.mod_lt x (by decide : 0<12)
  have hy := Nat.mod_lt y (by decide : 0<12)
  generalize x%12=a at *
  generalize y%12=b at *
  interval_cases a <;> interval_cases b <;> decide

private theorem modular_fan {ι : Type*} (V : Finset ι) (m : ι → ℕ) (cap : ∀ i∈V,m i≤36) :
    2*(∑ i∈V,(m i).choose 2)+residueLoss (∑i∈V,m i) ≤
      11*(∑i∈V,m i)+24*(∑i∈V,tailWeight (m i)) := by
  classical
  induction V using Finset.induction_on with
  | empty => simp [residueLoss]
  | @insert x V hn ih =>
    have hx := cap x (mem_insert_self ..)
    have old := ih (fun i hi => cap i (Finset.mem_insert_of_mem hi))
    have add := residue_add (m x) (∑i∈V,m i)
    have exactWeight : 2*(m x).choose 2+residueLoss (m x) = 11*m x+24*tailWeight (m x) := by
      generalize m x=k at *
      interval_cases k <;> decide
    simp only [sum_insert hn]
    omega

/-- The distinct radii attained on triples of the configuration. -/
noncomputable def radii (X : Finset Plane) : Finset ℝ := (X.powersetCard 3).image rad

noncomputable def heavyCount (X : Finset Plane) : ℕ :=
  ∑ a∈X, ((radii X).filter (fun r => 13≤(fanPairs X a r).card)).card

noncomputable def totalTail (X : Finset Plane) : ℕ :=
  ∑ a∈X, ∑ r∈radii X,tailWeight (fanPairs X a r).card

private noncomputable def atApex (X : Finset Plane) (a : Plane) := by
  classical
  exact (samePairs rad X 4 ∪ samePairs rad X 5).filter (fun p => ∀T∈p,a∈T)

private theorem atApex_tail {X : Finset Plane} (size : X.card=37) (gp : InGeneralPosition (X : Set Plane))
    {a : Plane} (ha : a∈X) : 2*(atApex X a).card+36 ≤
      11*630+24*(∑r∈radii X,tailWeight (fanPairs X a r).card) := by
  classical
  let K := radii X
  let V := (X.powersetCard 3).filter (a∈·)
  let G (r : ℝ) := V.filter (fun T => rad T=r)
  have eq (r : ℝ) : G r = ((X.powersetCard 3).filter (fun T => a∈T ∧ rad T=r)) := by
    ext T;simp [G,V,and_assoc]
  have f (r : ℝ) : (fanPairs X a r).card=(G r).card := by rw [eq,fanPairs_card gp ha]
  let F (r : ℝ) := (G r).powersetCard 2
  have incl : atApex X a ⊆ K.biUnion F := by
    intro p hp
    obtain ⟨hP,hA⟩ := mem_filter.mp hp
    obtain ⟨k,hk⟩ : ∃ k, p∈samePairs rad X k := by
      rcases mem_union.mp hP with h|h
      · exact ⟨4,h⟩
      · exact ⟨5,h⟩
    obtain ⟨ht,h2,hm,_⟩ := mem_samePairs.mp hk
    obtain ⟨T,hT⟩ := card_pos.mp (by omega : 0 < #p)
    refine mem_biUnion.mpr ⟨rad T,mem_image_of_mem _ (mem_powersetCard.mpr (ht T hT)),mem_powersetCard.mpr ⟨?_,h2⟩⟩
    intro U hU
    rw [eq]
    exact mem_filter.mpr ⟨mem_powersetCard.mpr (ht U hU),hA U hU,hm U hU T hT⟩
  have count := (card_le_card incl).trans card_biUnion_le
  simp only [F,card_powersetCard] at count
  have mass : (∑r∈K,(G r).card)=630 := by
    change (∑r∈K,(V.filter (fun T => rad T=r)).card)=630
    have im : V.filter (fun T => rad T∈K) = V := by
      apply filter_true_of_mem
      intro T hT
      exact mem_image_of_mem rad (mem_filter.mp hT).1
    rw [sum_card_fiberwise_eq_card_filter,im]
    have eqV : V = (X.powersetCard 3).filter ({a}⊆·) := by ext T;simp [V]
    rw [eqV,card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp),card_singleton,size]
    decide
  have localBound :=  modular_fan K (fun r => (G r).card) (fun r _ => by
    rw [eq]
    have h := Erdos827Bound.fan_count_le (CircumradiusColour.cap gp) ha r
    rwa [size] at h)
  rw [mass] at localBound
  change 2*(∑r∈K,((G r).card).choose 2)+36 ≤ 11*630+24*(∑r∈K,tailWeight (G r).card) at localBound
  simp_rw [f]
  change 2*(atApex X a).card+36 ≤ 11*630+24*(∑r∈K,tailWeight (G r).card)
  omega

theorem tail_fan_budget {X : Finset Plane} (size : X.card=37) (gp : InGeneralPosition (X : Set Plane)) :
    2*(2*(samePairs rad X 4).card+(samePairs rad X 5).card)+1332 ≤ 33*7770+24*totalTail X := by
  classical
  have bounds := sum_le_sum (s:=X) (fun a ha => atApex_tail size gp ha)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,size] at bounds
  have ident := Erdos827Bound.fan_identity rad X
  change (∑a∈X,(atApex X a).card) = _ at ident
  rw [ident] at bounds
  exact bounds

theorem tail_le_heavy {X : Finset Plane} (size : X.card=37) (gp : InGeneralPosition (X : Set Plane)) :
    totalTail X ≤ 36*heavyCount X := by
  classical
  unfold totalTail heavyCount
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  have hcount : ((radii X).filter (fun r => 13≤(fanPairs X a r).card)).card =
      ∑r∈radii X,if 13≤(fanPairs X a r).card then (1:ℕ) else 0 := by simp
  rw [hcount,mul_sum]
  apply sum_le_sum
  intro r _hr
  have cap := Erdos827Bound.fan_count_le (CircumradiusColour.cap gp) ha r
  rw [← fanPairs_card gp ha,size] at cap
  generalize (fanPairs X a r).card=m at *
  change m≤36 at cap
  interval_cases m <;> decide

/-- In a 37-point counterexample the two multiplicity tails contain at least 1673 incidences. -/
theorem tail_of_no_rainbow {X : Finset Plane} (size : X.card=37)
    (gp : InGeneralPosition (X : Set Plane)) (bad : ¬∃ Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) :
    1673 ≤ totalTail X := by
  have h := tail_fan_budget size gp
  by_contra! low
  have b := frontier_of_apex_budget (B:=38800) size gp bad (by omega)
  have c := b.1
  omega

/-- Any 37-point counterexample needs at least 47 distinct heavy apex-radius incidences. -/
theorem heavy_of_no_rainbow {X : Finset Plane} (size : X.card=37)
    (gp : InGeneralPosition (X : Set Plane)) (bad : ¬∃ Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) :
    47 ≤ heavyCount X := by
  have h := tail_of_no_rainbow size gp bad
  have t := tail_le_heavy size gp
  omega

end ErdosThirtySeven
