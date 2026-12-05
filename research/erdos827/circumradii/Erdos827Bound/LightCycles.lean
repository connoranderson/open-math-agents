import Erdos827Bound.SingleDegrees
/-! How many light radius links consist entirely of cycles in a near-minimal
37-point counterexample. An active light link has from 1 through 12 edges;
a closed link has degree zero or two at every other original point. -/
open Classical Finset LinkWedges Erdos827 EuclideanGeometry CircumradiusColour RectangularCircumradii FanStability
namespace ErdosThirtySeven

noncomputable def closedLight (X : Finset Plane) (a : Plane) :=
  (radii X).filter (fun r => 0<(star rad X a r).card ∧ (star rad X a r).card≤12 ∧ (singlesAt rad X a r).card=0)

noncomputable def closedCount (X : Finset Plane) := ∑a∈X,(closedLight X a).card

theorem closed_links {X : Finset Plane} (gp : InGeneralPosition (X:Set Plane)) {a b : Plane}
    (ha : a∈X) (hb : b∈X) (ne : b≠a) {r : ℝ} (hr : r∈closedLight X a) :
    (edgesOn rad X {a,b} r).card=0 ∨ (edgesOn rad X {a,b} r).card=2 := by
  classical
  have top := edge_cap (CircumradiusColour.cap gp) (insert_subset ha (singleton_subset_iff.mpr hb)) (card_pair ne.symm) r
  have empty := (mem_filter.mp hr).2.2.2
  have no : (edgesOn rad X {a,b} r).card≠1 := by
    intro e
    have hit : b∈singlesAt rad X a r := mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hb⟩,e⟩
    have p:=card_pos.mpr (show (singlesAt rad X a r).Nonempty from ⟨b,hit⟩)
    omega
  omega

theorem closed_links_tradeoff {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane)) :
    23310 ≤ 36*heavyCount X+12*closedCount X+12*(666+deficiency X) := by
  classical
  let openAt (a : Plane) := (radii X).filter (fun r=>0<(singlesAt rad X a r).card)
  have cap := CircumradiusColour.cap gp
  have opens (a : Plane) (ha : a∈X) : 2*(openAt a).card ≤ ∑r∈radii X,(singlesAt rad X a r).card := by
    have bound (r : ℝ) (_ : r∈radii X) : 2*(if 0<(singlesAt rad X a r).card then 1 else 0)≤(singlesAt rad X a r).card := by
      have h := even_singles cap ha r
      split_ifs <;> omega
    have total := sum_le_sum bound
    rwa [←mul_sum,sum_boole] at total
  have mass (a : Plane) (ha : a∈X) : 630 ≤ 36*(heavyAt X a).card+12*(closedLight X a).card+12*(openAt a).card := by
    have each (r : ℝ) (_ : r∈radii X) : (star rad X a r).card ≤
        36*(if 13 ≤ (fanPairs X a r).card then 1 else 0)+
        12*(if 0<(star rad X a r).card ∧ (star rad X a r).card≤12 ∧ (singlesAt rad X a r).card=0 then 1 else 0)+
        12*(if 0<(singlesAt rad X a r).card then 1 else 0) := by
      have e : (fanPairs X a r).card=(star rad X a r).card := fanPairs_card gp ha r
      have limit := Erdos827Bound.fan_count_le cap ha r
      rw [sz] at limit
      change (star rad X a r).card≤36 at limit
      split_ifs <;> omega
    have total := sum_le_sum each
    simp only [sum_add_distrib,←mul_sum,sum_boole] at total
    have base := star_mass rad ha
    rw [sz] at base
    change (∑r∈radii X,(star rad X a r).card)=630 at base
    rw [base] at total
    exact total
  have summed := sum_le_sum mass
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,sz,sum_add_distrib,←mul_sum] at summed
  change 37*630≤36*heavyCount X+12*closedCount X+12*(∑a∈X,(openAt a).card) at summed
  have endpoint := sum_le_sum opens
  rw [←mul_sum,all_singles sz gp] at endpoint
  omega

theorem extremal_closed {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) (minimum : heavyCount X=57) :
    1094 ≤ closedCount X ∧ ∃a∈X,30 ≤ (closedLight X a).card := by
  have c := closed_links_tradeoff sz gp
  have d := (extremal_fifty_seven sz gp bad minimum).1
  have bound : 1094 ≤ closedCount X := by omega
  refine ⟨bound,?_⟩
  by_contra! no
  have localBound := sum_le_sum (s:=X) (fun a ha => Nat.le_of_lt_succ (no a ha))
  rw [sum_const_nat (m:=29) (fun _ _=>rfl),sz] at localBound
  change closedCount X≤37*29 at localBound
  omega

end ErdosThirtySeven
