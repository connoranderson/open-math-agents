import Erdos827Bound.ThirteenFrontier

/-! Quantify the exceptional radius stars whose size is not a multiple of twelve. -/
open Classical Finset Erdos827 LinkWedges EuclideanGeometry CircumradiusColour RectangularCircumradii FanStability
namespace ErdosThirtySeven
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

private def dist12 (m : ℕ) := min (m % 12) (12-m%12)

private theorem dist_add (a b : ℕ) : dist12 (a+b)≤dist12 a+dist12 b := by
  unfold dist12
  rw [Nat.add_mod]
  have ha := Nat.mod_lt a (by decide : 0<12)
  have hb := Nat.mod_lt b (by decide : 0<12)
  generalize a%12=x at *
  generalize b%12=y at *
  interval_cases x <;> interval_cases y <;> decide

private theorem modular_count {ι : Type*} (V : Finset ι) (m : ι→ℕ) (cap : ∀r∈V,m r≤36) :
    2*(∑r∈V,(m r).choose 2)+6*(∑r∈V,if m r%12≠0 then 1 else 0)+5*dist12 (∑r∈V,m r) ≤
      11*(∑r∈V,m r)+24*(∑r∈V,tailWeight (m r)) := by
  classical
  induction V using Finset.induction_on with
  | empty => simp [dist12]
  | @insert r V nr ih =>
    have limit := cap r (mem_insert_self ..)
    have old := ih (fun i hi=>cap i (mem_insert_of_mem hi))
    have triangle := dist_add (m r) (∑i∈V,m i)
    have each : 2*(m r).choose 2+6*(if m r%12≠0 then 1 else 0)+5*dist12 (m r) ≤
        11*m r+24*tailWeight (m r) := by
      generalize m r=v at *
      interval_cases v <;> decide
    simp only [sum_insert nr]
    omega

noncomputable def irregularAt (X : Finset Plane) (a : Plane) :=
  (radii X).filter (fun r=>(star rad X a r).card%12≠0)

noncomputable def irregularCount (X : Finset Plane) := ∑a∈X,(irregularAt X a).card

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


theorem irregular_fan {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane)) :
    2*(2*(samePairs rad X 4).card+(samePairs rad X 5).card)+1110+6*irregularCount X ≤
      33*7770+24*totalTail X := by
  classical
  have loc (a : Plane) (ha : a∈X) : 2*fanSum rad X a+30+6*(irregularAt X a).card ≤
      11*630+24*(∑r∈radii X,tailWeight (fanPairs X a r).card) := by
    let m (r : ℝ) := (star rad X a r).card
    have mass := star_mass rad ha
    rw [sz] at mass
    change (∑r∈radii X,m r)=630 at mass
    have lim (r : ℝ) (_ : r∈radii X) : m r≤36 := by
      have p := Erdos827Bound.fan_count_le (CircumradiusColour.cap gp) ha r
      rw [sz] at p
      exact p
    have raw := modular_count (radii X) m lim
    rw [mass,sum_boole] at raw
    have dx : 5*dist12 630=30 := rfl
    rw [dx] at raw
    have same : ∀r,(fanPairs X a r).card=m r := fun r=>fanPairs_card gp ha r
    simp_rw [same]
    change 2*fanSum rad X a+6*(irregularAt X a).card+30≤_ at raw
    omega
  have inc := sum_le_sum (s:=X) (fun a _=>atApex_count (c:=rad) (X:=X) a)
  have ident := Erdos827Bound.fan_identity rad X
  change (∑a∈X,(atApex rad X a).card)=_ at ident
  rw [ident] at inc
  have summed := sum_le_sum loc
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,sz] at summed
  change 2*(∑a∈X,fanSum rad X a)+37*30+6*irregularCount X≤37*(11*630)+24*totalTail X at summed
  omega

theorem irregular_tradeoff (hyp : ThresholdConicGP.Bound 13) {X : Finset Plane}
    (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) :
    7075362+2647*deficiency X+1698*repeatedQuartets X+870*irregularCount X ≤ 3480*totalTail X := by
  have cap (Q) (hQ : Q∈X.powersetCard 4) : (X.filter (cycleApex rad Q)).card ≤ 8 :=
    ThresholdConicGP.cycleApex_count_of hyp (by decide) gp (fun _ ht h3 => on_rad gp ht h3) hQ bad
  have raw := irregular_fan sz gp
  by_cases lose : 24*totalTail X≤1110+6*irregularCount X
  · have h := budget_thirteen (B:=0) sz gp bad cap (by omega)
    omega
  have h := budget_thirteen (B:=24*totalTail X-(1110+6*irregularCount X)) sz gp bad cap (by omega)
  omega

noncomputable def regularLong (X : Finset Plane) (a : Plane) :=
  longLight X a \ irregularAt X a

theorem regularLong_size {X : Finset Plane} {a : Plane} {r : ℝ} (mem : r∈regularLong X a) :
    (star rad X a r).card=12 := by
  obtain ⟨long,reg⟩ := mem_sdiff.mp mem
  obtain ⟨cl,_⟩:=long_spec long
  obtain ⟨inR,pos,ub,_⟩:=mem_filter.mp cl
  have mod : (star rad X a r).card%12=0 := by
    by_contra neq
    exact reg (mem_filter.mpr ⟨inR,neq⟩)
  omega

theorem extremal_regular_long (hyp : ThresholdConicGP.Bound 13) {X : Finset Plane}
    (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) (minimum : heavyCount X=57) :
    irregularCount X≤75 ∧ 916≤∑a∈X,(regularLong X a).card ∧ ∃a∈X,25≤(regularLong X a).card := by
  classical
  have lower := closed_links_tradeoff sz gp
  have short := short_color_thirteen hyp gp bad
  have budget := irregular_tradeoff hyp sz gp bad
  have t := tail_le_heavy sz gp
  have rep := (extremal_repetition_thirteen hyp sz gp bad minimum).2
  have losses : deficiency X+8*repeatedQuartets X+irregularCount X≤190 := by omega
  have reduce (a : Plane) (_ : a∈X) : (closedLight X a).card≤
      (regularLong X a).card+(irregularAt X a).card+
      ((X.powersetCard 4).biUnion (fun Q=>shortColors X Q a)).card := by
    have a1 : (longLight X a).card≤(regularLong X a).card+(irregularAt X a).card := card_le_card_sdiff_add_card
    have a2 : (closedLight X a).card≤(longLight X a).card+
      ((X.powersetCard 4).biUnion (fun Q=>shortColors X Q a)).card := card_le_card_sdiff_add_card
    omega
  have total := sum_le_sum reduce
  simp only [sum_add_distrib] at total
  change closedCount X≤(∑a∈X,(regularLong X a).card)+irregularCount X+_ at total
  have bound : 916≤∑a∈X,(regularLong X a).card := by omega
  refine ⟨by omega,bound,?_⟩
  by_contra! all
  have small:=sum_le_sum (s:=X) (fun a ha=>Nat.le_of_lt_succ (all a ha))
  rw [sum_const_nat (m:=24) (fun _ _=>rfl),sz] at small
  omega

end ErdosThirtySeven
