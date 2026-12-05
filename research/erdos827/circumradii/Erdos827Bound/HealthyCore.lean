import Erdos827Bound.HeavyDeficiency

/-! A 37-point extremizer with the minimum possible number of heavy incidences
has a large complete subgraph of chords with one unmatched triangle. -/
open Classical Finset LinkWedges EuclideanGeometry Erdos827 RectangularCircumradii CircumradiusColour
namespace ErdosThirtySeven
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

private theorem even_ordered (c : Finset α → κ) (X P : Finset α) :
    ∃m:ℕ,(orderedAt c X P).card=2*m := by
  classical
  let head (U : Finset (Finset α)) := if h : U.Nonempty then h.choose else ∅
  have one (a b : Finset α) : head {a,b}=a ∨ head {a,b}=b := by
    have h : ({a,b}:Finset (Finset α)).Nonempty := ⟨a,mem_insert_self ..⟩
    have mem : head {a,b}∈({a,b}:Finset (Finset α)) := by
      dsimp [head];rw [dif_pos h];exact h.choose_spec
    simpa using mem
  let F := orderedAt c X P
  let A := F.filter (fun z => head {z.1,z.2}=z.1)
  have symm {a b : Finset α} : (a,b)∈F ↔ (b,a)∈F := by
    simp only [F,orderedAt,mem_filter,mem_product]
    exact ⟨fun ⟨⟨x,y⟩,ne,eq⟩ => ⟨⟨y,x⟩,ne.symm,eq.symm⟩,fun ⟨⟨y,x⟩,ne,eq⟩ => ⟨⟨x,y⟩,ne.symm,eq.symm⟩⟩
  have rev : A.image Prod.swap=F.filter (fun z => ¬head {z.1,z.2}=z.1) := by
    ext ⟨a,b⟩
    constructor
    · intro hx
      obtain ⟨⟨u,v⟩,hu,he⟩:=mem_image.mp hx
      cases he
      obtain ⟨hit,order⟩:=mem_filter.mp hu
      change (u,v)∈F at hit
      change head {u,v}=u at order
      have ne : v≠u := (mem_filter.mp hit).2.1
      exact mem_filter.mpr ⟨symm.mp hit,by change head {v,u}≠v;rw [Finset.pair_comm v u,order];exact ne.symm⟩
    · intro h
      obtain ⟨hit,no⟩:=mem_filter.mp h
      change head {a,b}≠a at no
      exact mem_image.mpr ⟨(b,a),mem_filter.mpr ⟨symm.mp hit,by
        change head {b,a}=b;rw [Finset.pair_comm b a];exact (one a b).resolve_left no⟩,rfl⟩
  have same := congrArg Finset.card rev
  rw [card_image_of_injective _ Prod.swap_injective] at same
  have total := F.card_filter_add_card_filter_not (fun z=>head {z.1,z.2}=z.1)
  change A.card+_=F.card at total
  exact ⟨A.card,by change F.card=2*A.card;omega⟩

theorem chord_profile {c : Finset α → κ} {X P : Finset α} (cap : Erdos827Bound.PairCap c X)
    (hx : X.card=37) (hp : P∈X.powersetCard 2) :
    (orderedAt c X P).card≤34 ∧
    (((X.powersetCard 3).filter (P⊆·))\((orderedAt c X P).image Prod.fst)).card+
      (orderedAt c X P).card=35 := by
  classical
  let V := (X.powersetCard 3).filter (P⊆·)
  have hV : V.card=35 := by
    dsimp [V]
    rw [card_filter_powersetCard_subset _ _ _ (mem_powersetCard.mp hp).1 (by rw [(mem_powersetCard.mp hp).2]; decide),
      (mem_powersetCard.mp hp).2,hx];rfl
  have inj : Set.InjOn Prod.fst (↑(orderedAt c X P) : Set (Finset α × Finset α)) := by
    rintro ⟨T,U⟩ hu ⟨T',W⟩ hw e
    change T=T' at e
    subst T'
    refine Prod.ext (show T=T from rfl) ?_
    by_contra ne
    obtain ⟨hu',nu,cu⟩ := mem_filter.mp hu
    obtain ⟨hw',nw,cw⟩ := mem_filter.mp hw
    obtain ⟨ht,hu⟩ := mem_product.mp hu'
    obtain ⟨_,hw⟩ := mem_product.mp hw'
    have hcap := chord_triangle_cap cap (mem_powersetCard.mp hp).1 (mem_powersetCard.mp hp).2 (c T)
    have sub : ({T,U,W} : Finset (Finset α)) ⊆ (X.powersetCard 3).filter (fun x => P⊆x ∧ c x=c T) := by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl|rfl
      · exact mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2,rfl⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2,cu.symm⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2,cw.symm⟩
    change U≠W at ne
    change U≠T at nu
    change W≠T at nw
    have h := (card_le_card sub).trans hcap
    simp [nu.symm,nw.symm,ne] at h
  have sub : (orderedAt c X P).image Prod.fst⊆V := by
    intro T hT
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hT
    exact (mem_product.mp (mem_filter.mp hw).1).1
  have count := card_sdiff_add_card_eq_card sub
  rw [card_image_of_injOn inj,hV] at count
  obtain ⟨m,mv⟩:=even_ordered c X P
  exact ⟨by omega,count⟩

theorem clean_chord_core {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (low : deficiency X≤12) :
    ∃Y⊆X,Y.card=31 ∧ ∀P∈Y.powersetCard 2,
      (((X.powersetCard 3).filter (P⊆·))\((orderedAt rad X P).image Prod.fst)).card=1 := by
  classical
  let trouble := (X.powersetCard 2).filter (fun P => (orderedAt rad X P).card<34)
  have cap := CircumradiusColour.cap gp
  have exactD := deficiency_identity cap sz
  have other := deficiency_eq gp sz
  have cardT : 2*trouble.card≤deficiency X := by
    have localBound (P : Finset Plane) (hp : P∈trouble) : 2≤34-(orderedAt rad X P).card := by
      obtain ⟨m,hm⟩:=even_ordered rad X P
      have small:=(mem_filter.mp hp).2
      omega
    have sub := sum_le_sum_of_subset_of_nonneg (f:=fun P => 34-(orderedAt rad X P).card) (filter_subset _ _ :
      trouble⊆X.powersetCard 2) (fun _ _ _ => Nat.zero_le _)
    change (∑P∈trouble,(34-(orderedAt rad X P).card)) ≤ ∑P∈X.powersetCard 2,(34-(orderedAt rad X P).card) at sub
    have pt := sum_le_sum localBound
    rw [sum_const_nat (m:=2) (fun _ _ => rfl)] at pt
    calc
      _ = trouble.card*2 := Nat.mul_comm _ _
      _ ≤ _ := pt.trans sub
      _ = deficiency X := Nat.add_right_cancel (exactD.trans other.symm)
  have non (P : Finset Plane) (hp : P∈trouble) : P.Nonempty :=
    card_pos.mp (by rw [(mem_powersetCard.mp (mem_filter.mp hp).1).2];decide)
  let pick (P : Finset Plane) := if h : P.Nonempty then h.choose else 0
  have inside (P : Finset Plane) (hp : P∈trouble) : pick P∈P := by
    simp only [pick,dif_pos (non P hp)]
    exact (non P hp).choose_spec
  let discard := trouble.image pick
  have cover : discard⊆X := by
    intro a ha
    obtain ⟨P,hP,rfl⟩:=mem_image.mp ha
    exact (mem_powersetCard.mp (mem_filter.mp hP).1).1 (inside _ hP)
  have left := card_sdiff_add_card_eq_card cover
  have bound : discard.card≤trouble.card := card_image_le
  obtain ⟨Y,ys,szY⟩:=exists_subset_card_eq (show 31≤(X\discard).card by omega)
  have yX := ys.trans sdiff_subset
  refine ⟨Y,yX,szY,?_⟩
  intro P hP
  obtain ⟨py,p2⟩:=mem_powersetCard.mp hP
  have pX := mem_powersetCard.mpr ⟨py.trans yX,p2⟩
  have no : P∉trouble := fun h => (mem_sdiff.mp (ys (py (inside P h)))).2 (mem_image_of_mem pick h)
  have healthy : 34≤(orderedAt rad X P).card := by
    by_contra! low
    exact no (mem_filter.mpr ⟨pX,low⟩)
  obtain ⟨bound,eq⟩ := chord_profile cap sz pX
  have card : (orderedAt rad X P).card=34 := by omega
  rw [card] at eq
  exact (show ∀m : ℕ, m+34=35 → m=1 by omega) _ eq

theorem fifty_seven_core {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) (minimum : heavyCount X=57) :
    ∃Y⊆X,Y.card=31 ∧ ∀P∈Y.powersetCard 2,
      (((X.powersetCard 3).filter (P⊆·))\((orderedAt rad X P).image Prod.fst)).card=1 :=
  clean_chord_core sz gp (extremal_fifty_seven sz gp bad minimum).1

end ErdosThirtySeven
