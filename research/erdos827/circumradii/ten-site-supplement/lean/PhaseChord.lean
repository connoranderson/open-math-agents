import ChordDirections

/-! The product of projective edge directions records the unpaired observers
of a chord in a finite general-position configuration. -/
open Finset EuclideanGeometry Erdos827 RectangularCircumradii CircumradiusColour
open scoped BigOperators
noncomputable section
namespace PhaseChord
open Classical

def direction (a x : Plane) := ChordDirections.edge (toComplex a) (toComplex x)
theorem direction_symm (a x : Plane) : direction a x=direction x a := ChordDirections.edge_comm ..
theorem direction_ne {a x : Plane} (h : a≠x) : direction a x≠0 := by
  have nz := sub_ne_zero.mpr (toComplex.injective.ne h)
  exact div_ne_zero nz (by simpa only [map_zero] using (starRingEnd ℂ).injective.ne nz)

def phase (X : Finset Plane) (a : Plane) := ∏x∈X.erase a,direction a x

def radiusAt (a b c : Plane) := rad (insert c {a,b})

/-- All radius fibers represented in S have cardinality two. -/
def FullyPaired (S : Finset Plane) (a b : Plane) :=
  ∀r∈S.image (radiusAt a b),(S.filter (fun x=>radiusAt a b x=r)).card=2

theorem direction_product {X S : Finset Plane} (hg : InGeneralPosition (X:Set Plane))
    {a b : Plane} (ha : a∈X) (hb : b∈X) (ab : a≠b)
    (sub : S⊆(X.erase a).erase b) (pairs : FullyPaired S a b) :
    ∏x∈S,direction a x=∏x∈S,direction b x := by
  let f:=radiusAt a b
  have map_to : ∀x∈S,f x∈S.image f := fun x hx=>mem_image_of_mem _ hx
  rw [←prod_fiberwise_of_maps_to map_to (direction a),←prod_fiberwise_of_maps_to map_to (direction b)]
  apply prod_congr rfl
  intro r hr
  obtain ⟨c,d,cd,hd⟩:=Finset.card_eq_two.mp (pairs r hr)
  change ∏x∈S.filter (fun i=>f i=r),direction a x=∏x∈S.filter (fun i=>f i=r),direction b x
  have info (x : Plane) (hx : x∈S.filter (fun i=>f i=r)) :
      x∈X ∧ a≠x ∧ b≠x ∧ OnCircleOfRadius {a,b,x} r := by
    obtain ⟨hs,eq⟩:=mem_filter.mp hx
    obtain ⟨xb,hr⟩:=mem_erase.mp (sub hs)
    obtain ⟨xa,mem⟩:=mem_erase.mp hr
    refine ⟨mem,xa.symm,xb.symm,?_⟩
    have on := on_rad hg (T:=insert x {a,b}) (by simp [insert_subset_iff,ha,hb,mem])
      (by simp [xa,xb,ab])
    change rad (insert x {a,b})=r at eq
    rw [eq] at on
    have reorder : insert x {a,b}=({a,b,x}:Finset Plane) := by ext z; simp [or_comm,or_left_comm]
    rwa [reorder] at on
  obtain ⟨cX,ac,bc,cr⟩:=info c (by rw [hd];simp)
  obtain ⟨dX,ad,bd,dr⟩:=info d (by rw [hd];simp)
  rw [hd]
  simpa only [Finset.prod_pair cd,direction] using
    ChordDirections.paired_chord hg.2 ha hb cX dX ab ac ad bc bd cd cr dr

/-- A perfectly paired chord has the same phase at its two endpoints. -/
theorem full {X : Finset Plane} (hg : InGeneralPosition (X:Set Plane)) {a b : Plane}
    (ha : a∈X) (hb : b∈X) (ab : a≠b) (pairs : FullyPaired ((X.erase a).erase b) a b) :
    phase X a=phase X b := by
  have p:=direction_product hg ha hb ab (fun _ h=>h) pairs
  have ha' : a∈X.erase b := mem_erase.mpr ⟨ab,ha⟩
  have hb' : b∈X.erase a := mem_erase.mpr ⟨ab.symm,hb⟩
  unfold phase
  rw [←prod_erase_mul (X.erase a) (direction a) hb',←prod_erase_mul (X.erase b) (direction b) ha',
    show (X.erase b).erase a=(X.erase a).erase b by ext z; simp [and_left_comm],p,direction_symm a b]

/-- With one unmatched observer c, the missing direction is determined by
the two endpoint phases. -/
theorem except_one {X : Finset Plane} (hg : InGeneralPosition (X:Set Plane)) {a b c : Plane}
    (ha : a∈X) (hb : b∈X) (hc : c∈X) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (pairs : FullyPaired (((X.erase a).erase b).erase c) a b) :
    phase X a*direction b c=phase X b*direction a c := by
  have p:=direction_product hg ha hb ab (Finset.erase_subset ..) pairs
  have ha' : a∈X.erase b := mem_erase.mpr ⟨ab,ha⟩
  have hb' : b∈X.erase a := mem_erase.mpr ⟨ab.symm,hb⟩
  have hc' : c∈(X.erase a).erase b := mem_erase.mpr ⟨bc.symm,mem_erase.mpr ⟨ac.symm,hc⟩⟩
  unfold phase
  rw [←prod_erase_mul (X.erase a) (direction a) hb',←prod_erase_mul (X.erase b) (direction b) ha',
    show (X.erase b).erase a=(X.erase a).erase b by ext z; simp [and_left_comm],
    ←prod_erase_mul _ (direction a) hc',←prod_erase_mul _ (direction b) hc',
    p,direction_symm a b]
  ring

end PhaseChord
#print axioms PhaseChord.full
#print axioms PhaseChord.except_one
