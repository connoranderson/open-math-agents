import Erdos827Bound.ChordSingletons

/-! A link with singleton degrees has at least two of them. Summing over
the radius classes expresses the exact global endpoint count. -/
open Classical Finset LinkWedges Erdos827 EuclideanGeometry CircumradiusColour RectangularCircumradii FanStability
namespace ErdosThirtySeven
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

def singlesAt (c : Finset α → κ) (X : Finset α) (a : α) (k : κ) :=
  (X.erase a).filter (fun b => (edgesOn c X {a,b} k).card=1)

theorem even_singles {c : Finset α → κ} {X : Finset α} (cap : Erdos827Bound.PairCap c X) {a : α} (ha : a∈X) (k : κ) :
    (singlesAt c X a k).card ≠ 1 := by
  classical
  let m (b : α) := (edgesOn c X {a,b} k).card
  have decomp (b : α) (hb : b∈X.erase a) :
      2*(m b/2)+(if m b=1 then 1 else 0)=m b := by
    obtain ⟨ne,bx⟩:=mem_erase.mp hb
    have h := edge_cap cap (insert_subset ha (singleton_subset_iff.mpr bx)) (card_pair ne.symm) k
    change m b≤2 at h
    generalize m b=t at *
    interval_cases t <;> decide
  have h := sum_congr (s₁:=X.erase a) rfl decomp
  rw [sum_add_distrib,←mul_sum,sum_boole] at h
  have mass := incident_sum (X:=X) c k a
  change (∑b∈X.erase a,m b)=_ at mass
  change 2*_+(singlesAt c X a k).card=(∑b∈X.erase a,m b) at h
  rw [mass] at h
  intro one
  rw [one] at h
  omega

theorem ordered_chord_sum (X : Finset α) (F : Finset α → ℕ) :
    (∑a∈X,∑b∈X.erase a,F {a,b}) = 2*(∑P∈X.powersetCard 2,F P) := by
  classical
  let V := X.powersetCard 2
  have rooted (a : α) (ha : a∈X) : (∑b∈X.erase a,F {a,b})=∑P∈V.filter (a∈·),F P := by
    have img : (X.erase a).image (fun b => ({a,b}:Finset α))=V.filter (a∈·) := by
      ext P
      constructor
      · intro hp
        obtain ⟨b,hb,rfl⟩:=mem_image.mp hp
        obtain ⟨ne,bx⟩:=mem_erase.mp hb
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr bx),card_pair ne.symm⟩,mem_insert_self ..⟩
      · intro h
        obtain ⟨pv,ap⟩:=mem_filter.mp h
        obtain ⟨px,p2⟩:=mem_powersetCard.mp pv
        have one : (P.erase a).card=1 := by rw [card_erase_of_mem ap,p2]
        obtain ⟨b,be⟩:=card_eq_one.mp one
        have bp : b∈P.erase a := be ▸ mem_singleton_self _
        have id : {a,b}=P := by rw [←be,insert_erase ap]
        exact mem_image.mpr ⟨b,mem_erase.mpr ⟨(mem_erase.mp bp).1,px (mem_erase.mp bp).2⟩,id⟩
    rw [←img,sum_image]
    rintro b hb z hz e
    change ({a,b}:Finset α)={a,z} at e
    have bz : b∈({a,z}:Finset α) := by rw [←e];simp
    exact mem_singleton.mp ((mem_insert.mp bz).resolve_left (mem_erase.mp hb).1)
  have incidence (P : Finset α) (hp : P∈V) : (∑a∈X,if a∈P then F P else 0)=2*F P := by
    obtain ⟨sub,sz⟩:=mem_powersetCard.mp hp
    have mask : X.filter (·∈P)=P := by
      ext z
      exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨sub h,h⟩⟩
    rw [sum_ite,mask]
    simp [sz]
  rw [sum_congr rfl rooted]
  simp_rw [sum_filter]
  rw [sum_comm,sum_congr rfl incidence,mul_sum]

theorem all_singles {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane)) :
    (∑a∈X,∑r∈radii X,(singlesAt rad X a r).card) = 2*(666+deficiency X) := by
  classical
  have swap (a : Plane) : (∑r∈radii X,(singlesAt rad X a r).card)=
      ∑b∈X.erase a,(singleColors rad X {a,b}).card := by
    unfold singlesAt singleColors
    change (∑r∈colors rad X,_) = _
    simp_rw [card_eq_sum_ones,sum_filter]
    exact sum_comm
  rw [sum_congr rfl (fun a _=>swap a),ordered_chord_sum X (fun P=>(singleColors rad X P).card),total_chord_singles sz gp]

end ErdosThirtySeven
