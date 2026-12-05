import ChargeCount
import UncoveredCharge

/-! Five-point subsets with distinct circumradii in the Euclidean plane. -/

open Finset EuclideanGeometry Erdos827 LinkWedges CircumradiusColour RectangularCircumradii
namespace ErdosFiftyEight

/-- A lower bound for the number of five-point subsets with ten distinct circumradii. -/
theorem five_count (X : Finset Plane) (gp : InGeneralPosition (X : Set Plane))
    (n : ℕ) (size : X.card=n+19) :
    290*(n+19).choose 5≤290*(ErdosFiftyNine.distinctFives X).card+
      (290*n+74)*((n+19).choose 2*((n+17)/2))+(435*(n+16)+2010)*(n+19).choose 3 :=
  geometry_of_charge X gp n size (Erdos827Bound.uncovered_charge (CircumradiusColour.cap gp))

theorem count_fifty_eight {X : Finset Plane} (size : X.card=58)
    (gp : InGeneralPosition (X : Set Plane)) : 5746≤(ErdosFiftyNine.distinctFives X).card := by
  have h:=five_count X gp 39 size
  norm_num1 at h
  rw [show (58:ℕ).choose 2=1653 by rfl,
    show (58:ℕ).choose 3=30856 by rfl,
    show (58:ℕ).choose 5=4582116 by rfl] at h
  omega

theorem count_fifty_nine {X : Finset Plane} (size : X.card=59)
    (gp : InGeneralPosition (X : Set Plane)) : 121765≤(ErdosFiftyNine.distinctFives X).card := by
  have h:=five_count X gp 40 size
  norm_num1 at h
  rw [show (59:ℕ).choose 2=1711 by rfl,
    show (59:ℕ).choose 3=32509 by rfl,
    show (59:ℕ).choose 5=5006386 by rfl] at h
  omega

theorem count_sixty {X : Finset Plane} (size : X.card=60)
    (gp : InGeneralPosition (X : Set Plane)) : 180894≤(ErdosFiftyNine.distinctFives X).card := by
  have h:=five_count X gp 41 size
  norm_num1 at h
  rw [show (60:ℕ).choose 2=1770 by rfl,
    show (60:ℕ).choose 3=34220 by rfl,
    show (60:ℕ).choose 5=5461512 by rfl] at h
  omega

theorem rainbow_fifty_eight (X : Finset Plane) (size : X.card=58)
    (gp : InGeneralPosition (X : Set Plane)) : ∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  have count:=count_fifty_eight size gp
  obtain ⟨Y,hy⟩:=card_pos.mp (by omega : 0<(ErdosFiftyNine.distinctFives X).card)
  have h:=mem_filter.mp hy
  exact ⟨Y,(mem_powersetCard.mp h.1).1,(mem_powersetCard.mp h.1).2,h.2⟩

theorem n_five_le_fifty_eight : Erdos827.n 5≤58 := Erdos827.n_le rainbow_fifty_eight

end ErdosFiftyEight
#print axioms ErdosFiftyEight.five_count
#print axioms ErdosFiftyEight.count_fifty_eight
#print axioms ErdosFiftyEight.count_fifty_nine
#print axioms ErdosFiftyEight.count_sixty
#print axioms ErdosFiftyEight.n_five_le_fifty_eight
