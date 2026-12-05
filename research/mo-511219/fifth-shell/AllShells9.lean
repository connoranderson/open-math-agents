import AllShells9B0
import AllShells9B1
import AllShells9B2
import AllShells9B3
open Finset OMA.S_mo_511219 PolygonShell.FiniteCheck
namespace PolygonShell.Finite9
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
theorem all_strict_rows (u : ℕ) (hu : u<27) : strictRow u := by
  interval_cases u
  · exact rowStrict_0
  · exact rowStrict_1
  · exact rowStrict_2
  · exact rowStrict_3
  · exact rowStrict_4
  · exact rowStrict_5
  · exact rowStrict_6
  · exact rowStrict_7
  · exact rowStrict_8
  · exact rowStrict_9
  · exact rowStrict_10
  · exact rowStrict_11
  · exact rowStrict_12
  · exact rowStrict_13
  · exact rowStrict_14
  · exact rowStrict_15
  · exact rowStrict_16
  · exact rowStrict_17
  · exact rowStrict_18
  · exact rowStrict_19
  · exact rowStrict_20
  · exact rowStrict_21
  · exact rowStrict_22
  · exact rowStrict_23
  · exact rowStrict_24
  · exact rowStrict_25
  · exact rowStrict_26
theorem strict_at_occupied (T : Tri 9) (k : ℕ) (hk : 1≤k) (pos : 0<s 9 T k) :
    s 9 T (k-1)*s 9 T (k+1)<(s 9 T k)^2 := by
  obtain ⟨r,eq⟩:=all_layers T
  simp only [eq] at pos ⊢
  obtain ⟨j,hj⟩:=Finset.card_pos.mp pos
  have dk : dist r j=k := (mem_filter.mp hj).2
  have bound : dist r j<16 := Nat.mod_lt _ (by decide)
  have checked := all_strict_rows r.val r.isLt ⟨k,by omega⟩
  simp only [Nat.mod_eq_of_lt r.isLt] at checked
  exact checked hk pos
#print axioms strict_at_occupied

end PolygonShell.Finite9
