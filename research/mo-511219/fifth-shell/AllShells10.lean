import AllShells10B0
import AllShells10B1
import AllShells10B2
import AllShells10B3
import AllShells10B4
import AllShells10B5
import AllShells10B6
import AllShells10B7
import AllShells10B8
import AllShells10B9
import AllShells10B10
open Finset OMA.S_mo_511219 PolygonShell.FiniteCheck
namespace PolygonShell.Finite10
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
theorem all_strict_rows (u : ℕ) (hu : u<82) : strictRow u := by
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
  · exact rowStrict_27
  · exact rowStrict_28
  · exact rowStrict_29
  · exact rowStrict_30
  · exact rowStrict_31
  · exact rowStrict_32
  · exact rowStrict_33
  · exact rowStrict_34
  · exact rowStrict_35
  · exact rowStrict_36
  · exact rowStrict_37
  · exact rowStrict_38
  · exact rowStrict_39
  · exact rowStrict_40
  · exact rowStrict_41
  · exact rowStrict_42
  · exact rowStrict_43
  · exact rowStrict_44
  · exact rowStrict_45
  · exact rowStrict_46
  · exact rowStrict_47
  · exact rowStrict_48
  · exact rowStrict_49
  · exact rowStrict_50
  · exact rowStrict_51
  · exact rowStrict_52
  · exact rowStrict_53
  · exact rowStrict_54
  · exact rowStrict_55
  · exact rowStrict_56
  · exact rowStrict_57
  · exact rowStrict_58
  · exact rowStrict_59
  · exact rowStrict_60
  · exact rowStrict_61
  · exact rowStrict_62
  · exact rowStrict_63
  · exact rowStrict_64
  · exact rowStrict_65
  · exact rowStrict_66
  · exact rowStrict_67
  · exact rowStrict_68
  · exact rowStrict_69
  · exact rowStrict_70
  · exact rowStrict_71
  · exact rowStrict_72
  · exact rowStrict_73
  · exact rowStrict_74
  · exact rowStrict_75
  · exact rowStrict_76
  · exact rowStrict_77
  · exact rowStrict_78
  · exact rowStrict_79
  · exact rowStrict_80
  · exact rowStrict_81
theorem strict_at_occupied (T : Tri 10) (k : ℕ) (hk : 1≤k) (pos : 0<s 10 T k) :
    s 10 T (k-1)*s 10 T (k+1)<(s 10 T k)^2 := by
  obtain ⟨r,eq⟩:=all_layers T
  simp only [eq] at pos ⊢
  obtain ⟨j,hj⟩:=Finset.card_pos.mp pos
  have dk : dist r j=k := (mem_filter.mp hj).2
  have bound : dist r j<16 := Nat.mod_lt _ (by decide)
  have checked := all_strict_rows r.val r.isLt ⟨k,by omega⟩
  simp only [Nat.mod_eq_of_lt r.isLt] at checked
  exact checked hk pos
#print axioms strict_at_occupied

end PolygonShell.Finite10
