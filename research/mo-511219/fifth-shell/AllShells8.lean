import AllShells8B0
import AllShells8B1
import AllShells8B2
import AllShells8B3
import AllShells8B4
import AllShells8B5
import AllShells8B6
import AllShells8B7
import AllShells8B8
import AllShells8B9
import AllShells8B10
import AllShells8B11
import AllShells8B12
import AllShells8B13
import AllShells8B14
import AllShells8B15
import AllShells8B16
open Finset OMA.S_mo_511219 PolygonShell.FiniteCheck
namespace PolygonShell.Octagon
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
theorem all_strict_rows (u : ℕ) (hu : u<132) : strictRow u := by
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
  · exact rowStrict_82
  · exact rowStrict_83
  · exact rowStrict_84
  · exact rowStrict_85
  · exact rowStrict_86
  · exact rowStrict_87
  · exact rowStrict_88
  · exact rowStrict_89
  · exact rowStrict_90
  · exact rowStrict_91
  · exact rowStrict_92
  · exact rowStrict_93
  · exact rowStrict_94
  · exact rowStrict_95
  · exact rowStrict_96
  · exact rowStrict_97
  · exact rowStrict_98
  · exact rowStrict_99
  · exact rowStrict_100
  · exact rowStrict_101
  · exact rowStrict_102
  · exact rowStrict_103
  · exact rowStrict_104
  · exact rowStrict_105
  · exact rowStrict_106
  · exact rowStrict_107
  · exact rowStrict_108
  · exact rowStrict_109
  · exact rowStrict_110
  · exact rowStrict_111
  · exact rowStrict_112
  · exact rowStrict_113
  · exact rowStrict_114
  · exact rowStrict_115
  · exact rowStrict_116
  · exact rowStrict_117
  · exact rowStrict_118
  · exact rowStrict_119
  · exact rowStrict_120
  · exact rowStrict_121
  · exact rowStrict_122
  · exact rowStrict_123
  · exact rowStrict_124
  · exact rowStrict_125
  · exact rowStrict_126
  · exact rowStrict_127
  · exact rowStrict_128
  · exact rowStrict_129
  · exact rowStrict_130
  · exact rowStrict_131
theorem strict_at_occupied (T : Tri 8) (k : ℕ) (hk : 1≤k) (pos : 0<s 8 T k) :
    s 8 T (k-1)*s 8 T (k+1)<(s 8 T k)^2 := by
  obtain ⟨r,eq⟩:=all_layers T
  simp only [eq] at pos ⊢
  obtain ⟨j,hj⟩:=Finset.card_pos.mp pos
  have dk : dist r j=k := (mem_filter.mp hj).2
  have dlt : byte r j<256 := Nat.mod_lt _ (by decide)
  have bound : dist r j<8 := by unfold dist; omega
  have checked := all_strict_rows r.val r.isLt ⟨k,by omega⟩
  simp only [Nat.mod_eq_of_lt r.isLt] at checked
  exact checked hk pos
#print axioms strict_at_occupied

end PolygonShell.Octagon
