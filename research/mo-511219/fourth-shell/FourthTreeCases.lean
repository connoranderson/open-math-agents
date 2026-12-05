import ShapeTableRank8
import FourthNativeMedium
import FiniteDualTransport

open OMA.S_mo_511219 AssocTreeCode
namespace PolygonShell.Fifth

theorem fourth_eleven (T : Tri 11) :
    s 11 T 3*s 11 T 5<(s 11 T 4)^2 := by
  have hn : 3≤11 := by decide
  have size:=AssocEnum.size_tri (by decide : 2≤11) T
  obtain ⟨c,mem,hd,hb,hw,hf,hp⟩:=parameters_cover hn T
  have ok := AssocFourth.ShapeTable.rank8 c mem
  unfold AssocFourth.Small.codeOK at ok
  simp only [hd,hb,hw,hf] at ok
  exact native_of_safe hn T (by omega) le_rfl (by omega) ok

end PolygonShell.Fifth
#print axioms PolygonShell.Fifth.fourth_eleven
