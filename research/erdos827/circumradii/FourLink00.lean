import FourBlock000
import FourBlock001
import FourBlock002
import FourBlock003
import FourBlock004
import FourBlock005
import FourBlock006
import FourBlock007
import FourBlock008
import FourBlock009
import FourBlock010
import FourBlock011
import FourBlock012
import FourBlock013
import FourBlock014
import FourBlock015
import FourBlock016
import FourBlock017
import FourBlock018
import FourBlock019

/-! Discharge the checked chord-proof block hypotheses. -/
namespace SevenDirections.Certified
variable {G : Type*} [AddCommGroup G]

theorem verified0 : Checked.B0.Outputs G :=
  Checked.B0.build ⟨⟩

theorem verified1 : Checked.B1.Outputs G :=
  Checked.B1.build ⟨(verified0 (G:=G)).cL1, (verified0 (G:=G)).ct46, (verified0 (G:=G)).ct57, (verified0 (G:=G)).ct72, (verified0 (G:=G)).ct75, (verified0 (G:=G)).ct77, (verified0 (G:=G)).ct79⟩

theorem verified2 : Checked.B2.Outputs G :=
  Checked.B2.build ⟨(verified0 (G:=G)).cL1, (verified1 (G:=G)).cL3, (verified1 (G:=G)).cK49, (verified1 (G:=G)).cL8, (verified1 (G:=G)).ct132, (verified1 (G:=G)).ct144, (verified1 (G:=G)).ct150, (verified1 (G:=G)).ct157, (verified1 (G:=G)).ct158, (verified1 (G:=G)).ct160⟩

theorem verified3 : Checked.B3.Outputs G :=
  Checked.B3.build ⟨(verified0 (G:=G)).cL1, (verified1 (G:=G)).cL3, (verified1 (G:=G)).cK49, (verified1 (G:=G)).cL8, (verified2 (G:=G)).cL6, (verified2 (G:=G)).cL9, (verified2 (G:=G)).cL7, (verified2 (G:=G)).cL4, (verified2 (G:=G)).cL5, (verified2 (G:=G)).cL10, (verified2 (G:=G)).ct241⟩

theorem verified4 : Checked.B4.Outputs G :=
  Checked.B4.build ⟨(verified1 (G:=G)).cL3, (verified1 (G:=G)).cL8, (verified2 (G:=G)).cL6, (verified2 (G:=G)).cL5, (verified2 (G:=G)).cL10, (verified3 (G:=G)).cL12, (verified3 (G:=G)).cL14, (verified3 (G:=G)).cL11, (verified3 (G:=G)).cL16, (verified3 (G:=G)).cL20⟩

theorem verified5 : Checked.B5.Outputs G :=
  Checked.B5.build ⟨(verified0 (G:=G)).cK63, (verified1 (G:=G)).cL3, (verified1 (G:=G)).cL2, (verified1 (G:=G)).cL8, (verified2 (G:=G)).cL6, (verified3 (G:=G)).cK54, (verified3 (G:=G)).cL14, (verified3 (G:=G)).cL16, (verified3 (G:=G)).cL20, (verified4 (G:=G)).cL36, (verified4 (G:=G)).cL47, (verified4 (G:=G)).ct401⟩

theorem verified6 : Checked.B6.Outputs G :=
  Checked.B6.build ⟨(verified0 (G:=G)).cK63, (verified1 (G:=G)).cL3, (verified1 (G:=G)).cL8, (verified2 (G:=G)).cL6, (verified2 (G:=G)).cL10, (verified3 (G:=G)).cL14, (verified3 (G:=G)).cL15, (verified3 (G:=G)).cL20, (verified4 (G:=G)).cL36, (verified4 (G:=G)).cL47, (verified4 (G:=G)).cL263, (verified5 (G:=G)).ct459, (verified5 (G:=G)).ct473, (verified5 (G:=G)).ct476, (verified5 (G:=G)).ct484⟩

theorem verified7 : Checked.B7.Outputs G :=
  Checked.B7.build ⟨(verified0 (G:=G)).cK63, (verified2 (G:=G)).cL6, (verified2 (G:=G)).cL10, (verified3 (G:=G)).cL14, (verified3 (G:=G)).cL16, (verified3 (G:=G)).cL20, (verified4 (G:=G)).cL263, (verified4 (G:=G)).cL28, (verified6 (G:=G)).cL243, (verified6 (G:=G)).cL24, (verified6 (G:=G)).cL44, (verified6 (G:=G)).ct554, (verified6 (G:=G)).ct566⟩

theorem verified8 : Checked.B8.Outputs G :=
  Checked.B8.build ⟨(verified0 (G:=G)).cK63, (verified1 (G:=G)).cL3, (verified2 (G:=G)).cL7, (verified2 (G:=G)).cL4, (verified3 (G:=G)).cK54, (verified3 (G:=G)).cL12, (verified3 (G:=G)).cL11, (verified3 (G:=G)).cL20, (verified4 (G:=G)).cL36, (verified4 (G:=G)).cL47, (verified7 (G:=G)).cL152, (verified7 (G:=G)).ct631, (verified7 (G:=G)).ct632, (verified7 (G:=G)).ct638, (verified7 (G:=G)).ct642, (verified7 (G:=G)).ct645⟩

theorem verified9 : Checked.B9.Outputs G :=
  Checked.B9.build ⟨(verified1 (G:=G)).cL3, (verified3 (G:=G)).cL14, (verified3 (G:=G)).cL15, (verified3 (G:=G)).cL20, (verified4 (G:=G)).cL36, (verified4 (G:=G)).cL263, (verified6 (G:=G)).cL243, (verified7 (G:=G)).cL152, (verified8 (G:=G)).cL66, (verified8 (G:=G)).ct721, (verified8 (G:=G)).ct725, (verified8 (G:=G)).ct728⟩

theorem verified10 : Checked.B10.Outputs G :=
  Checked.B10.build ⟨(verified3 (G:=G)).cK54, (verified3 (G:=G)).cL14, (verified3 (G:=G)).cL15, (verified3 (G:=G)).cL16, (verified3 (G:=G)).cK55, (verified3 (G:=G)).cL20, (verified4 (G:=G)).cL36, (verified4 (G:=G)).cL119, (verified7 (G:=G)).cL88, (verified7 (G:=G)).cL89, (verified7 (G:=G)).cL115, (verified7 (G:=G)).cL152, (verified8 (G:=G)).cL66, (verified9 (G:=G)).cL165, (verified9 (G:=G)).ct812, (verified9 (G:=G)).ct813⟩

theorem verified11 : Checked.B11.Outputs G :=
  Checked.B11.build ⟨(verified1 (G:=G)).cL8, (verified2 (G:=G)).cL6, (verified3 (G:=G)).cL14, (verified3 (G:=G)).cL15, (verified3 (G:=G)).cL16, (verified3 (G:=G)).cL20, (verified4 (G:=G)).cL36, (verified6 (G:=G)).cL24, (verified7 (G:=G)).cL89, (verified7 (G:=G)).cL145, (verified7 (G:=G)).cL115, (verified7 (G:=G)).cL152, (verified8 (G:=G)).cL66, (verified9 (G:=G)).cL165, (verified10 (G:=G)).cL140, (verified10 (G:=G)).cL74, (verified10 (G:=G)).ct896⟩

theorem verified12 : Checked.B12.Outputs G :=
  Checked.B12.build ⟨(verified3 (G:=G)).cL12, (verified3 (G:=G)).cL15, (verified3 (G:=G)).cK55, (verified3 (G:=G)).cL20, (verified4 (G:=G)).cL119, (verified6 (G:=G)).cL243, (verified6 (G:=G)).cL24, (verified7 (G:=G)).cL145, (verified7 (G:=G)).cL115, (verified10 (G:=G)).cL140, (verified11 (G:=G)).cL160, (verified11 (G:=G)).cL247, (verified11 (G:=G)).ct981⟩

theorem verified13 : Checked.B13.Outputs G :=
  Checked.B13.build ⟨(verified1 (G:=G)).cL3, (verified2 (G:=G)).cL6, (verified3 (G:=G)).cL14, (verified3 (G:=G)).cL16, (verified3 (G:=G)).cL20, (verified6 (G:=G)).cL243, (verified7 (G:=G)).cL89, (verified8 (G:=G)).cL66, (verified9 (G:=G)).cL165, (verified11 (G:=G)).cL179, (verified12 (G:=G)).cL163, (verified12 (G:=G)).ct1053, (verified12 (G:=G)).ct1061⟩

theorem verified14 : Checked.B14.Outputs G :=
  Checked.B14.build ⟨(verified2 (G:=G)).cL6, (verified2 (G:=G)).cL7, (verified3 (G:=G)).cL12, (verified3 (G:=G)).cL14, (verified3 (G:=G)).cL15, (verified3 (G:=G)).cL16, (verified3 (G:=G)).cL20, (verified4 (G:=G)).cL47, (verified6 (G:=G)).cL243, (verified7 (G:=G)).cL115, (verified8 (G:=G)).cL66, (verified9 (G:=G)).cL165, (verified11 (G:=G)).cL247, (verified11 (G:=G)).cL195, (verified12 (G:=G)).cL163, (verified13 (G:=G)).ct1131, (verified13 (G:=G)).ct1139, (verified13 (G:=G)).ct1140, (verified13 (G:=G)).ct1141⟩

theorem verified15 : Checked.B15.Outputs G :=
  Checked.B15.build ⟨(verified0 (G:=G)).cK63, (verified1 (G:=G)).cL8, (verified3 (G:=G)).cL12, (verified3 (G:=G)).cL14, (verified3 (G:=G)).cL15, (verified3 (G:=G)).cL16, (verified3 (G:=G)).cK55, (verified3 (G:=G)).cL20, (verified4 (G:=G)).cL47, (verified6 (G:=G)).cL243, (verified6 (G:=G)).cL24, (verified7 (G:=G)).cL145, (verified8 (G:=G)).cL66, (verified9 (G:=G)).cL165, (verified10 (G:=G)).cL74, (verified11 (G:=G)).cL247, (verified11 (G:=G)).cL195, (verified13 (G:=G)).cL70, (verified14 (G:=G)).cL143, (verified14 (G:=G)).ct1207, (verified14 (G:=G)).ct1218⟩

theorem verified16 : Checked.B16.Outputs G :=
  Checked.B16.build ⟨(verified0 (G:=G)).cK63, (verified1 (G:=G)).cL8, (verified2 (G:=G)).cL6, (verified3 (G:=G)).cL12, (verified3 (G:=G)).cL11, (verified3 (G:=G)).cK55, (verified3 (G:=G)).cL20, (verified4 (G:=G)).cL47, (verified6 (G:=G)).cL243, (verified6 (G:=G)).cL24, (verified7 (G:=G)).cL89, (verified7 (G:=G)).cL145, (verified7 (G:=G)).cL128, (verified7 (G:=G)).cL152, (verified8 (G:=G)).cL66, (verified9 (G:=G)).cL165, (verified10 (G:=G)).cL140, (verified10 (G:=G)).cL74, (verified11 (G:=G)).cL160, (verified12 (G:=G)).cL163, (verified13 (G:=G)).cL70, (verified14 (G:=G)).cL143, (verified15 (G:=G)).cL276, (verified15 (G:=G)).cL281, (verified15 (G:=G)).ct1298⟩

theorem verified17 : Checked.B17.Outputs G :=
  Checked.B17.build ⟨(verified0 (G:=G)).cK63, (verified1 (G:=G)).cL3, (verified1 (G:=G)).cL8, (verified2 (G:=G)).cL6, (verified2 (G:=G)).cL4, (verified3 (G:=G)).cL12, (verified3 (G:=G)).cL20, (verified4 (G:=G)).cL47, (verified6 (G:=G)).cL24, (verified6 (G:=G)).cL44, (verified7 (G:=G)).cL89, (verified7 (G:=G)).cL145, (verified7 (G:=G)).cL115, (verified7 (G:=G)).cL128, (verified7 (G:=G)).cL152, (verified8 (G:=G)).cL66, (verified9 (G:=G)).cL165, (verified11 (G:=G)).cL247, (verified11 (G:=G)).cL195, (verified12 (G:=G)).cL163, (verified12 (G:=G)).cL210, (verified13 (G:=G)).cL70, (verified14 (G:=G)).cL143, (verified15 (G:=G)).cL276, (verified15 (G:=G)).cL281, (verified16 (G:=G)).cL87, (verified16 (G:=G)).cL45, (verified16 (G:=G)).cL17, (verified16 (G:=G)).cL90, (verified16 (G:=G)).ct1372, (verified16 (G:=G)).ct1379⟩

theorem verified18 : Checked.B18.Outputs G :=
  Checked.B18.build ⟨(verified1 (G:=G)).cL8, (verified2 (G:=G)).cL10, (verified3 (G:=G)).cK54, (verified3 (G:=G)).cL14, (verified3 (G:=G)).cL11, (verified3 (G:=G)).cL16, (verified3 (G:=G)).cK55, (verified3 (G:=G)).cL20, (verified6 (G:=G)).cL243, (verified6 (G:=G)).cL24, (verified9 (G:=G)).cL165, (verified11 (G:=G)).cL247, (verified13 (G:=G)).cL70, (verified14 (G:=G)).cL22, (verified15 (G:=G)).cL276, (verified16 (G:=G)).cL231, (verified17 (G:=G)).cL49, (verified17 (G:=G)).cL286, (verified17 (G:=G)).ct1461⟩

theorem verified19 : Checked.B19.Outputs G :=
  Checked.B19.build ⟨(verified0 (G:=G)).cK63, (verified1 (G:=G)).cL3, (verified1 (G:=G)).cL8, (verified3 (G:=G)).cL14, (verified3 (G:=G)).cL11, (verified3 (G:=G)).cL15, (verified3 (G:=G)).cL16, (verified3 (G:=G)).cL20, (verified6 (G:=G)).cL243, (verified7 (G:=G)).cL128, (verified8 (G:=G)).cL66, (verified9 (G:=G)).cL165, (verified10 (G:=G)).cL140, (verified11 (G:=G)).cL179, (verified13 (G:=G)).cL70, (verified14 (G:=G)).cL143, (verified14 (G:=G)).cL22, (verified15 (G:=G)).cL281, (verified16 (G:=G)).cL87, (verified16 (G:=G)).cL45, (verified16 (G:=G)).cL17, (verified17 (G:=G)).cL49, (verified18 (G:=G)).cL117, (verified18 (G:=G)).cL242⟩

end SevenDirections.Certified
