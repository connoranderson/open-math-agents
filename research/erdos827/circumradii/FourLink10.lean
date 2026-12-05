import FourBlock200
import FourBlock201
import FourBlock202
import FourBlock203
import FourBlock204
import FourBlock205
import FourBlock206
import FourBlock207
import FourBlock208
import FourBlock209
import FourLink09

/-! Discharge the checked chord-proof block hypotheses. -/
namespace SevenDirections.Certified
variable {G : Type*} [AddCommGroup G]

theorem verified200 : Checked.B200.Outputs G :=
  Checked.B200.build ⟨(verified0 (G:=G)).cK63, (verified0 (G:=G)).cL1, (verified1 (G:=G)).cK49, (verified3 (G:=G)).cK54, (verified3 (G:=G)).cK55, (verified3 (G:=G)).cL20, (verified59 (G:=G)).cK77, (verified100 (G:=G)).cK69, (verified125 (G:=G)).cK74, (verified138 (G:=G)).cK59, (verified138 (G:=G)).cL1248, (verified162 (G:=G)).cK61, (verified177 (G:=G)).cK76, (verified185 (G:=G)).cK75, (verified185 (G:=G)).ct14283, (verified185 (G:=G)).ct14284, (verified190 (G:=G)).cK65, (verified191 (G:=G)).cK50, (verified193 (G:=G)).cK73, (verified193 (G:=G)).cL2034, (verified195 (G:=G)).cK67, (verified197 (G:=G)).cK62, (verified197 (G:=G)).cK66, (verified198 (G:=G)).ct15214, (verified198 (G:=G)).cK57, (verified198 (G:=G)).cL2077, (verified198 (G:=G)).ct15220, (verified198 (G:=G)).cL2079, (verified199 (G:=G)).cK71, (verified199 (G:=G)).cL2092, (verified199 (G:=G)).ct15336, (verified199 (G:=G)).cK78, (verified199 (G:=G)).cL2096, (verified199 (G:=G)).cL2097, (verified199 (G:=G)).ct15371⟩

theorem verified201 : Checked.B201.Outputs G :=
  Checked.B201.build ⟨(verified0 (G:=G)).cK63, (verified1 (G:=G)).cK49, (verified3 (G:=G)).cK54, (verified3 (G:=G)).cK55, (verified59 (G:=G)).cK77, (verified100 (G:=G)).cK69, (verified125 (G:=G)).cK74, (verified138 (G:=G)).cK59, (verified162 (G:=G)).cK61, (verified177 (G:=G)).cK76, (verified185 (G:=G)).cK75, (verified190 (G:=G)).cK65, (verified191 (G:=G)).cK50, (verified191 (G:=G)).ct14721, (verified193 (G:=G)).cK73, (verified195 (G:=G)).cK67, (verified197 (G:=G)).cK62, (verified197 (G:=G)).cK66, (verified198 (G:=G)).cK57, (verified199 (G:=G)).cK71, (verified199 (G:=G)).cK78, (verified200 (G:=G)).cK70, (verified200 (G:=G)).ct15395, (verified200 (G:=G)).ct15414, (verified200 (G:=G)).ct15444, (verified200 (G:=G)).ct15465, (verified200 (G:=G)).ct15466⟩

theorem verified202 : Checked.B202.Outputs G :=
  Checked.B202.build ⟨(verified0 (G:=G)).cK63, (verified1 (G:=G)).cK49, (verified3 (G:=G)).cK54, (verified3 (G:=G)).cK55, (verified59 (G:=G)).cK77, (verified100 (G:=G)).cK69, (verified125 (G:=G)).cK74, (verified138 (G:=G)).cK59, (verified162 (G:=G)).cK61, (verified177 (G:=G)).cK76, (verified185 (G:=G)).cK75, (verified190 (G:=G)).cK65, (verified191 (G:=G)).cK50, (verified193 (G:=G)).cK73, (verified195 (G:=G)).cK67, (verified197 (G:=G)).cK62, (verified197 (G:=G)).cK66, (verified198 (G:=G)).cK57, (verified199 (G:=G)).cK71, (verified199 (G:=G)).cK78, (verified200 (G:=G)).cK70, (verified201 (G:=G)).ct15514, (verified201 (G:=G)).ct15538, (verified201 (G:=G)).ct15544, (verified201 (G:=G)).ct15549⟩

theorem verified203 : Checked.B203.Outputs G :=
  Checked.B203.build ⟨(verified0 (G:=G)).cK63, (verified1 (G:=G)).cK49, (verified3 (G:=G)).cK54, (verified3 (G:=G)).cK55, (verified59 (G:=G)).cK77, (verified100 (G:=G)).cK69, (verified125 (G:=G)).cK74, (verified138 (G:=G)).cK59, (verified162 (G:=G)).cK61, (verified177 (G:=G)).cK76, (verified185 (G:=G)).cK75, (verified190 (G:=G)).cK65, (verified191 (G:=G)).cK50, (verified195 (G:=G)).cK67, (verified197 (G:=G)).cK62, (verified197 (G:=G)).cK66, (verified198 (G:=G)).cK57, (verified199 (G:=G)).cK71, (verified199 (G:=G)).cK78, (verified200 (G:=G)).cK70, (verified202 (G:=G)).ct15623, (verified202 (G:=G)).ct15624, (verified202 (G:=G)).ct15625, (verified202 (G:=G)).ct15626⟩

theorem verified204 : Checked.B204.Outputs G :=
  Checked.B204.build ⟨(verified0 (G:=G)).cK63, (verified1 (G:=G)).cK49, (verified3 (G:=G)).cK54, (verified3 (G:=G)).cK55, (verified59 (G:=G)).cK77, (verified100 (G:=G)).cK69, (verified125 (G:=G)).cK74, (verified138 (G:=G)).cK59, (verified162 (G:=G)).cK61, (verified177 (G:=G)).cK76, (verified185 (G:=G)).cK75, (verified190 (G:=G)).cK65, (verified191 (G:=G)).cK50, (verified193 (G:=G)).cK73, (verified195 (G:=G)).cK67, (verified197 (G:=G)).cK62, (verified197 (G:=G)).cK66, (verified198 (G:=G)).cK57, (verified199 (G:=G)).cK71, (verified200 (G:=G)).cK70, (verified203 (G:=G)).ct15641, (verified203 (G:=G)).ct15665, (verified203 (G:=G)).ct15678, (verified203 (G:=G)).ct15703⟩

theorem verified205 : Checked.B205.Outputs G :=
  Checked.B205.build ⟨(verified0 (G:=G)).cK63, (verified1 (G:=G)).cK49, (verified3 (G:=G)).cK54, (verified3 (G:=G)).cK55, (verified59 (G:=G)).cK77, (verified100 (G:=G)).cK69, (verified125 (G:=G)).cK74, (verified138 (G:=G)).cK59, (verified162 (G:=G)).cK61, (verified177 (G:=G)).cK76, (verified185 (G:=G)).cK75, (verified190 (G:=G)).cK65, (verified191 (G:=G)).cK50, (verified193 (G:=G)).cK73, (verified195 (G:=G)).cK67, (verified197 (G:=G)).cK62, (verified197 (G:=G)).cK66, (verified198 (G:=G)).cK57, (verified199 (G:=G)).cK71, (verified199 (G:=G)).cK78, (verified200 (G:=G)).cK70, (verified204 (G:=G)).ct15783, (verified204 (G:=G)).ct15784, (verified204 (G:=G)).ct15785, (verified204 (G:=G)).ct15786⟩

theorem verified206 : Checked.B206.Outputs G :=
  Checked.B206.build ⟨(verified0 (G:=G)).cK63, (verified1 (G:=G)).cK49, (verified3 (G:=G)).cK54, (verified3 (G:=G)).cK55, (verified59 (G:=G)).cK77, (verified100 (G:=G)).cK69, (verified125 (G:=G)).cK74, (verified138 (G:=G)).cK59, (verified162 (G:=G)).cK61, (verified177 (G:=G)).cK76, (verified185 (G:=G)).cK75, (verified190 (G:=G)).cK65, (verified191 (G:=G)).cK50, (verified193 (G:=G)).cK73, (verified195 (G:=G)).cK67, (verified197 (G:=G)).cK62, (verified197 (G:=G)).cK66, (verified198 (G:=G)).cK57, (verified199 (G:=G)).cK71, (verified199 (G:=G)).cK78, (verified200 (G:=G)).cK70, (verified204 (G:=G)).ct15777, (verified205 (G:=G)).ct15808, (verified205 (G:=G)).ct15833, (verified205 (G:=G)).ct15858, (verified205 (G:=G)).ct15863, (verified205 (G:=G)).ct15864, (verified205 (G:=G)).ct15865⟩

theorem verified207 : Checked.B207.Outputs G :=
  Checked.B207.build ⟨(verified0 (G:=G)).cK63, (verified1 (G:=G)).cK49, (verified3 (G:=G)).cK54, (verified3 (G:=G)).cK55, (verified59 (G:=G)).cK77, (verified100 (G:=G)).cK69, (verified125 (G:=G)).cK74, (verified138 (G:=G)).cK59, (verified162 (G:=G)).cK61, (verified177 (G:=G)).cK76, (verified185 (G:=G)).cK75, (verified190 (G:=G)).cK65, (verified191 (G:=G)).cK50, (verified193 (G:=G)).cK73, (verified195 (G:=G)).cK67, (verified197 (G:=G)).cK62, (verified197 (G:=G)).cK66, (verified198 (G:=G)).cK57, (verified199 (G:=G)).cK71, (verified199 (G:=G)).cK78, (verified200 (G:=G)).cK70, (verified206 (G:=G)).ct15905, (verified206 (G:=G)).ct15931, (verified206 (G:=G)).ct15936, (verified206 (G:=G)).ct15941, (verified206 (G:=G)).ct15942, (verified206 (G:=G)).ct15943, (verified206 (G:=G)).ct15944⟩

theorem verified208 : Checked.B208.Outputs G :=
  Checked.B208.build ⟨(verified0 (G:=G)).cK63, (verified1 (G:=G)).cK49, (verified3 (G:=G)).cK54, (verified3 (G:=G)).cK55, (verified59 (G:=G)).cK77, (verified100 (G:=G)).cK69, (verified125 (G:=G)).cK74, (verified138 (G:=G)).cK59, (verified162 (G:=G)).cK61, (verified177 (G:=G)).cK76, (verified185 (G:=G)).cK75, (verified190 (G:=G)).cK65, (verified191 (G:=G)).cK50, (verified193 (G:=G)).cK73, (verified195 (G:=G)).cK67, (verified197 (G:=G)).cK62, (verified197 (G:=G)).cK66, (verified198 (G:=G)).cK57, (verified199 (G:=G)).cK71, (verified199 (G:=G)).cK78, (verified200 (G:=G)).cK70, (verified207 (G:=G)).ct16023, (verified207 (G:=G)).ct16024, (verified207 (G:=G)).ct16025⟩

theorem verified209 : Checked.B209.Outputs G :=
  Checked.B209.build ⟨(verified0 (G:=G)).cK63, (verified1 (G:=G)).cK49, (verified3 (G:=G)).cK54, (verified3 (G:=G)).cK55, (verified59 (G:=G)).cK77, (verified100 (G:=G)).cK69, (verified125 (G:=G)).cK74, (verified138 (G:=G)).cK59, (verified162 (G:=G)).cK61, (verified177 (G:=G)).cK76, (verified185 (G:=G)).cK75, (verified190 (G:=G)).cK65, (verified191 (G:=G)).cK50, (verified193 (G:=G)).cK73, (verified195 (G:=G)).cK67, (verified197 (G:=G)).cK62, (verified197 (G:=G)).cK66, (verified198 (G:=G)).cK57, (verified199 (G:=G)).cK71, (verified200 (G:=G)).cK70, (verified201 (G:=G)).ct15490, (verified202 (G:=G)).ct15618, (verified204 (G:=G)).ct15747, (verified206 (G:=G)).ct15884, (verified207 (G:=G)).ct16022, (verified208 (G:=G)).ct16048, (verified208 (G:=G)).ct16070, (verified208 (G:=G)).ct16092, (verified208 (G:=G)).ct16097, (verified208 (G:=G)).ct16102⟩

end SevenDirections.Certified
