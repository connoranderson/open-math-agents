import FourModel

/-! Integer relations among paired chord directions force an excluded quadrilateral. -/
namespace SevenDirections.Seeds

variable {G : Type*} [AddCommGroup G]

def sideSum (e : I → I → G) (a b c d : I) : G := e a c + e a d - e b c - e b d

theorem vanishes {e : I → I → G} {a b c d : I} (h : paired e a b c d) :
    sideSum e a b c d = 0 := h

theorem swap_first {e : I → I → G} {a b c d : I} (h : paired e a b c d) :
    paired e b a c d := by
  unfold paired at *
  rw [← neg_eq_zero, ← h]
  abel

theorem swap_last {e : I → I → G} {a b c d : I} (h : paired e a b c d) :
    paired e a b d c := by
  unfold paired at *
  rw [← h]
  abel

end SevenDirections.Seeds
#print axioms SevenDirections.Seeds.swap_first
#print axioms SevenDirections.Seeds.swap_last
