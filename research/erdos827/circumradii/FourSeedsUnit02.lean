import FourSeedCore

/-! Integer combinations of paired-edge rows that violate separation. -/
namespace SevenDirections.Seeds

variable {G : Type*} [AddCommGroup G]

theorem unit24 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 3) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 3 +
        (-1 : ℤ) • sideSum m.e 0 1 2 4 := by
      unfold sideSum
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1]

theorem unit25 (m : Model G)
    (h0 : paired m.e 2 3 0 4)
    (h1 : paired m.e 2 3 1 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 2 3 0 4 +
        (-1 : ℤ) • sideSum m.e 2 3 1 4 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1]

theorem unit26 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit24 m h0 h1

theorem unit27 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit24 m h0 h1

theorem unit28 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit24 m h0 h1

theorem unit29 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit24 m h0 h1

theorem unit30 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit24 m h0 h1

theorem unit31 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit24 m h0 h1

theorem unit32 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4)
    (h2 : paired m.e 2 4 0 3)
    (h3 : paired m.e 2 4 1 3) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 1 2 3 +
        (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (-1 : ℤ) • sideSum m.e 2 4 1 3 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 4 0, m.symm 4 1, m.symm 4 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3]

theorem unit33 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit24 m h0 h1

theorem unit34 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit24 m h0 h1

theorem unit35 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit24 m h0 h1

end SevenDirections.Seeds
#print axioms SevenDirections.Seeds.unit24
#print axioms SevenDirections.Seeds.unit25
#print axioms SevenDirections.Seeds.unit26
#print axioms SevenDirections.Seeds.unit27
#print axioms SevenDirections.Seeds.unit28
#print axioms SevenDirections.Seeds.unit29
#print axioms SevenDirections.Seeds.unit30
#print axioms SevenDirections.Seeds.unit31
#print axioms SevenDirections.Seeds.unit32
#print axioms SevenDirections.Seeds.unit33
#print axioms SevenDirections.Seeds.unit34
#print axioms SevenDirections.Seeds.unit35
