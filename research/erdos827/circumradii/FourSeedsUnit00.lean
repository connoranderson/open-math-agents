import FourSeedCore

/-! Integer combinations of paired-edge rows that violate separation. -/
namespace SevenDirections.Seeds

variable {G : Type*} [AddCommGroup G]

theorem unit0 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 1 3 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 1 3 4 := by
      unfold sideSum
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1]

theorem unit1 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 1 3 4) : False := by
  exact unit0 m h0 h1

theorem unit2 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 1 3 4) : False := by
  exact unit0 m h0 h1

theorem unit3 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 1 3 4) : False := by
  exact unit0 m h0 h1

theorem unit4 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 1 3 4) : False := by
  exact unit0 m h0 h1

theorem unit5 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 1 3 4) : False := by
  exact unit0 m h0 h1

theorem unit6 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 2 3 4)
    (h2 : paired m.e 1 2 3 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 2 3 4 +
        (1 : ℤ) • sideSum m.e 1 2 3 4 := by
      unfold sideSum
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2]

theorem unit7 (m : Model G)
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

theorem unit8 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit7 m h0 h1

theorem unit9 (m : Model G)
    (h0 : paired m.e 0 3 1 4)
    (h1 : paired m.e 0 2 3 4)
    (h2 : paired m.e 2 3 1 4) : False := by
  apply m.separate (a := 0) (b := 2) (c := 1) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 3 1 4 +
        (-1 : ℤ) • sideSum m.e 0 2 3 4 +
        (-1 : ℤ) • sideSum m.e 2 3 1 4 := by
      unfold sideSum
      rw [m.symm 2 1, m.symm 3 1]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2]

theorem unit10 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit7 m h0 h1

theorem unit11 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit7 m h0 h1

end SevenDirections.Seeds
#print axioms SevenDirections.Seeds.unit0
#print axioms SevenDirections.Seeds.unit1
#print axioms SevenDirections.Seeds.unit2
#print axioms SevenDirections.Seeds.unit3
#print axioms SevenDirections.Seeds.unit4
#print axioms SevenDirections.Seeds.unit5
#print axioms SevenDirections.Seeds.unit6
#print axioms SevenDirections.Seeds.unit7
#print axioms SevenDirections.Seeds.unit8
#print axioms SevenDirections.Seeds.unit9
#print axioms SevenDirections.Seeds.unit10
#print axioms SevenDirections.Seeds.unit11
