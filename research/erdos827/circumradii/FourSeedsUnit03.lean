import FourSeedCore

/-! Integer combinations of paired-edge rows that violate separation. -/
namespace SevenDirections.Seeds

variable {G : Type*} [AddCommGroup G]

theorem unit36 (m : Model G)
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

theorem unit37 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit36 m h0 h1

theorem unit38 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit36 m h0 h1

theorem unit39 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit36 m h0 h1

theorem unit40 (m : Model G)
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

theorem unit41 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit36 m h0 h1

theorem unit42 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit36 m h0 h1

theorem unit43 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit36 m h0 h1

theorem unit44 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit36 m h0 h1

theorem unit45 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit36 m h0 h1

theorem unit46 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit36 m h0 h1

theorem unit47 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit36 m h0 h1

end SevenDirections.Seeds
#print axioms SevenDirections.Seeds.unit36
#print axioms SevenDirections.Seeds.unit37
#print axioms SevenDirections.Seeds.unit38
#print axioms SevenDirections.Seeds.unit39
#print axioms SevenDirections.Seeds.unit40
#print axioms SevenDirections.Seeds.unit41
#print axioms SevenDirections.Seeds.unit42
#print axioms SevenDirections.Seeds.unit43
#print axioms SevenDirections.Seeds.unit44
#print axioms SevenDirections.Seeds.unit45
#print axioms SevenDirections.Seeds.unit46
#print axioms SevenDirections.Seeds.unit47
