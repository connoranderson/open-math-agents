import FourSeedCore

/-! Integer combinations of paired-edge rows that violate separation. -/
namespace SevenDirections.Seeds

variable {G : Type*} [AddCommGroup G]

theorem unit12 (m : Model G)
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

theorem unit13 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit12 m h0 h1

theorem unit14 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit12 m h0 h1

theorem unit15 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit12 m h0 h1

theorem unit16 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit12 m h0 h1

theorem unit17 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit12 m h0 h1

theorem unit18 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit12 m h0 h1

theorem unit19 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit12 m h0 h1

theorem unit20 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit12 m h0 h1

theorem unit21 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit12 m h0 h1

theorem unit22 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit12 m h0 h1

theorem unit23 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 1 2 4) : False := by
  exact unit12 m h0 h1

end SevenDirections.Seeds
#print axioms SevenDirections.Seeds.unit12
#print axioms SevenDirections.Seeds.unit13
#print axioms SevenDirections.Seeds.unit14
#print axioms SevenDirections.Seeds.unit15
#print axioms SevenDirections.Seeds.unit16
#print axioms SevenDirections.Seeds.unit17
#print axioms SevenDirections.Seeds.unit18
#print axioms SevenDirections.Seeds.unit19
#print axioms SevenDirections.Seeds.unit20
#print axioms SevenDirections.Seeds.unit21
#print axioms SevenDirections.Seeds.unit22
#print axioms SevenDirections.Seeds.unit23
