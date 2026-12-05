import FourSeedCore

/-! Integer combinations of paired-edge rows that violate separation. -/
namespace SevenDirections.Seeds

variable {G : Type*} [AddCommGroup G]

theorem unit48 (m : Model G)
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

theorem unit49 (m : Model G)
    (h0 : paired m.e 0 2 1 4)
    (h1 : paired m.e 0 3 1 4)
    (h2 : paired m.e 2 3 0 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 0 3 1 4 +
        (1 : ℤ) • sideSum m.e 2 3 0 4 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2]

theorem unit50 (m : Model G)
    (h0 : paired m.e 0 2 1 4)
    (h1 : paired m.e 0 3 1 4)
    (h2 : paired m.e 2 3 0 4) : False := by
  exact unit49 m h0 h1 h2

theorem unit51 (m : Model G)
    (h0 : paired m.e 0 2 1 4)
    (h1 : paired m.e 0 3 1 4)
    (h2 : paired m.e 2 3 0 4) : False := by
  exact unit49 m h0 h1 h2

theorem unit52 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 2 1 4)
    (h2 : paired m.e 2 4 0 3)
    (h3 : paired m.e 1 4 2 3) : False := by
  apply m.separate (a := 0) (b := 2) (c := 1) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 1 2 3 +
        (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (-1 : ℤ) • sideSum m.e 1 4 2 3 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 4 0, m.symm 4 2, m.symm 4 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3]

theorem unit53 (m : Model G)
    (h0 : paired m.e 0 2 1 4)
    (h1 : paired m.e 0 3 1 4)
    (h2 : paired m.e 2 4 0 3)
    (h3 : paired m.e 3 4 1 2) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 0 3 1 4 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (-1 : ℤ) • sideSum m.e 3 4 1 2 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 4 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3]

theorem unit54 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 3 2 4)
    (h2 : paired m.e 1 3 2 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 3) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 3 +
        (-1 : ℤ) • sideSum m.e 0 3 2 4 +
        (1 : ℤ) • sideSum m.e 1 3 2 4 := by
      unfold sideSum
      rw [m.symm 3 2]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2]

theorem unit55 (m : Model G)
    (h0 : paired m.e 0 2 1 4)
    (h1 : paired m.e 0 4 1 3)
    (h2 : paired m.e 2 4 1 3) : False := by
  apply m.separate (a := 0) (b := 2) (c := 3) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 2 1 4 +
        (1 : ℤ) • sideSum m.e 0 4 1 3 +
        (-1 : ℤ) • sideSum m.e 2 4 1 3 := by
      unfold sideSum
      rw [m.symm 2 1, m.symm 4 1, m.symm 4 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2]

theorem unit56 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 0 2 1 4)
    (h2 : paired m.e 2 4 0 3)
    (h3 : paired m.e 1 4 2 3) : False := by
  exact unit52 m h0 h1 h2 h3

theorem unit57 (m : Model G)
    (h0 : paired m.e 0 2 1 4)
    (h1 : paired m.e 0 4 1 3)
    (h2 : paired m.e 3 4 0 2)
    (h3 : paired m.e 2 3 1 4) : False := by
  apply m.separate (a := 1) (b := 2) (c := 3) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 2 1 4 +
        (1 : ℤ) • sideSum m.e 0 4 1 3 +
        (-1 : ℤ) • sideSum m.e 3 4 0 2 +
        (-1 : ℤ) • sideSum m.e 2 3 1 4 := by
      unfold sideSum
      rw [m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 4 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3]

theorem unit58 (m : Model G)
    (h0 : paired m.e 1 3 0 4)
    (h1 : paired m.e 4 6 1 3)
    (h2 : paired m.e 3 5 1 6)
    (h3 : paired m.e 1 6 0 4)
    (h4 : paired m.e 4 5 1 6) : False := by
  apply m.separate (a := 0) (b := 1) (c := 3) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 1 3 0 4 +
        (-1 : ℤ) • sideSum m.e 4 6 1 3 +
        (-1 : ℤ) • sideSum m.e 3 5 1 6 +
        (1 : ℤ) • sideSum m.e 1 6 0 4 +
        (1 : ℤ) • sideSum m.e 4 5 1 6 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 3 0, m.symm 3 1, m.symm 4 1, m.symm 4 3, m.symm 5 1, m.symm 6 0, m.symm 6 1, m.symm 6 3, m.symm 6 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem unit59 (m : Model G)
    (h0 : paired m.e 5 6 3 4)
    (h1 : paired m.e 0 1 4 6)
    (h2 : paired m.e 3 6 0 4)
    (h3 : paired m.e 0 5 1 4)
    (h4 : paired m.e 1 3 0 6) : False := by
  apply m.separate (a := 1) (b := 3) (c := 4) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 5 6 3 4 +
        (-1 : ℤ) • sideSum m.e 0 1 4 6 +
        (-1 : ℤ) • sideSum m.e 3 6 0 4 +
        (1 : ℤ) • sideSum m.e 0 5 1 4 +
        (-1 : ℤ) • sideSum m.e 1 3 0 6 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 3 0, m.symm 5 1, m.symm 5 3, m.symm 5 4, m.symm 6 0, m.symm 6 3, m.symm 6 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

end SevenDirections.Seeds
#print axioms SevenDirections.Seeds.unit48
#print axioms SevenDirections.Seeds.unit49
#print axioms SevenDirections.Seeds.unit50
#print axioms SevenDirections.Seeds.unit51
#print axioms SevenDirections.Seeds.unit52
#print axioms SevenDirections.Seeds.unit53
#print axioms SevenDirections.Seeds.unit54
#print axioms SevenDirections.Seeds.unit55
#print axioms SevenDirections.Seeds.unit56
#print axioms SevenDirections.Seeds.unit57
#print axioms SevenDirections.Seeds.unit58
#print axioms SevenDirections.Seeds.unit59
