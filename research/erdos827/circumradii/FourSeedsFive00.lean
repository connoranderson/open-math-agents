import FourSeedCore

/-! Integer combinations of paired-edge rows that violate separation. -/
namespace SevenDirections.Seeds

variable {G : Type*} [AddCommGroup G]

theorem five0 (m : Model G)
    (h0 : paired m.e 0 3 2 4)
    (h1 : paired m.e 0 5 3 4)
    (h2 : paired m.e 1 3 2 4)
    (h3 : paired m.e 1 5 3 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 3 2 4 +
        (-1 : ℤ) • sideSum m.e 0 5 3 4 +
        (-1 : ℤ) • sideSum m.e 1 3 2 4 +
        (1 : ℤ) • sideSum m.e 1 5 3 4 := by
      unfold sideSum
      rw [m.symm 3 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3]

theorem five1 (m : Model G)
    (h0 : paired m.e 0 5 2 4)
    (h1 : paired m.e 0 6 3 4)
    (h2 : paired m.e 1 5 2 4)
    (h3 : paired m.e 1 6 3 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 5 2 4 +
        (-1 : ℤ) • sideSum m.e 0 6 3 4 +
        (-1 : ℤ) • sideSum m.e 1 5 2 4 +
        (1 : ℤ) • sideSum m.e 1 6 3 4 := by
      unfold sideSum
      rw [m.symm 5 2, m.symm 5 4, m.symm 6 3, m.symm 6 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3]

theorem five2 (m : Model G)
    (h0 : paired m.e 0 2 1 4)
    (h1 : paired m.e 0 1 3 4)
    (h2 : paired m.e 1 5 0 4)
    (h3 : paired m.e 2 5 0 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 0 1 3 4 +
        (-1 : ℤ) • sideSum m.e 1 5 0 4 +
        (1 : ℤ) • sideSum m.e 2 5 0 4 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 5 0, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3]

theorem five3 (m : Model G)
    (h0 : paired m.e 1 3 0 4)
    (h1 : paired m.e 1 5 0 4)
    (h2 : paired m.e 2 5 0 4)
    (h3 : paired m.e 2 3 1 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 1 3 0 4 +
        (-1 : ℤ) • sideSum m.e 1 5 0 4 +
        (1 : ℤ) • sideSum m.e 2 5 0 4 +
        (-1 : ℤ) • sideSum m.e 2 3 1 4 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 5 0, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3]

theorem five4 (m : Model G)
    (h0 : paired m.e 0 1 3 5)
    (h1 : paired m.e 0 6 2 5)
    (h2 : paired m.e 1 4 2 5)
    (h3 : paired m.e 4 6 2 5) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 1 3 5 +
        (1 : ℤ) • sideSum m.e 0 6 2 5 +
        (-1 : ℤ) • sideSum m.e 1 4 2 5 +
        (-1 : ℤ) • sideSum m.e 4 6 2 5 := by
      unfold sideSum
      rw [m.symm 4 2, m.symm 6 2, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3]

theorem five5 (m : Model G)
    (h0 : paired m.e 0 2 1 3)
    (h1 : paired m.e 0 1 2 4)
    (h2 : paired m.e 1 4 0 3)
    (h3 : paired m.e 2 5 1 3)
    (h4 : paired m.e 4 5 1 3) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 2 1 3 +
        (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (1 : ℤ) • sideSum m.e 1 4 0 3 +
        (-1 : ℤ) • sideSum m.e 2 5 1 3 +
        (1 : ℤ) • sideSum m.e 4 5 1 3 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 1, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 1, m.symm 5 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five6 (m : Model G)
    (h0 : paired m.e 0 2 1 3)
    (h1 : paired m.e 0 1 2 4)
    (h2 : paired m.e 1 5 0 3)
    (h3 : paired m.e 4 5 0 3)
    (h4 : paired m.e 2 4 1 3) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 2 1 3 +
        (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (1 : ℤ) • sideSum m.e 1 5 0 3 +
        (-1 : ℤ) • sideSum m.e 4 5 0 3 +
        (-1 : ℤ) • sideSum m.e 2 4 1 3 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 1, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 0, m.symm 5 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five7 (m : Model G)
    (h0 : paired m.e 0 2 1 3)
    (h1 : paired m.e 0 4 1 2)
    (h2 : paired m.e 2 5 1 3)
    (h3 : paired m.e 1 4 2 5)
    (h4 : paired m.e 1 5 3 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 2 1 3 +
        (1 : ℤ) • sideSum m.e 0 4 1 2 +
        (-1 : ℤ) • sideSum m.e 2 5 1 3 +
        (-1 : ℤ) • sideSum m.e 1 4 2 5 +
        (1 : ℤ) • sideSum m.e 1 5 3 4 := by
      unfold sideSum
      rw [m.symm 2 1, m.symm 4 1, m.symm 4 2, m.symm 5 1, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five8 (m : Model G)
    (h0 : paired m.e 0 2 1 3)
    (h1 : paired m.e 1 4 0 3)
    (h2 : paired m.e 0 5 2 4)
    (h3 : paired m.e 2 4 1 3)
    (h4 : paired m.e 1 5 2 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 2 1 3 +
        (1 : ℤ) • sideSum m.e 1 4 0 3 +
        (1 : ℤ) • sideSum m.e 0 5 2 4 +
        (-1 : ℤ) • sideSum m.e 2 4 1 3 +
        (-1 : ℤ) • sideSum m.e 1 5 2 4 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 1, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 2, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five9 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 3 1 4)
    (h2 : paired m.e 1 5 0 4)
    (h3 : paired m.e 2 3 0 4)
    (h4 : paired m.e 2 5 0 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 3 1 4 +
        (1 : ℤ) • sideSum m.e 1 5 0 4 +
        (1 : ℤ) • sideSum m.e 2 3 0 4 +
        (-1 : ℤ) • sideSum m.e 2 5 0 4 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 3 0, m.symm 3 1, m.symm 5 0, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five10 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 3 1 4)
    (h2 : paired m.e 1 5 0 4)
    (h3 : paired m.e 3 6 0 4)
    (h4 : paired m.e 5 6 0 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 3 1 4 +
        (1 : ℤ) • sideSum m.e 1 5 0 4 +
        (-1 : ℤ) • sideSum m.e 3 6 0 4 +
        (1 : ℤ) • sideSum m.e 5 6 0 4 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 3 0, m.symm 3 1, m.symm 5 0, m.symm 5 4, m.symm 6 0, m.symm 6 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five11 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 4 1 3)
    (h2 : paired m.e 1 5 0 3)
    (h3 : paired m.e 2 4 0 3)
    (h4 : paired m.e 2 5 0 3) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 4 1 3 +
        (1 : ℤ) • sideSum m.e 1 5 0 3 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (-1 : ℤ) • sideSum m.e 2 5 0 3 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 0, m.symm 5 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

end SevenDirections.Seeds
#print axioms SevenDirections.Seeds.five0
#print axioms SevenDirections.Seeds.five1
#print axioms SevenDirections.Seeds.five2
#print axioms SevenDirections.Seeds.five3
#print axioms SevenDirections.Seeds.five4
#print axioms SevenDirections.Seeds.five5
#print axioms SevenDirections.Seeds.five6
#print axioms SevenDirections.Seeds.five7
#print axioms SevenDirections.Seeds.five8
#print axioms SevenDirections.Seeds.five9
#print axioms SevenDirections.Seeds.five10
#print axioms SevenDirections.Seeds.five11
