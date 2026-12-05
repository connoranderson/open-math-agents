import FourSeedCore

/-! Integer combinations of paired-edge rows that violate separation. -/
namespace SevenDirections.Seeds

variable {G : Type*} [AddCommGroup G]

theorem five24 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 2 4 5)
    (h2 : paired m.e 3 5 0 4)
    (h3 : paired m.e 1 5 3 4)
    (h4 : paired m.e 2 3 4 5) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 2 4 5 +
        (-1 : ℤ) • sideSum m.e 3 5 0 4 +
        (1 : ℤ) • sideSum m.e 1 5 3 4 +
        (-1 : ℤ) • sideSum m.e 2 3 4 5 := by
      unfold sideSum
      rw [m.symm 3 0, m.symm 5 0, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five25 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 3 4 5)
    (h2 : paired m.e 3 6 0 4)
    (h3 : paired m.e 5 6 0 4)
    (h4 : paired m.e 1 5 3 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 3 4 5 +
        (-1 : ℤ) • sideSum m.e 3 6 0 4 +
        (1 : ℤ) • sideSum m.e 5 6 0 4 +
        (1 : ℤ) • sideSum m.e 1 5 3 4 := by
      unfold sideSum
      rw [m.symm 3 0, m.symm 5 0, m.symm 5 3, m.symm 5 4, m.symm 6 0, m.symm 6 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five26 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 4 3 5)
    (h2 : paired m.e 4 6 0 3)
    (h3 : paired m.e 5 6 0 3)
    (h4 : paired m.e 1 5 3 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 4 3 5 +
        (-1 : ℤ) • sideSum m.e 4 6 0 3 +
        (1 : ℤ) • sideSum m.e 5 6 0 3 +
        (1 : ℤ) • sideSum m.e 1 5 3 4 := by
      unfold sideSum
      rw [m.symm 4 0, m.symm 4 3, m.symm 5 0, m.symm 5 3, m.symm 5 4, m.symm 6 0, m.symm 6 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five27 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 5 3 4)
    (h2 : paired m.e 3 5 1 4)
    (h3 : paired m.e 1 6 4 5)
    (h4 : paired m.e 3 6 4 5) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 5 3 4 +
        (1 : ℤ) • sideSum m.e 3 5 1 4 +
        (1 : ℤ) • sideSum m.e 1 6 4 5 +
        (-1 : ℤ) • sideSum m.e 3 6 4 5 := by
      unfold sideSum
      rw [m.symm 3 1, m.symm 5 1, m.symm 5 3, m.symm 5 4, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five28 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 5 3 4)
    (h2 : paired m.e 4 5 1 3)
    (h3 : paired m.e 1 6 3 5)
    (h4 : paired m.e 4 6 3 5) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 5 3 4 +
        (1 : ℤ) • sideSum m.e 4 5 1 3 +
        (1 : ℤ) • sideSum m.e 1 6 3 5 +
        (-1 : ℤ) • sideSum m.e 4 6 3 5 := by
      unfold sideSum
      rw [m.symm 4 1, m.symm 4 3, m.symm 5 1, m.symm 5 3, m.symm 5 4, m.symm 6 3, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five29 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 5 3 4)
    (h2 : paired m.e 1 6 3 4)
    (h3 : paired m.e 2 5 3 4)
    (h4 : paired m.e 2 6 3 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 5 3 4 +
        (1 : ℤ) • sideSum m.e 1 6 3 4 +
        (1 : ℤ) • sideSum m.e 2 5 3 4 +
        (-1 : ℤ) • sideSum m.e 2 6 3 4 := by
      unfold sideSum
      rw [m.symm 5 3, m.symm 5 4, m.symm 6 3, m.symm 6 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five30 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 3 5 0 4)
    (h2 : paired m.e 0 6 4 5)
    (h3 : paired m.e 3 6 1 4)
    (h4 : paired m.e 1 5 4 6) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 3 5 0 4 +
        (-1 : ℤ) • sideSum m.e 0 6 4 5 +
        (1 : ℤ) • sideSum m.e 3 6 1 4 +
        (1 : ℤ) • sideSum m.e 1 5 4 6 := by
      unfold sideSum
      rw [m.symm 3 0, m.symm 3 1, m.symm 5 0, m.symm 5 4, m.symm 6 1, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five31 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 4 5 0 3)
    (h2 : paired m.e 0 6 3 5)
    (h3 : paired m.e 4 6 1 3)
    (h4 : paired m.e 1 5 3 6) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 4 5 0 3 +
        (-1 : ℤ) • sideSum m.e 0 6 3 5 +
        (1 : ℤ) • sideSum m.e 4 6 1 3 +
        (1 : ℤ) • sideSum m.e 1 5 3 6 := by
      unfold sideSum
      rw [m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 0, m.symm 5 3, m.symm 6 1, m.symm 6 3, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five32 (m : Model G)
    (h0 : paired m.e 0 2 1 4)
    (h1 : paired m.e 1 2 0 5)
    (h2 : paired m.e 0 5 3 4)
    (h3 : paired m.e 1 4 3 5)
    (h4 : paired m.e 4 5 2 3) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 1 2 0 5 +
        (-1 : ℤ) • sideSum m.e 0 5 3 4 +
        (1 : ℤ) • sideSum m.e 1 4 3 5 +
        (1 : ℤ) • sideSum m.e 4 5 2 3 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 4 2, m.symm 4 3, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five33 (m : Model G)
    (h0 : paired m.e 0 2 1 4)
    (h1 : paired m.e 0 3 1 4)
    (h2 : paired m.e 2 5 0 4)
    (h3 : paired m.e 3 6 0 4)
    (h4 : paired m.e 5 6 0 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 0 3 1 4 +
        (1 : ℤ) • sideSum m.e 2 5 0 4 +
        (-1 : ℤ) • sideSum m.e 3 6 0 4 +
        (1 : ℤ) • sideSum m.e 5 6 0 4 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 5 0, m.symm 5 4, m.symm 6 0, m.symm 6 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five34 (m : Model G)
    (h0 : paired m.e 0 2 1 4)
    (h1 : paired m.e 0 3 1 5)
    (h2 : paired m.e 2 4 0 3)
    (h3 : paired m.e 3 5 0 2)
    (h4 : paired m.e 4 5 2 3) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 0 3 1 5 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (-1 : ℤ) • sideSum m.e 3 5 0 2 +
        (1 : ℤ) • sideSum m.e 4 5 2 3 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 2, m.symm 5 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five35 (m : Model G)
    (h0 : paired m.e 0 2 1 4)
    (h1 : paired m.e 0 3 1 5)
    (h2 : paired m.e 2 4 0 5)
    (h3 : paired m.e 3 5 0 4)
    (h4 : paired m.e 4 5 2 3) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 0 3 1 5 +
        (1 : ℤ) • sideSum m.e 2 4 0 5 +
        (-1 : ℤ) • sideSum m.e 3 5 0 4 +
        (1 : ℤ) • sideSum m.e 4 5 2 3 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

end SevenDirections.Seeds
#print axioms SevenDirections.Seeds.five24
#print axioms SevenDirections.Seeds.five25
#print axioms SevenDirections.Seeds.five26
#print axioms SevenDirections.Seeds.five27
#print axioms SevenDirections.Seeds.five28
#print axioms SevenDirections.Seeds.five29
#print axioms SevenDirections.Seeds.five30
#print axioms SevenDirections.Seeds.five31
#print axioms SevenDirections.Seeds.five32
#print axioms SevenDirections.Seeds.five33
#print axioms SevenDirections.Seeds.five34
#print axioms SevenDirections.Seeds.five35
