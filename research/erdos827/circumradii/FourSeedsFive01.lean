import FourSeedCore

/-! Integer combinations of paired-edge rows that violate separation. -/
namespace SevenDirections.Seeds

variable {G : Type*} [AddCommGroup G]

theorem five12 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 4 1 3)
    (h2 : paired m.e 1 5 0 3)
    (h3 : paired m.e 4 6 0 3)
    (h4 : paired m.e 5 6 0 3) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 4 1 3 +
        (1 : ℤ) • sideSum m.e 1 5 0 3 +
        (-1 : ℤ) • sideSum m.e 4 6 0 3 +
        (1 : ℤ) • sideSum m.e 5 6 0 3 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 0, m.symm 5 3, m.symm 6 0, m.symm 6 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five13 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 3 1 5)
    (h2 : paired m.e 1 4 0 5)
    (h3 : paired m.e 3 5 0 4)
    (h4 : paired m.e 4 5 1 3) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 3 1 5 +
        (1 : ℤ) • sideSum m.e 1 4 0 5 +
        (-1 : ℤ) • sideSum m.e 3 5 0 4 +
        (1 : ℤ) • sideSum m.e 4 5 1 3 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 3 0, m.symm 3 1, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five14 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 5 1 3)
    (h2 : paired m.e 1 6 0 3)
    (h3 : paired m.e 4 6 0 3)
    (h4 : paired m.e 4 5 1 3) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 5 1 3 +
        (1 : ℤ) • sideSum m.e 1 6 0 3 +
        (-1 : ℤ) • sideSum m.e 4 6 0 3 +
        (1 : ℤ) • sideSum m.e 4 5 1 3 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 1, m.symm 5 3, m.symm 6 0, m.symm 6 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five15 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 5 1 4)
    (h2 : paired m.e 1 6 0 4)
    (h3 : paired m.e 3 6 0 4)
    (h4 : paired m.e 3 5 1 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 5 1 4 +
        (1 : ℤ) • sideSum m.e 1 6 0 4 +
        (-1 : ℤ) • sideSum m.e 3 6 0 4 +
        (1 : ℤ) • sideSum m.e 3 5 1 4 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 3 0, m.symm 3 1, m.symm 5 1, m.symm 5 4, m.symm 6 0, m.symm 6 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five16 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 2 3 4)
    (h2 : paired m.e 1 3 2 4)
    (h3 : paired m.e 2 5 1 4)
    (h4 : paired m.e 3 5 1 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 2 3 4 +
        (1 : ℤ) • sideSum m.e 1 3 2 4 +
        (-1 : ℤ) • sideSum m.e 2 5 1 4 +
        (1 : ℤ) • sideSum m.e 3 5 1 4 := by
      unfold sideSum
      rw [m.symm 2 1, m.symm 3 1, m.symm 3 2, m.symm 5 1, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five17 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 2 3 4)
    (h2 : paired m.e 1 4 2 3)
    (h3 : paired m.e 2 5 1 3)
    (h4 : paired m.e 4 5 1 3) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 2 3 4 +
        (1 : ℤ) • sideSum m.e 1 4 2 3 +
        (-1 : ℤ) • sideSum m.e 2 5 1 3 +
        (1 : ℤ) • sideSum m.e 4 5 1 3 := by
      unfold sideSum
      rw [m.symm 2 1, m.symm 4 1, m.symm 4 2, m.symm 4 3, m.symm 5 1, m.symm 5 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five18 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 2 3 4)
    (h2 : paired m.e 2 4 1 3)
    (h3 : paired m.e 1 5 2 3)
    (h4 : paired m.e 4 5 2 3) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 2 3 4 +
        (-1 : ℤ) • sideSum m.e 2 4 1 3 +
        (1 : ℤ) • sideSum m.e 1 5 2 3 +
        (-1 : ℤ) • sideSum m.e 4 5 2 3 := by
      unfold sideSum
      rw [m.symm 2 1, m.symm 4 1, m.symm 4 2, m.symm 4 3, m.symm 5 2, m.symm 5 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five19 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 2 3 4)
    (h2 : paired m.e 1 5 3 4)
    (h3 : paired m.e 2 6 3 4)
    (h4 : paired m.e 5 6 3 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 2 3 4 +
        (1 : ℤ) • sideSum m.e 1 5 3 4 +
        (-1 : ℤ) • sideSum m.e 2 6 3 4 +
        (1 : ℤ) • sideSum m.e 5 6 3 4 := by
      unfold sideSum
      rw [m.symm 5 3, m.symm 5 4, m.symm 6 3, m.symm 6 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five20 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 2 3 0 4)
    (h2 : paired m.e 0 5 2 4)
    (h3 : paired m.e 1 2 4 5)
    (h4 : paired m.e 3 5 1 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (1 : ℤ) • sideSum m.e 2 3 0 4 +
        (-1 : ℤ) • sideSum m.e 0 5 2 4 +
        (1 : ℤ) • sideSum m.e 1 2 4 5 +
        (1 : ℤ) • sideSum m.e 3 5 1 4 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 3 0, m.symm 3 1, m.symm 5 1, m.symm 5 2, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five21 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 2 4 0 3)
    (h2 : paired m.e 0 5 2 3)
    (h3 : paired m.e 1 2 3 5)
    (h4 : paired m.e 4 5 1 3) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (-1 : ℤ) • sideSum m.e 0 5 2 3 +
        (1 : ℤ) • sideSum m.e 1 2 3 5 +
        (1 : ℤ) • sideSum m.e 4 5 1 3 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 1, m.symm 5 2, m.symm 5 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five22 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 2 4 0 3)
    (h2 : paired m.e 2 5 0 3)
    (h3 : paired m.e 0 4 3 5)
    (h4 : paired m.e 1 5 3 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (-1 : ℤ) • sideSum m.e 2 5 0 3 +
        (-1 : ℤ) • sideSum m.e 0 4 3 5 +
        (1 : ℤ) • sideSum m.e 1 5 3 4 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 4 0, m.symm 4 3, m.symm 5 0, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem five23 (m : Model G)
    (h0 : paired m.e 0 1 2 4)
    (h1 : paired m.e 0 2 3 5)
    (h2 : paired m.e 4 5 0 3)
    (h3 : paired m.e 1 5 3 4)
    (h4 : paired m.e 2 4 3 5) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 4 +
        (-1 : ℤ) • sideSum m.e 0 2 3 5 +
        (-1 : ℤ) • sideSum m.e 4 5 0 3 +
        (1 : ℤ) • sideSum m.e 1 5 3 4 +
        (-1 : ℤ) • sideSum m.e 2 4 3 5 := by
      unfold sideSum
      rw [m.symm 4 0, m.symm 4 3, m.symm 5 0, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

end SevenDirections.Seeds
#print axioms SevenDirections.Seeds.five12
#print axioms SevenDirections.Seeds.five13
#print axioms SevenDirections.Seeds.five14
#print axioms SevenDirections.Seeds.five15
#print axioms SevenDirections.Seeds.five16
#print axioms SevenDirections.Seeds.five17
#print axioms SevenDirections.Seeds.five18
#print axioms SevenDirections.Seeds.five19
#print axioms SevenDirections.Seeds.five20
#print axioms SevenDirections.Seeds.five21
#print axioms SevenDirections.Seeds.five22
#print axioms SevenDirections.Seeds.five23
