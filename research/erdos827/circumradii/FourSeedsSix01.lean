import FourSeedCore

/-! Integer combinations of paired-edge rows that violate separation. -/
namespace SevenDirections.Seeds

variable {G : Type*} [AddCommGroup G]

theorem six12 (m : Model G)
    (h0 : paired m.e 1 3 2 5)
    (h1 : paired m.e 4 5 0 2)
    (h2 : paired m.e 0 1 2 3)
    (h3 : paired m.e 0 3 1 4)
    (h4 : paired m.e 0 5 3 4)
    (h5 : paired m.e 2 4 3 5)
    (h6 : paired m.e 0 2 1 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 1 3 2 5 +
        (1 : ℤ) • sideSum m.e 4 5 0 2 +
        (1 : ℤ) • sideSum m.e 0 1 2 3 +
        (-1 : ℤ) • sideSum m.e 0 3 1 4 +
        (-1 : ℤ) • sideSum m.e 0 5 3 4 +
        (1 : ℤ) • sideSum m.e 2 4 3 5 +
        (1 : ℤ) • sideSum m.e 0 2 1 4 := by
      unfold sideSum
      rw [m.symm 2 1, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem six13 (m : Model G)
    (h0 : paired m.e 1 5 0 3)
    (h1 : paired m.e 0 5 1 2)
    (h2 : paired m.e 0 1 4 5)
    (h3 : paired m.e 0 2 1 4)
    (h4 : paired m.e 4 5 0 2)
    (h5 : paired m.e 2 4 1 5)
    (h6 : paired m.e 3 5 2 4)
    (h7 : paired m.e 0 3 1 4) : False := by
  apply m.separate (a := 0) (b := 3) (c := 2) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 1 5 0 3 +
        (1 : ℤ) • sideSum m.e 0 5 1 2 +
        (-1 : ℤ) • sideSum m.e 0 1 4 5 +
        (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (1 : ℤ) • sideSum m.e 4 5 0 2 +
        (1 : ℤ) • sideSum m.e 2 4 1 5 +
        (-1 : ℤ) • sideSum m.e 3 5 2 4 +
        (-1 : ℤ) • sideSum m.e 0 3 1 4 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 1, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7]

theorem six14 (m : Model G)
    (h0 : paired m.e 4 5 1 3)
    (h1 : paired m.e 0 4 2 3)
    (h2 : paired m.e 3 5 0 4)
    (h3 : paired m.e 0 5 1 2)
    (h4 : paired m.e 4 5 0 2)
    (h5 : paired m.e 0 4 1 5)
    (h6 : paired m.e 0 3 1 4) : False := by
  apply m.separate (a := 0) (b := 3) (c := 1) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 4 5 1 3 +
        (-1 : ℤ) • sideSum m.e 0 4 2 3 +
        (1 : ℤ) • sideSum m.e 3 5 0 4 +
        (1 : ℤ) • sideSum m.e 0 5 1 2 +
        (-1 : ℤ) • sideSum m.e 4 5 0 2 +
        (-1 : ℤ) • sideSum m.e 0 4 1 5 +
        (1 : ℤ) • sideSum m.e 0 3 1 4 := by
      unfold sideSum
      rw [m.symm 3 0, m.symm 3 1, m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem six15 (m : Model G)
    (h0 : paired m.e 4 5 0 2)
    (h1 : paired m.e 1 3 4 5)
    (h2 : paired m.e 0 4 2 3)
    (h3 : paired m.e 0 3 1 4)
    (h4 : paired m.e 0 2 1 4)
    (h5 : paired m.e 1 4 2 3)
    (h6 : paired m.e 0 5 3 4)
    (h7 : paired m.e 2 4 1 5) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 4 5 0 2 +
        (1 : ℤ) • sideSum m.e 1 3 4 5 +
        (1 : ℤ) • sideSum m.e 0 4 2 3 +
        (-1 : ℤ) • sideSum m.e 0 3 1 4 +
        (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 1 4 2 3 +
        (-1 : ℤ) • sideSum m.e 0 5 3 4 +
        (1 : ℤ) • sideSum m.e 2 4 1 5 := by
      unfold sideSum
      rw [m.symm 2 1, m.symm 3 1, m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7]

theorem six16 (m : Model G)
    (h0 : paired m.e 0 2 1 4)
    (h1 : paired m.e 1 4 0 5)
    (h2 : paired m.e 1 5 0 3)
    (h3 : paired m.e 0 3 1 4)
    (h4 : paired m.e 4 5 0 2)
    (h5 : paired m.e 3 5 0 4)
    (h6 : paired m.e 2 5 1 3) : False := by
  apply m.separate (a := 0) (b := 2) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 1 4 0 5 +
        (1 : ℤ) • sideSum m.e 1 5 0 3 +
        (1 : ℤ) • sideSum m.e 0 3 1 4 +
        (-1 : ℤ) • sideSum m.e 4 5 0 2 +
        (1 : ℤ) • sideSum m.e 3 5 0 4 +
        (-1 : ℤ) • sideSum m.e 2 5 1 3 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 4 0, m.symm 4 2, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem six17 (m : Model G)
    (h0 : paired m.e 0 3 1 4)
    (h1 : paired m.e 1 5 3 4)
    (h2 : paired m.e 0 5 1 2)
    (h3 : paired m.e 2 3 0 5)
    (h4 : paired m.e 3 5 2 4)
    (h5 : paired m.e 1 2 3 5)
    (h6 : paired m.e 3 5 0 1) : False := by
  apply m.separate (a := 0) (b := 1) (c := 4) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 3 1 4 +
        (-1 : ℤ) • sideSum m.e 1 5 3 4 +
        (-1 : ℤ) • sideSum m.e 0 5 1 2 +
        (1 : ℤ) • sideSum m.e 2 3 0 5 +
        (1 : ℤ) • sideSum m.e 3 5 2 4 +
        (1 : ℤ) • sideSum m.e 1 2 3 5 +
        (1 : ℤ) • sideSum m.e 3 5 0 1 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem six18 (m : Model G)
    (h0 : paired m.e 0 1 4 5)
    (h1 : paired m.e 2 5 1 3)
    (h2 : paired m.e 1 2 0 5)
    (h3 : paired m.e 0 2 3 5)
    (h4 : paired m.e 1 4 2 3)
    (h5 : paired m.e 0 1 2 3)
    (h6 : paired m.e 4 5 0 3)
    (h7 : paired m.e 0 2 1 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 4) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 4 5 +
        (-1 : ℤ) • sideSum m.e 2 5 1 3 +
        (1 : ℤ) • sideSum m.e 1 2 0 5 +
        (-1 : ℤ) • sideSum m.e 0 2 3 5 +
        (1 : ℤ) • sideSum m.e 1 4 2 3 +
        (1 : ℤ) • sideSum m.e 0 1 2 3 +
        (1 : ℤ) • sideSum m.e 4 5 0 3 +
        (-1 : ℤ) • sideSum m.e 0 2 1 4 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7]

theorem six19 (m : Model G)
    (h0 : paired m.e 2 4 3 5)
    (h1 : paired m.e 1 5 3 4)
    (h2 : paired m.e 0 3 1 4)
    (h3 : paired m.e 0 3 2 5)
    (h4 : paired m.e 1 2 0 5)
    (h5 : paired m.e 4 5 0 3) : False := by
  apply m.separate (a := 1) (b := 3) (c := 4) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 2 4 3 5 +
        (1 : ℤ) • sideSum m.e 1 5 3 4 +
        (1 : ℤ) • sideSum m.e 0 3 1 4 +
        (-1 : ℤ) • sideSum m.e 0 3 2 5 +
        (-1 : ℤ) • sideSum m.e 1 2 0 5 +
        (-1 : ℤ) • sideSum m.e 4 5 0 3 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 3, m.symm 5 0, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5]

theorem six20 (m : Model G)
    (h0 : paired m.e 3 4 2 5)
    (h1 : paired m.e 2 5 0 4)
    (h2 : paired m.e 2 3 0 5)
    (h3 : paired m.e 2 5 1 3)
    (h4 : paired m.e 4 5 1 2)
    (h5 : paired m.e 0 4 1 5)
    (h6 : paired m.e 0 2 1 4)
    (h7 : paired m.e 4 5 0 3) : False := by
  apply m.separate (a := 0) (b := 4) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 3 4 2 5 +
        (1 : ℤ) • sideSum m.e 2 5 0 4 +
        (-1 : ℤ) • sideSum m.e 2 3 0 5 +
        (1 : ℤ) • sideSum m.e 2 5 1 3 +
        (-1 : ℤ) • sideSum m.e 4 5 1 2 +
        (-1 : ℤ) • sideSum m.e 0 4 1 5 +
        (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 4 5 0 3 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7]

theorem six21 (m : Model G)
    (h0 : paired m.e 0 3 1 4)
    (h1 : paired m.e 2 3 0 5)
    (h2 : paired m.e 3 5 0 1)
    (h3 : paired m.e 2 5 0 4)
    (h4 : paired m.e 3 4 2 5)
    (h5 : paired m.e 0 2 1 4)
    (h6 : paired m.e 2 5 1 3)
    (h7 : paired m.e 4 5 0 3) : False := by
  apply m.separate (a := 0) (b := 2) (c := 4) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 3 1 4 +
        (1 : ℤ) • sideSum m.e 2 3 0 5 +
        (1 : ℤ) • sideSum m.e 3 5 0 1 +
        (-1 : ℤ) • sideSum m.e 2 5 0 4 +
        (1 : ℤ) • sideSum m.e 3 4 2 5 +
        (-1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 2 5 1 3 +
        (1 : ℤ) • sideSum m.e 4 5 0 3 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7]

theorem six22 (m : Model G)
    (h0 : paired m.e 2 3 0 5)
    (h1 : paired m.e 0 1 2 3)
    (h2 : paired m.e 1 4 3 5)
    (h3 : paired m.e 3 5 0 1)
    (h4 : paired m.e 0 3 1 4)
    (h5 : paired m.e 3 4 2 5)
    (h6 : paired m.e 2 5 0 4)
    (h7 : paired m.e 0 5 3 4)
    (h8 : paired m.e 0 2 1 4)
    (h9 : paired m.e 2 4 0 3)
    (h10 : paired m.e 0 5 1 2) : False := by
  apply m.separate (a := 1) (b := 3) (c := 2) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 2 3 0 5 +
        (1 : ℤ) • sideSum m.e 0 1 2 3 +
        (1 : ℤ) • sideSum m.e 1 4 3 5 +
        (1 : ℤ) • sideSum m.e 3 5 0 1 +
        (1 : ℤ) • sideSum m.e 0 3 1 4 +
        (1 : ℤ) • sideSum m.e 3 4 2 5 +
        (-1 : ℤ) • sideSum m.e 2 5 0 4 +
        (-1 : ℤ) • sideSum m.e 0 5 3 4 +
        (-2 : ℤ) • sideSum m.e 0 2 1 4 +
        (-2 : ℤ) • sideSum m.e 2 4 0 3 +
        (1 : ℤ) • sideSum m.e 0 5 1 2 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8, vanishes h9, vanishes h10]

theorem six23 (m : Model G)
    (h0 : paired m.e 3 4 0 5)
    (h1 : paired m.e 2 4 0 3)
    (h2 : paired m.e 2 4 1 5)
    (h3 : paired m.e 0 1 2 3)
    (h4 : paired m.e 0 3 1 4)
    (h5 : paired m.e 0 5 1 2)
    (h6 : paired m.e 1 4 3 5)
    (h7 : paired m.e 1 2 3 4)
    (h8 : paired m.e 0 1 4 5)
    (h9 : paired m.e 2 5 0 4) : False := by
  apply m.separate (a := 1) (b := 3) (c := 4) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 3 4 0 5 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (-1 : ℤ) • sideSum m.e 2 4 1 5 +
        (-1 : ℤ) • sideSum m.e 0 1 2 3 +
        (1 : ℤ) • sideSum m.e 0 3 1 4 +
        (-1 : ℤ) • sideSum m.e 0 5 1 2 +
        (-1 : ℤ) • sideSum m.e 1 4 3 5 +
        (1 : ℤ) • sideSum m.e 1 2 3 4 +
        (1 : ℤ) • sideSum m.e 0 1 4 5 +
        (1 : ℤ) • sideSum m.e 2 5 0 4 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8, vanishes h9]

end SevenDirections.Seeds
#print axioms SevenDirections.Seeds.six12
#print axioms SevenDirections.Seeds.six13
#print axioms SevenDirections.Seeds.six14
#print axioms SevenDirections.Seeds.six15
#print axioms SevenDirections.Seeds.six16
#print axioms SevenDirections.Seeds.six17
#print axioms SevenDirections.Seeds.six18
#print axioms SevenDirections.Seeds.six19
#print axioms SevenDirections.Seeds.six20
#print axioms SevenDirections.Seeds.six21
#print axioms SevenDirections.Seeds.six22
#print axioms SevenDirections.Seeds.six23
