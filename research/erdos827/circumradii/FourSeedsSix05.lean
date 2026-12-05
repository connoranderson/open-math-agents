import FourSeedCore

/-! Integer combinations of paired-edge rows that violate separation. -/
namespace SevenDirections.Seeds

variable {G : Type*} [AddCommGroup G]

theorem six60 (m : Model G)
    (h0 : paired m.e 4 5 0 2)
    (h1 : paired m.e 2 4 0 3)
    (h2 : paired m.e 1 4 3 5)
    (h3 : paired m.e 0 2 1 4)
    (h4 : paired m.e 1 3 2 5)
    (h5 : paired m.e 0 5 1 2)
    (h6 : paired m.e 3 4 0 5) : False := by
  apply m.separate (a := 0) (b := 1) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 4 5 0 2 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (-1 : ℤ) • sideSum m.e 1 4 3 5 +
        (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (1 : ℤ) • sideSum m.e 1 3 2 5 +
        (-1 : ℤ) • sideSum m.e 0 5 1 2 +
        (1 : ℤ) • sideSum m.e 3 4 0 5 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 2, m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem six61 (m : Model G)
    (h0 : paired m.e 2 4 0 3)
    (h1 : paired m.e 3 5 0 1)
    (h2 : paired m.e 1 4 3 5)
    (h3 : paired m.e 2 5 1 3)
    (h4 : paired m.e 3 4 0 5)
    (h5 : paired m.e 0 2 3 5)
    (h6 : paired m.e 3 5 2 4)
    (h7 : paired m.e 2 3 1 4)
    (h8 : paired m.e 0 2 1 4)
    (h9 : paired m.e 0 1 2 3)
    (h10 : paired m.e 0 5 1 2) : False := by
  apply m.separate (a := 2) (b := 4) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (2 : ℤ) • sideSum m.e 2 4 0 3 +
        (1 : ℤ) • sideSum m.e 3 5 0 1 +
        (-1 : ℤ) • sideSum m.e 1 4 3 5 +
        (-1 : ℤ) • sideSum m.e 2 5 1 3 +
        (-1 : ℤ) • sideSum m.e 3 4 0 5 +
        (1 : ℤ) • sideSum m.e 0 2 3 5 +
        (1 : ℤ) • sideSum m.e 3 5 2 4 +
        (1 : ℤ) • sideSum m.e 2 3 1 4 +
        (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 0 1 2 3 +
        (-1 : ℤ) • sideSum m.e 0 5 1 2 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8, vanishes h9, vanishes h10]

theorem six62 (m : Model G)
    (h0 : paired m.e 1 4 3 5)
    (h1 : paired m.e 2 5 3 4)
    (h2 : paired m.e 0 2 1 4)
    (h3 : paired m.e 3 4 0 5)
    (h4 : paired m.e 0 5 1 3)
    (h5 : paired m.e 1 3 2 5) : False := by
  apply m.separate (a := 1) (b := 4) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 1 4 3 5 +
        (-1 : ℤ) • sideSum m.e 2 5 3 4 +
        (-1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 3 4 0 5 +
        (1 : ℤ) • sideSum m.e 0 5 1 3 +
        (-1 : ℤ) • sideSum m.e 1 3 2 5 := by
      unfold sideSum
      rw [m.symm 2 1, m.symm 3 0, m.symm 3 2, m.symm 4 0, m.symm 4 3, m.symm 5 1, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5]

theorem six63 (m : Model G)
    (h0 : paired m.e 0 5 1 3)
    (h1 : paired m.e 2 5 3 4)
    (h2 : paired m.e 1 4 3 5)
    (h3 : paired m.e 0 2 1 4)
    (h4 : paired m.e 0 1 2 3)
    (h5 : paired m.e 2 4 0 3)
    (h6 : paired m.e 0 2 3 5) : False := by
  apply m.separate (a := 0) (b := 2) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 5 1 3 +
        (-1 : ℤ) • sideSum m.e 2 5 3 4 +
        (1 : ℤ) • sideSum m.e 1 4 3 5 +
        (-1 : ℤ) • sideSum m.e 0 2 1 4 +
        (1 : ℤ) • sideSum m.e 0 1 2 3 +
        (-1 : ℤ) • sideSum m.e 2 4 0 3 +
        (-1 : ℤ) • sideSum m.e 0 2 3 5 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 4 0, m.symm 4 3, m.symm 5 1, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem six64 (m : Model G)
    (h0 : paired m.e 0 2 1 4)
    (h1 : paired m.e 1 2 0 5)
    (h2 : paired m.e 0 4 2 5)
    (h3 : paired m.e 2 4 0 3)
    (h4 : paired m.e 0 2 3 5)
    (h5 : paired m.e 0 1 2 3) : False := by
  apply m.separate (a := 1) (b := 4) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 1 2 0 5 +
        (-1 : ℤ) • sideSum m.e 0 4 2 5 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (1 : ℤ) • sideSum m.e 0 2 3 5 +
        (-1 : ℤ) • sideSum m.e 0 1 2 3 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 4 0, m.symm 4 2, m.symm 4 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5]

theorem six65 (m : Model G)
    (h0 : paired m.e 2 4 0 3)
    (h1 : paired m.e 1 3 2 5)
    (h2 : paired m.e 1 5 2 4)
    (h3 : paired m.e 3 4 0 5)
    (h4 : paired m.e 1 4 3 5)
    (h5 : paired m.e 0 1 2 3)
    (h6 : paired m.e 4 5 0 2)
    (h7 : paired m.e 0 2 1 4) : False := by
  apply m.separate (a := 0) (b := 4) (c := 1) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (1 : ℤ) • sideSum m.e 1 3 2 5 +
        (-1 : ℤ) • sideSum m.e 1 5 2 4 +
        (1 : ℤ) • sideSum m.e 3 4 0 5 +
        (-1 : ℤ) • sideSum m.e 1 4 3 5 +
        (-1 : ℤ) • sideSum m.e 0 1 2 3 +
        (1 : ℤ) • sideSum m.e 4 5 0 2 +
        (1 : ℤ) • sideSum m.e 0 2 1 4 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 2, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7]

theorem six66 (m : Model G)
    (h0 : paired m.e 0 1 4 5)
    (h1 : paired m.e 0 5 3 4)
    (h2 : paired m.e 4 5 0 2)
    (h3 : paired m.e 0 2 3 5)
    (h4 : paired m.e 1 2 0 5)
    (h5 : paired m.e 0 2 1 4)
    (h6 : paired m.e 2 4 1 5) : False := by
  apply m.separate (a := 0) (b := 3) (c := 2) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 1 4 5 +
        (-1 : ℤ) • sideSum m.e 0 5 3 4 +
        (1 : ℤ) • sideSum m.e 4 5 0 2 +
        (1 : ℤ) • sideSum m.e 0 2 3 5 +
        (-1 : ℤ) • sideSum m.e 1 2 0 5 +
        (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (1 : ℤ) • sideSum m.e 2 4 1 5 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 5 0, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem six67 (m : Model G)
    (h0 : paired m.e 2 3 0 5)
    (h1 : paired m.e 0 1 2 3)
    (h2 : paired m.e 3 4 2 5)
    (h3 : paired m.e 1 5 0 2)
    (h4 : paired m.e 0 5 2 4)
    (h5 : paired m.e 1 2 3 5)
    (h6 : paired m.e 1 4 0 5) : False := by
  apply m.separate (a := 0) (b := 4) (c := 2) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 2 3 0 5 +
        (1 : ℤ) • sideSum m.e 0 1 2 3 +
        (1 : ℤ) • sideSum m.e 3 4 2 5 +
        (1 : ℤ) • sideSum m.e 1 5 0 2 +
        (-1 : ℤ) • sideSum m.e 0 5 2 4 +
        (1 : ℤ) • sideSum m.e 1 2 3 5 +
        (-1 : ℤ) • sideSum m.e 1 4 0 5 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 3 0, m.symm 3 2, m.symm 4 0, m.symm 4 2, m.symm 5 0, m.symm 5 2, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem six68 (m : Model G)
    (h0 : paired m.e 1 5 0 2)
    (h1 : paired m.e 0 1 2 3)
    (h2 : paired m.e 2 4 0 3)
    (h3 : paired m.e 0 5 2 4)
    (h4 : paired m.e 3 5 0 1)
    (h5 : paired m.e 1 4 3 5)
    (h6 : paired m.e 2 4 1 5)
    (h7 : paired m.e 0 2 1 4)
    (h8 : paired m.e 0 1 4 5)
    (h9 : paired m.e 2 3 1 4)
    (h10 : paired m.e 0 2 3 5) : False := by
  apply m.separate (a := 1) (b := 2) (c := 4) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-2 : ℤ) • sideSum m.e 1 5 0 2 +
        (-2 : ℤ) • sideSum m.e 0 1 2 3 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (1 : ℤ) • sideSum m.e 0 5 2 4 +
        (1 : ℤ) • sideSum m.e 3 5 0 1 +
        (-2 : ℤ) • sideSum m.e 1 4 3 5 +
        (1 : ℤ) • sideSum m.e 2 4 1 5 +
        (2 : ℤ) • sideSum m.e 0 2 1 4 +
        (-2 : ℤ) • sideSum m.e 0 1 4 5 +
        (1 : ℤ) • sideSum m.e 2 3 1 4 +
        (1 : ℤ) • sideSum m.e 0 2 3 5 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8, vanishes h9, vanishes h10]

theorem six69 (m : Model G)
    (h0 : paired m.e 3 5 0 1)
    (h1 : paired m.e 3 5 2 4)
    (h2 : paired m.e 2 4 0 3)
    (h3 : paired m.e 2 3 1 4)
    (h4 : paired m.e 0 5 3 4)
    (h5 : paired m.e 1 4 3 5)
    (h6 : paired m.e 0 1 2 3)
    (h7 : paired m.e 2 3 0 5)
    (h8 : paired m.e 4 5 0 2) : False := by
  apply m.separate (a := 2) (b := 4) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 3 5 0 1 +
        (-1 : ℤ) • sideSum m.e 3 5 2 4 +
        (2 : ℤ) • sideSum m.e 2 4 0 3 +
        (-1 : ℤ) • sideSum m.e 2 3 1 4 +
        (1 : ℤ) • sideSum m.e 0 5 3 4 +
        (-1 : ℤ) • sideSum m.e 1 4 3 5 +
        (-1 : ℤ) • sideSum m.e 0 1 2 3 +
        (-1 : ℤ) • sideSum m.e 2 3 0 5 +
        (1 : ℤ) • sideSum m.e 4 5 0 2 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8]

theorem six70 (m : Model G)
    (h0 : paired m.e 0 5 1 2)
    (h1 : paired m.e 0 1 2 3)
    (h2 : paired m.e 1 5 2 4)
    (h3 : paired m.e 1 3 4 5)
    (h4 : paired m.e 1 5 0 3)
    (h5 : paired m.e 0 5 3 4)
    (h6 : paired m.e 0 3 2 4) : False := by
  apply m.separate (a := 0) (b := 3) (c := 2) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 5 1 2 +
        (1 : ℤ) • sideSum m.e 0 1 2 3 +
        (1 : ℤ) • sideSum m.e 1 5 2 4 +
        (-1 : ℤ) • sideSum m.e 1 3 4 5 +
        (1 : ℤ) • sideSum m.e 1 5 0 3 +
        (-1 : ℤ) • sideSum m.e 0 5 3 4 +
        (1 : ℤ) • sideSum m.e 0 3 2 4 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 3 2, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem six71 (m : Model G)
    (h0 : paired m.e 0 2 1 4)
    (h1 : paired m.e 0 5 1 2)
    (h2 : paired m.e 1 3 0 5)
    (h3 : paired m.e 1 2 3 4)
    (h4 : paired m.e 0 3 2 4)
    (h5 : paired m.e 0 1 2 3)
    (h6 : paired m.e 2 4 3 5)
    (h7 : paired m.e 1 4 0 5)
    (h8 : paired m.e 2 5 0 3) : False := by
  apply m.separate (a := 0) (b := 1) (c := 4) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 0 5 1 2 +
        (-1 : ℤ) • sideSum m.e 1 3 0 5 +
        (-1 : ℤ) • sideSum m.e 1 2 3 4 +
        (1 : ℤ) • sideSum m.e 0 3 2 4 +
        (-1 : ℤ) • sideSum m.e 0 1 2 3 +
        (-1 : ℤ) • sideSum m.e 2 4 3 5 +
        (1 : ℤ) • sideSum m.e 1 4 0 5 +
        (1 : ℤ) • sideSum m.e 2 5 0 3 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 2, m.symm 4 0, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8]

end SevenDirections.Seeds
#print axioms SevenDirections.Seeds.six60
#print axioms SevenDirections.Seeds.six61
#print axioms SevenDirections.Seeds.six62
#print axioms SevenDirections.Seeds.six63
#print axioms SevenDirections.Seeds.six64
#print axioms SevenDirections.Seeds.six65
#print axioms SevenDirections.Seeds.six66
#print axioms SevenDirections.Seeds.six67
#print axioms SevenDirections.Seeds.six68
#print axioms SevenDirections.Seeds.six69
#print axioms SevenDirections.Seeds.six70
#print axioms SevenDirections.Seeds.six71
