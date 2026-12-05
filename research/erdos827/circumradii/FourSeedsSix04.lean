import FourSeedCore

/-! Integer combinations of paired-edge rows that violate separation. -/
namespace SevenDirections.Seeds

variable {G : Type*} [AddCommGroup G]

theorem six48 (m : Model G)
    (h0 : paired m.e 1 4 0 5)
    (h1 : paired m.e 0 1 2 3)
    (h2 : paired m.e 0 3 1 4)
    (h3 : paired m.e 4 5 0 2)
    (h4 : paired m.e 0 2 1 4)
    (h5 : paired m.e 1 5 0 3)
    (h6 : paired m.e 2 4 0 3)
    (h7 : paired m.e 3 4 2 5)
    (h8 : paired m.e 1 2 3 5) : False := by
  apply m.separate (a := 0) (b := 2) (c := 1) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 1 4 0 5 +
        (-1 : ℤ) • sideSum m.e 0 1 2 3 +
        (-1 : ℤ) • sideSum m.e 0 3 1 4 +
        (1 : ℤ) • sideSum m.e 4 5 0 2 +
        (2 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 1 5 0 3 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (-1 : ℤ) • sideSum m.e 3 4 2 5 +
        (-1 : ℤ) • sideSum m.e 1 2 3 5 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 2, m.symm 5 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8]

theorem six49 (m : Model G)
    (h0 : paired m.e 3 4 2 5)
    (h1 : paired m.e 1 5 2 4)
    (h2 : paired m.e 0 4 1 5)
    (h3 : paired m.e 0 2 3 5)
    (h4 : paired m.e 2 3 1 4)
    (h5 : paired m.e 1 5 0 3) : False := by
  apply m.separate (a := 0) (b := 4) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 3 4 2 5 +
        (-1 : ℤ) • sideSum m.e 1 5 2 4 +
        (-1 : ℤ) • sideSum m.e 0 4 1 5 +
        (1 : ℤ) • sideSum m.e 0 2 3 5 +
        (1 : ℤ) • sideSum m.e 2 3 1 4 +
        (1 : ℤ) • sideSum m.e 1 5 0 3 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 1, m.symm 3 1, m.symm 3 2, m.symm 4 1, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5]

theorem six50 (m : Model G)
    (h0 : paired m.e 1 5 0 3)
    (h1 : paired m.e 1 2 4 5)
    (h2 : paired m.e 4 5 0 2)
    (h3 : paired m.e 2 3 1 4)
    (h4 : paired m.e 0 4 3 5)
    (h5 : paired m.e 3 4 1 5)
    (h6 : paired m.e 0 1 2 3)
    (h7 : paired m.e 1 4 0 5) : False := by
  apply m.separate (a := 0) (b := 4) (c := 2) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 1 5 0 3 +
        (1 : ℤ) • sideSum m.e 1 2 4 5 +
        (-1 : ℤ) • sideSum m.e 4 5 0 2 +
        (1 : ℤ) • sideSum m.e 2 3 1 4 +
        (-1 : ℤ) • sideSum m.e 0 4 3 5 +
        (1 : ℤ) • sideSum m.e 3 4 1 5 +
        (1 : ℤ) • sideSum m.e 0 1 2 3 +
        (-1 : ℤ) • sideSum m.e 1 4 0 5 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 1, m.symm 3 1, m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 2, m.symm 5 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7]

theorem six51 (m : Model G)
    (h0 : paired m.e 0 5 3 4)
    (h1 : paired m.e 3 5 2 4)
    (h2 : paired m.e 0 2 1 4)
    (h3 : paired m.e 3 5 0 1)
    (h4 : paired m.e 0 5 1 2)
    (h5 : paired m.e 1 3 2 5)
    (h6 : paired m.e 1 4 3 5)
    (h7 : paired m.e 0 2 3 5)
    (h8 : paired m.e 2 5 0 4)
    (h9 : paired m.e 2 3 1 4)
    (h10 : paired m.e 2 4 0 3) : False := by
  apply m.separate (a := 0) (b := 1) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 5 3 4 +
        (1 : ℤ) • sideSum m.e 3 5 2 4 +
        (2 : ℤ) • sideSum m.e 0 2 1 4 +
        (1 : ℤ) • sideSum m.e 3 5 0 1 +
        (-2 : ℤ) • sideSum m.e 0 5 1 2 +
        (1 : ℤ) • sideSum m.e 1 3 2 5 +
        (-1 : ℤ) • sideSum m.e 1 4 3 5 +
        (1 : ℤ) • sideSum m.e 0 2 3 5 +
        (1 : ℤ) • sideSum m.e 2 5 0 4 +
        (1 : ℤ) • sideSum m.e 2 3 1 4 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8, vanishes h9, vanishes h10]

theorem six52 (m : Model G)
    (h0 : paired m.e 1 3 2 5)
    (h1 : paired m.e 3 5 0 1)
    (h2 : paired m.e 0 5 3 4)
    (h3 : paired m.e 3 5 2 4)
    (h4 : paired m.e 0 1 2 3)
    (h5 : paired m.e 0 5 1 2)
    (h6 : paired m.e 0 3 1 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 1 3 2 5 +
        (1 : ℤ) • sideSum m.e 3 5 0 1 +
        (-1 : ℤ) • sideSum m.e 0 5 3 4 +
        (1 : ℤ) • sideSum m.e 3 5 2 4 +
        (1 : ℤ) • sideSum m.e 0 1 2 3 +
        (-1 : ℤ) • sideSum m.e 0 5 1 2 +
        (1 : ℤ) • sideSum m.e 0 3 1 4 := by
      unfold sideSum
      rw [m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem six53 (m : Model G)
    (h0 : paired m.e 0 2 1 4)
    (h1 : paired m.e 2 4 0 3)
    (h2 : paired m.e 3 5 0 1)
    (h3 : paired m.e 0 4 1 5)
    (h4 : paired m.e 0 1 2 3)
    (h5 : paired m.e 0 5 3 4)
    (h6 : paired m.e 1 3 4 5) : False := by
  apply m.separate (a := 0) (b := 2) (c := 3) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 2 4 0 3 +
        (1 : ℤ) • sideSum m.e 3 5 0 1 +
        (1 : ℤ) • sideSum m.e 0 4 1 5 +
        (1 : ℤ) • sideSum m.e 0 1 2 3 +
        (-1 : ℤ) • sideSum m.e 0 5 3 4 +
        (1 : ℤ) • sideSum m.e 1 3 4 5 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem six54 (m : Model G)
    (h0 : paired m.e 2 3 1 4)
    (h1 : paired m.e 0 2 1 4)
    (h2 : paired m.e 0 3 2 5)
    (h3 : paired m.e 2 4 0 3)
    (h4 : paired m.e 1 3 4 5)
    (h5 : paired m.e 2 4 1 5)
    (h6 : paired m.e 3 5 0 1)
    (h7 : paired m.e 0 5 1 2)
    (h8 : paired m.e 0 1 2 3) : False := by
  apply m.separate (a := 1) (b := 4) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 2 3 1 4 +
        (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (1 : ℤ) • sideSum m.e 0 3 2 5 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (-1 : ℤ) • sideSum m.e 1 3 4 5 +
        (-1 : ℤ) • sideSum m.e 2 4 1 5 +
        (1 : ℤ) • sideSum m.e 3 5 0 1 +
        (-1 : ℤ) • sideSum m.e 0 5 1 2 +
        (-1 : ℤ) • sideSum m.e 0 1 2 3 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8]

theorem six55 (m : Model G)
    (h0 : paired m.e 1 2 3 5)
    (h1 : paired m.e 0 3 2 5)
    (h2 : paired m.e 0 5 1 2)
    (h3 : paired m.e 2 3 1 4)
    (h4 : paired m.e 0 4 3 5)
    (h5 : paired m.e 2 5 3 4)
    (h6 : paired m.e 0 1 2 3)
    (h7 : paired m.e 4 5 0 2)
    (h8 : paired m.e 2 4 0 3) : False := by
  apply m.separate (a := 0) (b := 3) (c := 1) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 1 2 3 5 +
        (-1 : ℤ) • sideSum m.e 0 3 2 5 +
        (1 : ℤ) • sideSum m.e 0 5 1 2 +
        (1 : ℤ) • sideSum m.e 2 3 1 4 +
        (-1 : ℤ) • sideSum m.e 0 4 3 5 +
        (1 : ℤ) • sideSum m.e 2 5 3 4 +
        (1 : ℤ) • sideSum m.e 0 1 2 3 +
        (-2 : ℤ) • sideSum m.e 4 5 0 2 +
        (-1 : ℤ) • sideSum m.e 2 4 0 3 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8]

theorem six56 (m : Model G)
    (h0 : paired m.e 0 4 3 5)
    (h1 : paired m.e 1 2 3 5)
    (h2 : paired m.e 0 1 2 3)
    (h3 : paired m.e 4 5 1 3)
    (h4 : paired m.e 2 4 1 5)
    (h5 : paired m.e 2 3 0 5)
    (h6 : paired m.e 2 4 0 3)
    (h7 : paired m.e 0 3 1 4)
    (h8 : paired m.e 0 5 1 2) : False := by
  apply m.separate (a := 0) (b := 1) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 4 3 5 +
        (1 : ℤ) • sideSum m.e 1 2 3 5 +
        (1 : ℤ) • sideSum m.e 0 1 2 3 +
        (1 : ℤ) • sideSum m.e 4 5 1 3 +
        (1 : ℤ) • sideSum m.e 2 4 1 5 +
        (-1 : ℤ) • sideSum m.e 2 3 0 5 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (1 : ℤ) • sideSum m.e 0 3 1 4 +
        (-1 : ℤ) • sideSum m.e 0 5 1 2 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 1, m.symm 5 2, m.symm 5 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8]

theorem six57 (m : Model G)
    (h0 : paired m.e 0 5 3 4)
    (h1 : paired m.e 2 3 0 5)
    (h2 : paired m.e 0 1 2 3)
    (h3 : paired m.e 3 4 2 5)
    (h4 : paired m.e 1 2 3 5)
    (h5 : paired m.e 0 3 1 4)
    (h6 : paired m.e 0 2 1 4)
    (h7 : paired m.e 2 4 0 3)
    (h8 : paired m.e 3 5 0 1) : False := by
  apply m.separate (a := 0) (b := 3) (c := 2) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 5 3 4 +
        (1 : ℤ) • sideSum m.e 2 3 0 5 +
        (1 : ℤ) • sideSum m.e 0 1 2 3 +
        (1 : ℤ) • sideSum m.e 3 4 2 5 +
        (1 : ℤ) • sideSum m.e 1 2 3 5 +
        (1 : ℤ) • sideSum m.e 0 3 1 4 +
        (-1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 2 4 0 3 +
        (1 : ℤ) • sideSum m.e 3 5 0 1 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8]

theorem six58 (m : Model G)
    (h0 : paired m.e 1 2 4 5)
    (h1 : paired m.e 0 3 1 4)
    (h2 : paired m.e 1 5 0 4)
    (h3 : paired m.e 3 4 2 5)
    (h4 : paired m.e 2 4 0 3)
    (h5 : paired m.e 0 2 1 4)
    (h6 : paired m.e 2 3 0 5)
    (h7 : paired m.e 3 5 0 1) : False := by
  apply m.separate (a := 0) (b := 2) (c := 1) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 1 2 4 5 +
        (-1 : ℤ) • sideSum m.e 0 3 1 4 +
        (1 : ℤ) • sideSum m.e 1 5 0 4 +
        (-1 : ℤ) • sideSum m.e 3 4 2 5 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 2 3 0 5 +
        (-1 : ℤ) • sideSum m.e 3 5 0 1 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7]

theorem six59 (m : Model G)
    (h0 : paired m.e 4 5 0 2)
    (h1 : paired m.e 0 5 3 4)
    (h2 : paired m.e 0 2 1 4)
    (h3 : paired m.e 1 3 2 5)
    (h4 : paired m.e 2 4 0 3)
    (h5 : paired m.e 4 5 1 3)
    (h6 : paired m.e 0 5 1 2)
    (h7 : paired m.e 0 1 4 5)
    (h8 : paired m.e 2 3 0 5) : False := by
  apply m.separate (a := 2) (b := 4) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 4 5 0 2 +
        (-1 : ℤ) • sideSum m.e 0 5 3 4 +
        (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (1 : ℤ) • sideSum m.e 1 3 2 5 +
        (2 : ℤ) • sideSum m.e 2 4 0 3 +
        (1 : ℤ) • sideSum m.e 4 5 1 3 +
        (-1 : ℤ) • sideSum m.e 0 5 1 2 +
        (1 : ℤ) • sideSum m.e 0 1 4 5 +
        (-1 : ℤ) • sideSum m.e 2 3 0 5 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8]

end SevenDirections.Seeds
#print axioms SevenDirections.Seeds.six48
#print axioms SevenDirections.Seeds.six49
#print axioms SevenDirections.Seeds.six50
#print axioms SevenDirections.Seeds.six51
#print axioms SevenDirections.Seeds.six52
#print axioms SevenDirections.Seeds.six53
#print axioms SevenDirections.Seeds.six54
#print axioms SevenDirections.Seeds.six55
#print axioms SevenDirections.Seeds.six56
#print axioms SevenDirections.Seeds.six57
#print axioms SevenDirections.Seeds.six58
#print axioms SevenDirections.Seeds.six59
