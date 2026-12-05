import FourSeedCore

/-! Integer combinations of paired-edge rows that violate separation. -/
namespace SevenDirections.Seeds

variable {G : Type*} [AddCommGroup G]

theorem unit60 (m : Model G)
    (h0 : paired m.e 2 5 0 4)
    (h1 : paired m.e 2 6 3 4)
    (h2 : paired m.e 5 6 3 4) : False := by
  apply m.separate (a := 0) (b := 3) (c := 2) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 2 5 0 4 +
        (-1 : ℤ) • sideSum m.e 2 6 3 4 +
        (1 : ℤ) • sideSum m.e 5 6 3 4 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 3 2, m.symm 5 0, m.symm 5 3, m.symm 5 4, m.symm 6 3, m.symm 6 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2]

theorem unit61 (m : Model G)
    (h0 : paired m.e 3 6 0 4)
    (h1 : paired m.e 0 4 3 5)
    (h2 : paired m.e 0 3 5 6)
    (h3 : paired m.e 5 6 3 4)
    (h4 : paired m.e 4 5 2 3) : False := by
  apply m.separate (a := 2) (b := 3) (c := 4) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 3 6 0 4 +
        (1 : ℤ) • sideSum m.e 0 4 3 5 +
        (-1 : ℤ) • sideSum m.e 0 3 5 6 +
        (1 : ℤ) • sideSum m.e 5 6 3 4 +
        (1 : ℤ) • sideSum m.e 4 5 2 3 := by
      unfold sideSum
      rw [m.symm 3 0, m.symm 4 2, m.symm 4 3, m.symm 5 2, m.symm 5 3, m.symm 5 4, m.symm 6 0, m.symm 6 3, m.symm 6 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem unit62 (m : Model G)
    (h0 : paired m.e 4 6 2 5)
    (h1 : paired m.e 0 5 1 3)
    (h2 : paired m.e 0 4 1 2)
    (h3 : paired m.e 1 3 2 5)
    (h4 : paired m.e 1 5 3 4)
    (h5 : paired m.e 3 6 2 5) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 4 6 2 5 +
        (-1 : ℤ) • sideSum m.e 0 5 1 3 +
        (1 : ℤ) • sideSum m.e 0 4 1 2 +
        (-1 : ℤ) • sideSum m.e 1 3 2 5 +
        (1 : ℤ) • sideSum m.e 1 5 3 4 +
        (-1 : ℤ) • sideSum m.e 3 6 2 5 := by
      unfold sideSum
      rw [m.symm 3 2, m.symm 4 1, m.symm 4 2, m.symm 5 1, m.symm 5 3, m.symm 5 4, m.symm 6 2, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5]

theorem unit63 (m : Model G)
    (h0 : paired m.e 0 3 1 4)
    (h1 : paired m.e 5 6 3 4)
    (h2 : paired m.e 2 4 1 3)
    (h3 : paired m.e 3 5 1 6)
    (h4 : paired m.e 0 2 1 6)
    (h5 : paired m.e 1 6 0 4)
    (h6 : paired m.e 1 4 0 5) : False := by
  apply m.separate (a := 2) (b := 5) (c := 3) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 3 1 4 +
        (-1 : ℤ) • sideSum m.e 5 6 3 4 +
        (1 : ℤ) • sideSum m.e 2 4 1 3 +
        (-1 : ℤ) • sideSum m.e 3 5 1 6 +
        (1 : ℤ) • sideSum m.e 0 2 1 6 +
        (1 : ℤ) • sideSum m.e 1 6 0 4 +
        (-1 : ℤ) • sideSum m.e 1 4 0 5 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 1, m.symm 3 1, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 1, m.symm 5 3, m.symm 5 4, m.symm 6 0, m.symm 6 3, m.symm 6 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem unit64 (m : Model G)
    (h0 : paired m.e 0 3 5 6)
    (h1 : paired m.e 1 3 4 5)
    (h2 : paired m.e 0 4 1 5)
    (h3 : paired m.e 1 4 5 6)
    (h4 : paired m.e 3 5 0 4)
    (h5 : paired m.e 3 6 0 1)
    (h6 : paired m.e 5 6 3 4) : False := by
  apply m.separate (a := 0) (b := 3) (c := 1) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 3 5 6 +
        (1 : ℤ) • sideSum m.e 1 3 4 5 +
        (1 : ℤ) • sideSum m.e 0 4 1 5 +
        (-1 : ℤ) • sideSum m.e 1 4 5 6 +
        (1 : ℤ) • sideSum m.e 3 5 0 4 +
        (-1 : ℤ) • sideSum m.e 3 6 0 1 +
        (1 : ℤ) • sideSum m.e 5 6 3 4 := by
      unfold sideSum
      rw [m.symm 3 0, m.symm 3 1, m.symm 4 1, m.symm 5 0, m.symm 5 3, m.symm 5 4, m.symm 6 0, m.symm 6 1, m.symm 6 3, m.symm 6 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem unit65 (m : Model G)
    (h0 : paired m.e 4 6 2 5)
    (h1 : paired m.e 1 3 5 6)
    (h2 : paired m.e 4 5 1 6)
    (h3 : paired m.e 1 2 3 5)
    (h4 : paired m.e 0 3 5 6)
    (h5 : paired m.e 0 2 4 5)
    (h6 : paired m.e 4 5 0 3)
    (h7 : paired m.e 5 6 3 4)
    (h8 : paired m.e 4 6 1 3)
    (h9 : paired m.e 5 6 0 2) : False := by
  apply m.separate (a := 1) (b := 2) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 4 6 2 5 +
        (-1 : ℤ) • sideSum m.e 1 3 5 6 +
        (1 : ℤ) • sideSum m.e 4 5 1 6 +
        (1 : ℤ) • sideSum m.e 1 2 3 5 +
        (1 : ℤ) • sideSum m.e 0 3 5 6 +
        (-1 : ℤ) • sideSum m.e 0 2 4 5 +
        (1 : ℤ) • sideSum m.e 4 5 0 3 +
        (1 : ℤ) • sideSum m.e 5 6 3 4 +
        (-1 : ℤ) • sideSum m.e 4 6 1 3 +
        (1 : ℤ) • sideSum m.e 5 6 0 2 := by
      unfold sideSum
      rw [m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4, m.symm 6 0, m.symm 6 1, m.symm 6 2, m.symm 6 3, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8, vanishes h9]

theorem unit66 (m : Model G)
    (h0 : paired m.e 3 4 0 6)
    (h1 : paired m.e 1 4 2 6)
    (h2 : paired m.e 1 6 2 3)
    (h3 : paired m.e 3 6 0 1) : False := by
  apply m.separate (a := 0) (b := 2) (c := 4) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 3 4 0 6 +
        (1 : ℤ) • sideSum m.e 1 4 2 6 +
        (-1 : ℤ) • sideSum m.e 1 6 2 3 +
        (1 : ℤ) • sideSum m.e 3 6 0 1 := by
      unfold sideSum
      rw [m.symm 3 0, m.symm 3 1, m.symm 4 0, m.symm 4 2, m.symm 6 0, m.symm 6 1, m.symm 6 2, m.symm 6 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3]

theorem unit67 (m : Model G)
    (h0 : paired m.e 0 2 3 6)
    (h1 : paired m.e 2 5 3 6)
    (h2 : paired m.e 1 5 0 6)
    (h3 : paired m.e 0 4 3 5)
    (h4 : paired m.e 3 4 5 6)
    (h5 : paired m.e 3 6 0 4)
    (h6 : paired m.e 1 6 0 3) : False := by
  apply m.separate (a := 0) (b := 1) (c := 3) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 2 3 6 +
        (-1 : ℤ) • sideSum m.e 2 5 3 6 +
        (1 : ℤ) • sideSum m.e 1 5 0 6 +
        (1 : ℤ) • sideSum m.e 0 4 3 5 +
        (-1 : ℤ) • sideSum m.e 3 4 5 6 +
        (1 : ℤ) • sideSum m.e 3 6 0 4 +
        (-1 : ℤ) • sideSum m.e 1 6 0 3 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 3 0, m.symm 4 3, m.symm 5 0, m.symm 5 3, m.symm 6 0, m.symm 6 3, m.symm 6 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem unit68 (m : Model G)
    (h0 : paired m.e 3 5 0 2)
    (h1 : paired m.e 0 5 1 3)
    (h2 : paired m.e 0 1 5 6)
    (h3 : paired m.e 1 2 0 6)
    (h4 : paired m.e 3 4 2 5)
    (h5 : paired m.e 2 4 5 6) : False := by
  apply m.separate (a := 0) (b := 4) (c := 2) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 3 5 0 2 +
        (1 : ℤ) • sideSum m.e 0 5 1 3 +
        (-1 : ℤ) • sideSum m.e 0 1 5 6 +
        (-1 : ℤ) • sideSum m.e 1 2 0 6 +
        (1 : ℤ) • sideSum m.e 3 4 2 5 +
        (-1 : ℤ) • sideSum m.e 2 4 5 6 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 3 0, m.symm 3 2, m.symm 4 2, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5]

theorem unit69 (m : Model G)
    (h0 : paired m.e 2 6 3 4)
    (h1 : paired m.e 1 3 4 6)
    (h2 : paired m.e 3 6 0 4)
    (h3 : paired m.e 5 6 1 2)
    (h4 : paired m.e 1 5 3 4)
    (h5 : paired m.e 2 5 1 3)
    (h6 : paired m.e 2 6 0 5)
    (h7 : paired m.e 2 5 4 6) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 2 6 3 4 +
        (-1 : ℤ) • sideSum m.e 1 3 4 6 +
        (-1 : ℤ) • sideSum m.e 3 6 0 4 +
        (-1 : ℤ) • sideSum m.e 5 6 1 2 +
        (1 : ℤ) • sideSum m.e 1 5 3 4 +
        (-1 : ℤ) • sideSum m.e 2 5 1 3 +
        (1 : ℤ) • sideSum m.e 2 6 0 5 +
        (-1 : ℤ) • sideSum m.e 2 5 4 6 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4, m.symm 6 0, m.symm 6 1, m.symm 6 2, m.symm 6 3, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7]

theorem unit70 (m : Model G)
    (h0 : paired m.e 0 6 1 2)
    (h1 : paired m.e 4 6 3 5)
    (h2 : paired m.e 3 6 2 5)
    (h3 : paired m.e 2 4 5 6)
    (h4 : paired m.e 1 2 3 6)
    (h5 : paired m.e 3 6 0 4)
    (h6 : paired m.e 0 3 2 6)
    (h7 : paired m.e 1 3 0 5) : False := by
  apply m.separate (a := 1) (b := 2) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 6 1 2 +
        (1 : ℤ) • sideSum m.e 4 6 3 5 +
        (-1 : ℤ) • sideSum m.e 3 6 2 5 +
        (1 : ℤ) • sideSum m.e 2 4 5 6 +
        (1 : ℤ) • sideSum m.e 1 2 3 6 +
        (-1 : ℤ) • sideSum m.e 3 6 0 4 +
        (-1 : ℤ) • sideSum m.e 0 3 2 6 +
        (-1 : ℤ) • sideSum m.e 1 3 0 5 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 3 0, m.symm 3 2, m.symm 4 3, m.symm 6 0, m.symm 6 1, m.symm 6 2, m.symm 6 3, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7]

theorem unit71 (m : Model G)
    (h0 : paired m.e 2 4 0 5)
    (h1 : paired m.e 3 4 1 6)
    (h2 : paired m.e 0 5 1 2)
    (h3 : paired m.e 4 5 1 3)
    (h4 : paired m.e 1 4 2 5)
    (h5 : paired m.e 0 2 1 4)
    (h6 : paired m.e 3 6 4 5)
    (h7 : paired m.e 1 3 2 6)
    (h8 : paired m.e 0 3 1 4)
    (h9 : paired m.e 4 6 1 5)
    (h10 : paired m.e 3 5 2 4)
    (h11 : paired m.e 2 6 3 5) : False := by
  apply m.separate (a := 1) (b := 4) (c := 2) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-2 : ℤ) • sideSum m.e 2 4 0 5 +
        (-1 : ℤ) • sideSum m.e 3 4 1 6 +
        (2 : ℤ) • sideSum m.e 0 5 1 2 +
        (1 : ℤ) • sideSum m.e 4 5 1 3 +
        (2 : ℤ) • sideSum m.e 1 4 2 5 +
        (-1 : ℤ) • sideSum m.e 0 2 1 4 +
        (1 : ℤ) • sideSum m.e 3 6 4 5 +
        (-2 : ℤ) • sideSum m.e 1 3 2 6 +
        (-1 : ℤ) • sideSum m.e 0 3 1 4 +
        (-2 : ℤ) • sideSum m.e 4 6 1 5 +
        (-3 : ℤ) • sideSum m.e 3 5 2 4 +
        (1 : ℤ) • sideSum m.e 2 6 3 5 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 4 3, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4, m.symm 6 1, m.symm 6 3, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8, vanishes h9, vanishes h10, vanishes h11]

end SevenDirections.Seeds
#print axioms SevenDirections.Seeds.unit60
#print axioms SevenDirections.Seeds.unit61
#print axioms SevenDirections.Seeds.unit62
#print axioms SevenDirections.Seeds.unit63
#print axioms SevenDirections.Seeds.unit64
#print axioms SevenDirections.Seeds.unit65
#print axioms SevenDirections.Seeds.unit66
#print axioms SevenDirections.Seeds.unit67
#print axioms SevenDirections.Seeds.unit68
#print axioms SevenDirections.Seeds.unit69
#print axioms SevenDirections.Seeds.unit70
#print axioms SevenDirections.Seeds.unit71
