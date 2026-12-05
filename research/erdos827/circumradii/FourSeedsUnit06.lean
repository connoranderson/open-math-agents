import FourSeedCore

/-! Integer combinations of paired-edge rows that violate separation. -/
namespace SevenDirections.Seeds

variable {G : Type*} [AddCommGroup G]

theorem unit72 (m : Model G)
    (h0 : paired m.e 3 4 0 2)
    (h1 : paired m.e 2 5 4 6)
    (h2 : paired m.e 3 5 2 4)
    (h3 : paired m.e 0 2 5 6)
    (h4 : paired m.e 0 4 3 5) : False := by
  apply m.separate (a := 0) (b := 5) (c := 4) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 3 4 0 2 +
        (-1 : ℤ) • sideSum m.e 2 5 4 6 +
        (1 : ℤ) • sideSum m.e 3 5 2 4 +
        (-1 : ℤ) • sideSum m.e 0 2 5 6 +
        (1 : ℤ) • sideSum m.e 0 4 3 5 := by
      unfold sideSum
      rw [m.symm 3 0, m.symm 3 2, m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 2, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4]

theorem unit73 (m : Model G)
    (h0 : paired m.e 0 1 5 6)
    (h1 : paired m.e 5 6 0 2)
    (h2 : paired m.e 0 3 2 5)
    (h3 : paired m.e 1 2 3 5)
    (h4 : paired m.e 3 6 1 5)
    (h5 : paired m.e 2 5 3 6) : False := by
  apply m.separate (a := 0) (b := 3) (c := 2) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 1 5 6 +
        (-1 : ℤ) • sideSum m.e 5 6 0 2 +
        (1 : ℤ) • sideSum m.e 0 3 2 5 +
        (-1 : ℤ) • sideSum m.e 1 2 3 5 +
        (1 : ℤ) • sideSum m.e 3 6 1 5 +
        (-1 : ℤ) • sideSum m.e 2 5 3 6 := by
      unfold sideSum
      rw [m.symm 3 1, m.symm 3 2, m.symm 5 0, m.symm 5 2, m.symm 5 3, m.symm 6 0, m.symm 6 1, m.symm 6 2, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5]

theorem unit74 (m : Model G)
    (h0 : paired m.e 2 5 0 6)
    (h1 : paired m.e 5 6 0 3)
    (h2 : paired m.e 2 3 0 6)
    (h3 : paired m.e 3 6 4 5) : False := by
  apply m.separate (a := 0) (b := 4) (c := 3) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 2 5 0 6 +
        (1 : ℤ) • sideSum m.e 5 6 0 3 +
        (-1 : ℤ) • sideSum m.e 2 3 0 6 +
        (-1 : ℤ) • sideSum m.e 3 6 4 5 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 3 0, m.symm 4 3, m.symm 5 0, m.symm 5 3, m.symm 6 0, m.symm 6 3, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3]

theorem unit75 (m : Model G)
    (h0 : paired m.e 3 5 1 2)
    (h1 : paired m.e 4 5 3 6)
    (h2 : paired m.e 0 4 2 6)
    (h3 : paired m.e 2 4 3 5)
    (h4 : paired m.e 3 5 0 4)
    (h5 : paired m.e 0 6 3 5)
    (h6 : paired m.e 4 6 2 5)
    (h7 : paired m.e 3 4 2 6)
    (h8 : paired m.e 0 1 2 3)
    (h9 : paired m.e 5 6 2 3)
    (h10 : paired m.e 4 6 0 3)
    (h11 : paired m.e 0 1 4 6)
    (h12 : paired m.e 2 6 1 4)
    (h13 : paired m.e 1 3 5 6)
    (h14 : paired m.e 1 5 4 6) : False := by
  apply m.separate (a := 0) (b := 2) (c := 3) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 3 5 1 2 +
        (-1 : ℤ) • sideSum m.e 4 5 3 6 +
        (1 : ℤ) • sideSum m.e 0 4 2 6 +
        (1 : ℤ) • sideSum m.e 2 4 3 5 +
        (1 : ℤ) • sideSum m.e 3 5 0 4 +
        (1 : ℤ) • sideSum m.e 0 6 3 5 +
        (1 : ℤ) • sideSum m.e 4 6 2 5 +
        (-1 : ℤ) • sideSum m.e 3 4 2 6 +
        (-1 : ℤ) • sideSum m.e 0 1 2 3 +
        (-2 : ℤ) • sideSum m.e 5 6 2 3 +
        (1 : ℤ) • sideSum m.e 4 6 0 3 +
        (-1 : ℤ) • sideSum m.e 0 1 4 6 +
        (-1 : ℤ) • sideSum m.e 2 6 1 4 +
        (-1 : ℤ) • sideSum m.e 1 3 5 6 +
        (-1 : ℤ) • sideSum m.e 1 5 4 6 := by
      unfold sideSum
      rw [m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4, m.symm 6 0, m.symm 6 1, m.symm 6 2, m.symm 6 3, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8, vanishes h9, vanishes h10, vanishes h11, vanishes h12, vanishes h13, vanishes h14]

theorem unit76 (m : Model G)
    (h0 : paired m.e 0 2 3 5)
    (h1 : paired m.e 0 3 5 6)
    (h2 : paired m.e 1 6 0 5)
    (h3 : paired m.e 2 5 3 4)
    (h4 : paired m.e 0 3 1 4)
    (h5 : paired m.e 2 6 0 4)
    (h6 : paired m.e 2 4 5 6)
    (h7 : paired m.e 2 4 0 3)
    (h8 : paired m.e 4 6 3 5)
    (h9 : paired m.e 0 1 2 3)
    (h10 : paired m.e 2 5 1 6) : False := by
  apply m.separate (a := 0) (b := 3) (c := 2) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 2 3 5 +
        (1 : ℤ) • sideSum m.e 0 3 5 6 +
        (1 : ℤ) • sideSum m.e 1 6 0 5 +
        (-1 : ℤ) • sideSum m.e 2 5 3 4 +
        (-1 : ℤ) • sideSum m.e 0 3 1 4 +
        (1 : ℤ) • sideSum m.e 2 6 0 4 +
        (-1 : ℤ) • sideSum m.e 2 4 5 6 +
        (-1 : ℤ) • sideSum m.e 2 4 0 3 +
        (-2 : ℤ) • sideSum m.e 4 6 3 5 +
        (1 : ℤ) • sideSum m.e 0 1 2 3 +
        (1 : ℤ) • sideSum m.e 2 5 1 6 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 3, m.symm 5 1, m.symm 5 3, m.symm 5 4, m.symm 6 0, m.symm 6 3, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8, vanishes h9, vanishes h10]

theorem unit77 (m : Model G)
    (h0 : paired m.e 3 6 0 5)
    (h1 : paired m.e 2 4 3 5)
    (h2 : paired m.e 0 4 5 6)
    (h3 : paired m.e 4 6 0 1)
    (h4 : paired m.e 3 4 0 6)
    (h5 : paired m.e 0 6 1 5)
    (h6 : paired m.e 2 3 5 6)
    (h7 : paired m.e 1 6 0 2)
    (h8 : paired m.e 1 3 2 6) : False := by
  apply m.separate (a := 1) (b := 3) (c := 4) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 3 6 0 5 +
        (1 : ℤ) • sideSum m.e 2 4 3 5 +
        (-1 : ℤ) • sideSum m.e 0 4 5 6 +
        (1 : ℤ) • sideSum m.e 4 6 0 1 +
        (1 : ℤ) • sideSum m.e 3 4 0 6 +
        (1 : ℤ) • sideSum m.e 0 6 1 5 +
        (-1 : ℤ) • sideSum m.e 2 3 5 6 +
        (-1 : ℤ) • sideSum m.e 1 6 0 2 +
        (1 : ℤ) • sideSum m.e 1 3 2 6 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 3 0, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 6 0, m.symm 6 1, m.symm 6 2, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8]

theorem unit78 (m : Model G)
    (h0 : paired m.e 2 4 3 6)
    (h1 : paired m.e 2 5 1 3)
    (h2 : paired m.e 2 6 1 4)
    (h3 : paired m.e 2 3 4 5)
    (h4 : paired m.e 1 3 5 6)
    (h5 : paired m.e 5 6 3 4)
    (h6 : paired m.e 1 4 5 6) : False := by
  apply m.separate (a := 1) (b := 2) (c := 5) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 2 4 3 6 +
        (-1 : ℤ) • sideSum m.e 2 5 1 3 +
        (1 : ℤ) • sideSum m.e 2 6 1 4 +
        (-1 : ℤ) • sideSum m.e 2 3 4 5 +
        (1 : ℤ) • sideSum m.e 1 3 5 6 +
        (-1 : ℤ) • sideSum m.e 5 6 3 4 +
        (-1 : ℤ) • sideSum m.e 1 4 5 6 := by
      unfold sideSum
      rw [m.symm 2 1, m.symm 4 3, m.symm 5 1, m.symm 5 3, m.symm 5 4, m.symm 6 1, m.symm 6 3, m.symm 6 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem unit79 (m : Model G)
    (h0 : paired m.e 2 6 4 5)
    (h1 : paired m.e 3 5 1 6)
    (h2 : paired m.e 3 6 2 4)
    (h3 : paired m.e 2 6 1 3)
    (h4 : paired m.e 2 3 5 6)
    (h5 : paired m.e 5 6 0 3)
    (h6 : paired m.e 2 3 1 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 5) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 2 6 4 5 +
        (1 : ℤ) • sideSum m.e 3 5 1 6 +
        (1 : ℤ) • sideSum m.e 3 6 2 4 +
        (-1 : ℤ) • sideSum m.e 2 6 1 3 +
        (1 : ℤ) • sideSum m.e 2 3 5 6 +
        (1 : ℤ) • sideSum m.e 5 6 0 3 +
        (1 : ℤ) • sideSum m.e 2 3 1 4 := by
      unfold sideSum
      rw [m.symm 2 1, m.symm 3 1, m.symm 3 2, m.symm 5 0, m.symm 5 1, m.symm 5 3, m.symm 6 0, m.symm 6 1, m.symm 6 2, m.symm 6 3, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem unit80 (m : Model G)
    (h0 : paired m.e 2 5 0 4)
    (h1 : paired m.e 4 6 0 2)
    (h2 : paired m.e 1 4 2 5)
    (h3 : paired m.e 0 5 4 6)
    (h4 : paired m.e 2 6 0 1)
    (h5 : paired m.e 0 1 5 6) : False := by
  apply m.separate (a := 2) (b := 5) (c := 4) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 2 5 0 4 +
        (1 : ℤ) • sideSum m.e 4 6 0 2 +
        (1 : ℤ) • sideSum m.e 1 4 2 5 +
        (-1 : ℤ) • sideSum m.e 0 5 4 6 +
        (-1 : ℤ) • sideSum m.e 2 6 0 1 +
        (1 : ℤ) • sideSum m.e 0 1 5 6 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 4 0, m.symm 4 2, m.symm 5 0, m.symm 5 4, m.symm 6 0, m.symm 6 1, m.symm 6 2]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5]

theorem unit81 (m : Model G)
    (h0 : paired m.e 0 5 3 6)
    (h1 : paired m.e 2 6 3 4)
    (h2 : paired m.e 3 6 0 2)
    (h3 : paired m.e 3 5 0 1)
    (h4 : paired m.e 0 3 2 5)
    (h5 : paired m.e 4 5 1 3)
    (h6 : paired m.e 4 6 2 5)
    (h7 : paired m.e 5 6 3 4)
    (h8 : paired m.e 2 3 0 4) : False := by
  apply m.separate (a := 1) (b := 2) (c := 3) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 5 3 6 +
        (1 : ℤ) • sideSum m.e 2 6 3 4 +
        (-1 : ℤ) • sideSum m.e 3 6 0 2 +
        (1 : ℤ) • sideSum m.e 3 5 0 1 +
        (1 : ℤ) • sideSum m.e 0 3 2 5 +
        (-1 : ℤ) • sideSum m.e 4 5 1 3 +
        (1 : ℤ) • sideSum m.e 4 6 2 5 +
        (-1 : ℤ) • sideSum m.e 5 6 3 4 +
        (-1 : ℤ) • sideSum m.e 2 3 0 4 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 4 1, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 3, m.symm 5 4, m.symm 6 0, m.symm 6 2, m.symm 6 3, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8]

theorem unit82 (m : Model G)
    (h0 : paired m.e 4 5 2 3)
    (h1 : paired m.e 4 6 2 5)
    (h2 : paired m.e 2 4 3 6)
    (h3 : paired m.e 3 5 2 6)
    (h4 : paired m.e 3 4 5 6)
    (h5 : paired m.e 2 6 1 4) : False := by
  apply m.separate (a := 1) (b := 4) (c := 2) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 4 5 2 3 +
        (-1 : ℤ) • sideSum m.e 4 6 2 5 +
        (-1 : ℤ) • sideSum m.e 2 4 3 6 +
        (1 : ℤ) • sideSum m.e 3 5 2 6 +
        (-1 : ℤ) • sideSum m.e 3 4 5 6 +
        (1 : ℤ) • sideSum m.e 2 6 1 4 := by
      unfold sideSum
      rw [m.symm 2 1, m.symm 3 2, m.symm 4 2, m.symm 4 3, m.symm 5 2, m.symm 5 3, m.symm 6 1, m.symm 6 2, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5]

theorem unit83 (m : Model G)
    (h0 : paired m.e 3 6 0 4)
    (h1 : paired m.e 3 5 2 4)
    (h2 : paired m.e 0 3 2 5)
    (h3 : paired m.e 0 2 5 6)
    (h4 : paired m.e 2 3 0 6)
    (h5 : paired m.e 5 6 0 3) : False := by
  apply m.separate (a := 0) (b := 4) (c := 5) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 3 6 0 4 +
        (1 : ℤ) • sideSum m.e 3 5 2 4 +
        (1 : ℤ) • sideSum m.e 0 3 2 5 +
        (-1 : ℤ) • sideSum m.e 0 2 5 6 +
        (-1 : ℤ) • sideSum m.e 2 3 0 6 +
        (1 : ℤ) • sideSum m.e 5 6 0 3 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 3 0, m.symm 3 2, m.symm 5 0, m.symm 5 2, m.symm 5 3, m.symm 5 4, m.symm 6 0, m.symm 6 3, m.symm 6 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5]

end SevenDirections.Seeds
#print axioms SevenDirections.Seeds.unit72
#print axioms SevenDirections.Seeds.unit73
#print axioms SevenDirections.Seeds.unit74
#print axioms SevenDirections.Seeds.unit75
#print axioms SevenDirections.Seeds.unit76
#print axioms SevenDirections.Seeds.unit77
#print axioms SevenDirections.Seeds.unit78
#print axioms SevenDirections.Seeds.unit79
#print axioms SevenDirections.Seeds.unit80
#print axioms SevenDirections.Seeds.unit81
#print axioms SevenDirections.Seeds.unit82
#print axioms SevenDirections.Seeds.unit83
