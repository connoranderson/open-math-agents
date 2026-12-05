import FourSeedCore

/-! Integer combinations of paired-edge rows that violate separation. -/
namespace SevenDirections.Seeds

variable {G : Type*} [AddCommGroup G]

theorem unit108 (m : Model G)
    (h0 : paired m.e 4 5 0 2)
    (h1 : paired m.e 2 5 3 4)
    (h2 : paired m.e 2 4 0 3)
    (h3 : paired m.e 0 4 5 6)
    (h4 : paired m.e 4 5 3 6)
    (h5 : paired m.e 1 5 2 6)
    (h6 : paired m.e 0 1 2 3) : False := by
  apply m.separate (a := 0) (b := 1) (c := 3) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 4 5 0 2 +
        (1 : ℤ) • sideSum m.e 2 5 3 4 +
        (-1 : ℤ) • sideSum m.e 2 4 0 3 +
        (-1 : ℤ) • sideSum m.e 0 4 5 6 +
        (-1 : ℤ) • sideSum m.e 4 5 3 6 +
        (1 : ℤ) • sideSum m.e 1 5 2 6 +
        (1 : ℤ) • sideSum m.e 0 1 2 3 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem unit109 (m : Model G)
    (h0 : paired m.e 1 3 4 6)
    (h1 : paired m.e 1 2 0 6)
    (h2 : paired m.e 1 4 3 5)
    (h3 : paired m.e 2 3 1 6)
    (h4 : paired m.e 1 6 0 5)
    (h5 : paired m.e 4 6 1 5) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 1 3 4 6 +
        (-1 : ℤ) • sideSum m.e 1 2 0 6 +
        (-1 : ℤ) • sideSum m.e 1 4 3 5 +
        (-1 : ℤ) • sideSum m.e 2 3 1 6 +
        (1 : ℤ) • sideSum m.e 1 6 0 5 +
        (-1 : ℤ) • sideSum m.e 4 6 1 5 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 3 1, m.symm 4 1, m.symm 4 3, m.symm 6 0, m.symm 6 1, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5]

theorem unit110 (m : Model G)
    (h0 : paired m.e 2 3 4 5)
    (h1 : paired m.e 5 6 1 3)
    (h2 : paired m.e 3 5 0 1)
    (h3 : paired m.e 2 6 3 5)
    (h4 : paired m.e 0 4 2 5)
    (h5 : paired m.e 4 6 0 5)
    (h6 : paired m.e 2 6 0 4)
    (h7 : paired m.e 0 2 3 4) : False := by
  apply m.separate (a := 1) (b := 4) (c := 3) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 2 3 4 5 +
        (1 : ℤ) • sideSum m.e 5 6 1 3 +
        (1 : ℤ) • sideSum m.e 3 5 0 1 +
        (-1 : ℤ) • sideSum m.e 2 6 3 5 +
        (1 : ℤ) • sideSum m.e 0 4 2 5 +
        (1 : ℤ) • sideSum m.e 4 6 0 5 +
        (-1 : ℤ) • sideSum m.e 2 6 0 4 +
        (-1 : ℤ) • sideSum m.e 0 2 3 4 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 3 0, m.symm 3 1, m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 3, m.symm 6 0, m.symm 6 1, m.symm 6 3, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7]

theorem unit111 (m : Model G)
    (h0 : paired m.e 0 4 2 6)
    (h1 : paired m.e 4 6 0 5)
    (h2 : paired m.e 2 5 4 6)
    (h3 : paired m.e 0 5 3 6)
    (h4 : paired m.e 2 3 0 4)
    (h5 : paired m.e 3 6 4 5) : False := by
  apply m.separate (a := 0) (b := 2) (c := 4) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 4 2 6 +
        (1 : ℤ) • sideSum m.e 4 6 0 5 +
        (1 : ℤ) • sideSum m.e 2 5 4 6 +
        (-1 : ℤ) • sideSum m.e 0 5 3 6 +
        (-1 : ℤ) • sideSum m.e 2 3 0 4 +
        (-1 : ℤ) • sideSum m.e 3 6 4 5 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 3 0, m.symm 4 0, m.symm 4 2, m.symm 5 3, m.symm 5 4, m.symm 6 0, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5]

theorem unit112 (m : Model G)
    (h0 : paired m.e 3 5 4 6)
    (h1 : paired m.e 3 6 2 4)
    (h2 : paired m.e 2 4 0 3)
    (h3 : paired m.e 3 4 0 6)
    (h4 : paired m.e 1 3 2 6)
    (h5 : paired m.e 1 6 2 5)
    (h6 : paired m.e 2 6 3 5)
    (h7 : paired m.e 4 6 1 5)
    (h8 : paired m.e 1 5 2 4)
    (h9 : paired m.e 1 4 3 5) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 3 5 4 6 +
        (1 : ℤ) • sideSum m.e 3 6 2 4 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (-1 : ℤ) • sideSum m.e 3 4 0 6 +
        (1 : ℤ) • sideSum m.e 1 3 2 6 +
        (-1 : ℤ) • sideSum m.e 1 6 2 5 +
        (-1 : ℤ) • sideSum m.e 2 6 3 5 +
        (1 : ℤ) • sideSum m.e 4 6 1 5 +
        (-1 : ℤ) • sideSum m.e 1 5 2 4 +
        (1 : ℤ) • sideSum m.e 1 4 3 5 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 3 0, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 2, m.symm 5 4, m.symm 6 1, m.symm 6 2, m.symm 6 3, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8, vanishes h9]

theorem unit113 (m : Model G)
    (h0 : paired m.e 1 6 2 4)
    (h1 : paired m.e 0 5 1 6)
    (h2 : paired m.e 2 5 0 1)
    (h3 : paired m.e 1 4 0 6)
    (h4 : paired m.e 4 6 0 5)
    (h5 : paired m.e 4 6 1 3)
    (h6 : paired m.e 4 5 3 6)
    (h7 : paired m.e 0 2 5 6)
    (h8 : paired m.e 5 6 1 2)
    (h9 : paired m.e 2 6 0 3)
    (h10 : paired m.e 1 5 4 6) : False := by
  apply m.separate (a := 0) (b := 3) (c := 2) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-2 : ℤ) • sideSum m.e 1 6 2 4 +
        (-1 : ℤ) • sideSum m.e 0 5 1 6 +
        (2 : ℤ) • sideSum m.e 2 5 0 1 +
        (1 : ℤ) • sideSum m.e 1 4 0 6 +
        (1 : ℤ) • sideSum m.e 4 6 0 5 +
        (1 : ℤ) • sideSum m.e 4 6 1 3 +
        (-1 : ℤ) • sideSum m.e 4 5 3 6 +
        (1 : ℤ) • sideSum m.e 0 2 5 6 +
        (1 : ℤ) • sideSum m.e 5 6 1 2 +
        (-1 : ℤ) • sideSum m.e 2 6 0 3 +
        (1 : ℤ) • sideSum m.e 1 5 4 6 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4, m.symm 6 0, m.symm 6 1, m.symm 6 2, m.symm 6 3, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8, vanishes h9, vanishes h10]

theorem unit114 (m : Model G)
    (h0 : paired m.e 2 5 4 6)
    (h1 : paired m.e 0 5 4 6)
    (h2 : paired m.e 5 6 0 1)
    (h3 : paired m.e 0 6 2 5)
    (h4 : paired m.e 2 4 0 5)
    (h5 : paired m.e 1 5 2 3)
    (h6 : paired m.e 1 4 2 5) : False := by
  apply m.separate (a := 1) (b := 5) (c := 3) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 2 5 4 6 +
        (1 : ℤ) • sideSum m.e 0 5 4 6 +
        (1 : ℤ) • sideSum m.e 5 6 0 1 +
        (-1 : ℤ) • sideSum m.e 0 6 2 5 +
        (1 : ℤ) • sideSum m.e 2 4 0 5 +
        (1 : ℤ) • sideSum m.e 1 5 2 3 +
        (-1 : ℤ) • sideSum m.e 1 4 2 5 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 4 0, m.symm 4 2, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4, m.symm 6 0, m.symm 6 1, m.symm 6 2, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem unit115 (m : Model G)
    (h0 : paired m.e 2 5 0 6)
    (h1 : paired m.e 1 6 0 5)
    (h2 : paired m.e 3 5 1 4)
    (h3 : paired m.e 0 2 4 6)
    (h4 : paired m.e 0 6 3 5)
    (h5 : paired m.e 4 5 0 2)
    (h6 : paired m.e 2 3 4 6)
    (h7 : paired m.e 3 5 2 6)
    (h8 : paired m.e 0 1 2 3)
    (h9 : paired m.e 0 4 1 5) : False := by
  apply m.separate (a := 1) (b := 3) (c := 2) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 2 5 0 6 +
        (-1 : ℤ) • sideSum m.e 1 6 0 5 +
        (-1 : ℤ) • sideSum m.e 3 5 1 4 +
        (-1 : ℤ) • sideSum m.e 0 2 4 6 +
        (1 : ℤ) • sideSum m.e 0 6 3 5 +
        (1 : ℤ) • sideSum m.e 4 5 0 2 +
        (-2 : ℤ) • sideSum m.e 2 3 4 6 +
        (-1 : ℤ) • sideSum m.e 3 5 2 6 +
        (-1 : ℤ) • sideSum m.e 0 1 2 3 +
        (1 : ℤ) • sideSum m.e 0 4 1 5 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 4, m.symm 6 0, m.symm 6 3, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8, vanishes h9]

theorem unit116 (m : Model G)
    (h0 : paired m.e 0 2 1 6)
    (h1 : paired m.e 2 6 0 5)
    (h2 : paired m.e 1 6 0 5)
    (h3 : paired m.e 5 6 1 2)
    (h4 : paired m.e 0 1 4 5)
    (h5 : paired m.e 2 4 1 5)
    (h6 : paired m.e 2 5 0 4)
    (h7 : paired m.e 4 6 0 1) : False := by
  apply m.separate (a := 1) (b := 2) (c := 4) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 2 1 6 +
        (1 : ℤ) • sideSum m.e 2 6 0 5 +
        (-1 : ℤ) • sideSum m.e 1 6 0 5 +
        (-1 : ℤ) • sideSum m.e 5 6 1 2 +
        (-1 : ℤ) • sideSum m.e 0 1 4 5 +
        (1 : ℤ) • sideSum m.e 2 4 1 5 +
        (-1 : ℤ) • sideSum m.e 2 5 0 4 +
        (1 : ℤ) • sideSum m.e 4 6 0 1 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 4 0, m.symm 4 1, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 4, m.symm 6 0, m.symm 6 1, m.symm 6 2, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7]

theorem unit117 (m : Model G)
    (h0 : paired m.e 1 6 0 3)
    (h1 : paired m.e 4 5 0 1)
    (h2 : paired m.e 2 3 4 6)
    (h3 : paired m.e 3 5 2 4)
    (h4 : paired m.e 2 5 3 6)
    (h5 : paired m.e 1 2 0 4)
    (h6 : paired m.e 3 5 0 1)
    (h7 : paired m.e 2 3 1 5)
    (h8 : paired m.e 4 6 0 5) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 1 6 0 3 +
        (1 : ℤ) • sideSum m.e 4 5 0 1 +
        (-1 : ℤ) • sideSum m.e 2 3 4 6 +
        (-1 : ℤ) • sideSum m.e 3 5 2 4 +
        (1 : ℤ) • sideSum m.e 2 5 3 6 +
        (-1 : ℤ) • sideSum m.e 1 2 0 4 +
        (-1 : ℤ) • sideSum m.e 3 5 0 1 +
        (-1 : ℤ) • sideSum m.e 2 3 1 5 +
        (-1 : ℤ) • sideSum m.e 4 6 0 5 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4, m.symm 6 0, m.symm 6 3, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8]

theorem unit118 (m : Model G)
    (h0 : paired m.e 3 6 1 4)
    (h1 : paired m.e 2 4 0 3)
    (h2 : paired m.e 3 4 2 6)
    (h3 : paired m.e 4 5 0 1)
    (h4 : paired m.e 4 6 1 2)
    (h5 : paired m.e 3 5 0 1)
    (h6 : paired m.e 2 3 1 6) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 3 6 1 4 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (-1 : ℤ) • sideSum m.e 3 4 2 6 +
        (1 : ℤ) • sideSum m.e 4 5 0 1 +
        (-1 : ℤ) • sideSum m.e 4 6 1 2 +
        (-1 : ℤ) • sideSum m.e 3 5 0 1 +
        (-1 : ℤ) • sideSum m.e 2 3 1 6 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 6 1, m.symm 6 2, m.symm 6 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

end SevenDirections.Seeds
#print axioms SevenDirections.Seeds.unit108
#print axioms SevenDirections.Seeds.unit109
#print axioms SevenDirections.Seeds.unit110
#print axioms SevenDirections.Seeds.unit111
#print axioms SevenDirections.Seeds.unit112
#print axioms SevenDirections.Seeds.unit113
#print axioms SevenDirections.Seeds.unit114
#print axioms SevenDirections.Seeds.unit115
#print axioms SevenDirections.Seeds.unit116
#print axioms SevenDirections.Seeds.unit117
#print axioms SevenDirections.Seeds.unit118
