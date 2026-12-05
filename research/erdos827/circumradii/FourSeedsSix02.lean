import FourSeedCore

/-! Integer combinations of paired-edge rows that violate separation. -/
namespace SevenDirections.Seeds

variable {G : Type*} [AddCommGroup G]

theorem six24 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 2 5 1 3)
    (h2 : paired m.e 1 2 0 5)
    (h3 : paired m.e 4 5 2 3)
    (h4 : paired m.e 2 4 0 3)
    (h5 : paired m.e 0 2 1 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 1 2 3 +
        (-1 : ℤ) • sideSum m.e 2 5 1 3 +
        (-1 : ℤ) • sideSum m.e 1 2 0 5 +
        (1 : ℤ) • sideSum m.e 4 5 2 3 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (1 : ℤ) • sideSum m.e 0 2 1 4 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 1, m.symm 5 2, m.symm 5 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5]

theorem six25 (m : Model G)
    (h0 : paired m.e 1 2 0 5)
    (h1 : paired m.e 1 5 2 4)
    (h2 : paired m.e 0 1 4 5)
    (h3 : paired m.e 2 5 0 4)
    (h4 : paired m.e 0 2 1 4)
    (h5 : paired m.e 1 2 3 4) : False := by
  apply m.separate (a := 1) (b := 2) (c := 3) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 1 2 0 5 +
        (-1 : ℤ) • sideSum m.e 1 5 2 4 +
        (1 : ℤ) • sideSum m.e 0 1 4 5 +
        (1 : ℤ) • sideSum m.e 2 5 0 4 +
        (-1 : ℤ) • sideSum m.e 0 2 1 4 +
        (1 : ℤ) • sideSum m.e 1 2 3 4 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 5 0, m.symm 5 2, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5]

theorem six26 (m : Model G)
    (h0 : paired m.e 1 2 0 5)
    (h1 : paired m.e 0 1 4 5)
    (h2 : paired m.e 0 2 1 4)
    (h3 : paired m.e 2 3 0 5)
    (h4 : paired m.e 3 4 2 5)
    (h5 : paired m.e 2 4 1 5) : False := by
  apply m.separate (a := 0) (b := 2) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 1 2 0 5 +
        (-1 : ℤ) • sideSum m.e 0 1 4 5 +
        (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 2 3 0 5 +
        (-1 : ℤ) • sideSum m.e 3 4 2 5 +
        (1 : ℤ) • sideSum m.e 2 4 1 5 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 2, m.symm 4 1, m.symm 4 2]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5]

theorem six27 (m : Model G)
    (h0 : paired m.e 0 3 1 4)
    (h1 : paired m.e 1 2 0 5)
    (h2 : paired m.e 3 5 0 1)
    (h3 : paired m.e 2 3 0 5)
    (h4 : paired m.e 2 5 1 3)
    (h5 : paired m.e 0 2 1 4)
    (h6 : paired m.e 3 4 2 5)
    (h7 : paired m.e 1 4 3 5) : False := by
  apply m.separate (a := 0) (b := 3) (c := 1) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 3 1 4 +
        (1 : ℤ) • sideSum m.e 1 2 0 5 +
        (1 : ℤ) • sideSum m.e 3 5 0 1 +
        (1 : ℤ) • sideSum m.e 2 3 0 5 +
        (-1 : ℤ) • sideSum m.e 2 5 1 3 +
        (-1 : ℤ) • sideSum m.e 0 2 1 4 +
        (1 : ℤ) • sideSum m.e 3 4 2 5 +
        (-1 : ℤ) • sideSum m.e 1 4 3 5 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7]

theorem six28 (m : Model G)
    (h0 : paired m.e 3 5 1 2)
    (h1 : paired m.e 0 5 2 4)
    (h2 : paired m.e 2 3 0 5)
    (h3 : paired m.e 1 4 2 5)
    (h4 : paired m.e 0 1 2 3)
    (h5 : paired m.e 2 4 0 3) : False := by
  apply m.separate (a := 2) (b := 3) (c := 4) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 3 5 1 2 +
        (1 : ℤ) • sideSum m.e 0 5 2 4 +
        (-1 : ℤ) • sideSum m.e 2 3 0 5 +
        (-1 : ℤ) • sideSum m.e 1 4 2 5 +
        (-1 : ℤ) • sideSum m.e 0 1 2 3 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 1, m.symm 5 2, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5]

theorem six29 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 3 4 1 5)
    (h2 : paired m.e 0 4 3 5)
    (h3 : paired m.e 1 2 3 4)
    (h4 : paired m.e 0 2 1 4)
    (h5 : paired m.e 0 3 1 4) : False := by
  apply m.separate (a := 0) (b := 3) (c := 2) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 3 +
        (1 : ℤ) • sideSum m.e 3 4 1 5 +
        (-1 : ℤ) • sideSum m.e 0 4 3 5 +
        (1 : ℤ) • sideSum m.e 1 2 3 4 +
        (-1 : ℤ) • sideSum m.e 0 2 1 4 +
        (1 : ℤ) • sideSum m.e 0 3 1 4 := by
      unfold sideSum
      rw [m.symm 2 1, m.symm 3 1, m.symm 3 2, m.symm 4 1, m.symm 4 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5]

theorem six30 (m : Model G)
    (h0 : paired m.e 4 5 1 3)
    (h1 : paired m.e 0 5 2 4)
    (h2 : paired m.e 0 5 1 3)
    (h3 : paired m.e 3 5 0 4)
    (h4 : paired m.e 0 2 3 5)
    (h5 : paired m.e 2 4 0 3)
    (h6 : paired m.e 0 3 1 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 3) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 4 5 1 3 +
        (-1 : ℤ) • sideSum m.e 0 5 2 4 +
        (-1 : ℤ) • sideSum m.e 0 5 1 3 +
        (1 : ℤ) • sideSum m.e 3 5 0 4 +
        (1 : ℤ) • sideSum m.e 0 2 3 5 +
        (1 : ℤ) • sideSum m.e 2 4 0 3 +
        (1 : ℤ) • sideSum m.e 0 3 1 4 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 3 0, m.symm 3 1, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem six31 (m : Model G)
    (h0 : paired m.e 1 3 2 4)
    (h1 : paired m.e 1 2 0 5)
    (h2 : paired m.e 0 1 4 5)
    (h3 : paired m.e 2 4 0 3)
    (h4 : paired m.e 1 5 2 3)
    (h5 : paired m.e 4 5 1 3)
    (h6 : paired m.e 0 3 1 4) : False := by
  apply m.separate (a := 0) (b := 1) (c := 4) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 1 3 2 4 +
        (-1 : ℤ) • sideSum m.e 1 2 0 5 +
        (-1 : ℤ) • sideSum m.e 0 1 4 5 +
        (-1 : ℤ) • sideSum m.e 2 4 0 3 +
        (1 : ℤ) • sideSum m.e 1 5 2 3 +
        (-1 : ℤ) • sideSum m.e 4 5 1 3 +
        (1 : ℤ) • sideSum m.e 0 3 1 4 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 1, m.symm 5 2, m.symm 5 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem six32 (m : Model G)
    (h0 : paired m.e 0 2 1 4)
    (h1 : paired m.e 2 5 1 3)
    (h2 : paired m.e 0 1 2 3)
    (h3 : paired m.e 4 5 0 2)
    (h4 : paired m.e 0 3 1 4)
    (h5 : paired m.e 2 3 0 5)
    (h6 : paired m.e 1 4 3 5)
    (h7 : paired m.e 0 5 3 4)
    (h8 : paired m.e 3 5 0 1)
    (h9 : paired m.e 2 4 1 5)
    (h10 : paired m.e 3 4 2 5) : False := by
  apply m.separate (a := 1) (b := 2) (c := 4) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 2 5 1 3 +
        (-1 : ℤ) • sideSum m.e 0 1 2 3 +
        (-1 : ℤ) • sideSum m.e 4 5 0 2 +
        (1 : ℤ) • sideSum m.e 0 3 1 4 +
        (1 : ℤ) • sideSum m.e 2 3 0 5 +
        (-1 : ℤ) • sideSum m.e 1 4 3 5 +
        (1 : ℤ) • sideSum m.e 0 5 3 4 +
        (1 : ℤ) • sideSum m.e 3 5 0 1 +
        (-1 : ℤ) • sideSum m.e 2 4 1 5 +
        (1 : ℤ) • sideSum m.e 3 4 2 5 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8, vanishes h9, vanishes h10]

theorem six33 (m : Model G)
    (h0 : paired m.e 0 5 1 2)
    (h1 : paired m.e 1 3 2 4)
    (h2 : paired m.e 0 2 1 4)
    (h3 : paired m.e 3 5 2 4)
    (h4 : paired m.e 0 5 3 4)
    (h5 : paired m.e 2 5 1 3)
    (h6 : paired m.e 0 1 2 3) : False := by
  apply m.separate (a := 1) (b := 2) (c := 3) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 5 1 2 +
        (-1 : ℤ) • sideSum m.e 1 3 2 4 +
        (-1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 3 5 2 4 +
        (1 : ℤ) • sideSum m.e 0 5 3 4 +
        (-1 : ℤ) • sideSum m.e 2 5 1 3 +
        (-1 : ℤ) • sideSum m.e 0 1 2 3 := by
      unfold sideSum
      rw [m.symm 2 1, m.symm 3 2, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem six34 (m : Model G)
    (h0 : paired m.e 0 1 2 3)
    (h1 : paired m.e 4 5 0 2)
    (h2 : paired m.e 0 2 1 4)
    (h3 : paired m.e 2 4 1 5)
    (h4 : paired m.e 0 5 3 4)
    (h5 : paired m.e 1 3 2 4)
    (h6 : paired m.e 0 3 1 4) : False := by
  apply m.separate (a := 0) (b := 3) (c := 2) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 1 2 3 +
        (1 : ℤ) • sideSum m.e 4 5 0 2 +
        (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (1 : ℤ) • sideSum m.e 2 4 1 5 +
        (-1 : ℤ) • sideSum m.e 0 5 3 4 +
        (1 : ℤ) • sideSum m.e 1 3 2 4 +
        (-1 : ℤ) • sideSum m.e 0 3 1 4 := by
      unfold sideSum
      rw [m.symm 2 1, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 5 0, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem six35 (m : Model G)
    (h0 : paired m.e 0 5 3 4)
    (h1 : paired m.e 1 5 0 2)
    (h2 : paired m.e 1 3 2 4)
    (h3 : paired m.e 2 5 1 3)
    (h4 : paired m.e 0 2 1 4)
    (h5 : paired m.e 2 5 0 4)
    (h6 : paired m.e 2 3 0 5) : False := by
  apply m.separate (a := 1) (b := 3) (c := 4) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 5 3 4 +
        (-1 : ℤ) • sideSum m.e 1 5 0 2 +
        (1 : ℤ) • sideSum m.e 1 3 2 4 +
        (1 : ℤ) • sideSum m.e 2 5 1 3 +
        (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (1 : ℤ) • sideSum m.e 2 5 0 4 +
        (-1 : ℤ) • sideSum m.e 2 3 0 5 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 2, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

end SevenDirections.Seeds
#print axioms SevenDirections.Seeds.six24
#print axioms SevenDirections.Seeds.six25
#print axioms SevenDirections.Seeds.six26
#print axioms SevenDirections.Seeds.six27
#print axioms SevenDirections.Seeds.six28
#print axioms SevenDirections.Seeds.six29
#print axioms SevenDirections.Seeds.six30
#print axioms SevenDirections.Seeds.six31
#print axioms SevenDirections.Seeds.six32
#print axioms SevenDirections.Seeds.six33
#print axioms SevenDirections.Seeds.six34
#print axioms SevenDirections.Seeds.six35
