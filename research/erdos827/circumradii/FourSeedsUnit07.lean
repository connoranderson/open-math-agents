import FourSeedCore

/-! Integer combinations of paired-edge rows that violate separation. -/
namespace SevenDirections.Seeds

variable {G : Type*} [AddCommGroup G]

theorem unit84 (m : Model G)
    (h0 : paired m.e 0 3 4 6)
    (h1 : paired m.e 3 6 4 5)
    (h2 : paired m.e 4 6 0 5)
    (h3 : paired m.e 2 5 3 6)
    (h4 : paired m.e 1 6 2 5)
    (h5 : paired m.e 1 4 3 6)
    (h6 : paired m.e 1 2 4 6)
    (h7 : paired m.e 4 5 1 3)
    (h8 : paired m.e 2 6 0 1)
    (h9 : paired m.e 3 4 2 5)
    (h10 : paired m.e 0 1 2 3)
    (h11 : paired m.e 2 3 0 6) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 3 4 6 +
        (-1 : ℤ) • sideSum m.e 3 6 4 5 +
        (1 : ℤ) • sideSum m.e 4 6 0 5 +
        (-1 : ℤ) • sideSum m.e 2 5 3 6 +
        (1 : ℤ) • sideSum m.e 1 6 2 5 +
        (1 : ℤ) • sideSum m.e 1 4 3 6 +
        (-1 : ℤ) • sideSum m.e 1 2 4 6 +
        (1 : ℤ) • sideSum m.e 4 5 1 3 +
        (-1 : ℤ) • sideSum m.e 2 6 0 1 +
        (1 : ℤ) • sideSum m.e 3 4 2 5 +
        (1 : ℤ) • sideSum m.e 0 1 2 3 +
        (1 : ℤ) • sideSum m.e 2 3 0 6 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 4 3, m.symm 5 1, m.symm 5 3, m.symm 6 0, m.symm 6 1, m.symm 6 2, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8, vanishes h9, vanishes h10, vanishes h11]

theorem unit85 (m : Model G)
    (h0 : paired m.e 1 3 0 6)
    (h1 : paired m.e 1 5 0 3)
    (h2 : paired m.e 4 5 1 2)
    (h3 : paired m.e 3 6 0 2)
    (h4 : paired m.e 4 6 0 3)
    (h5 : paired m.e 0 1 4 6)
    (h6 : paired m.e 1 2 3 5)
    (h7 : paired m.e 0 2 5 6) : False := by
  apply m.separate (a := 2) (b := 3) (c := 4) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 1 3 0 6 +
        (-1 : ℤ) • sideSum m.e 1 5 0 3 +
        (1 : ℤ) • sideSum m.e 4 5 1 2 +
        (1 : ℤ) • sideSum m.e 3 6 0 2 +
        (-1 : ℤ) • sideSum m.e 4 6 0 3 +
        (1 : ℤ) • sideSum m.e 0 1 4 6 +
        (1 : ℤ) • sideSum m.e 1 2 3 5 +
        (-1 : ℤ) • sideSum m.e 0 2 5 6 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 3 0, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 6 0, m.symm 6 2, m.symm 6 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7]

theorem unit86 (m : Model G)
    (h0 : paired m.e 2 5 0 1)
    (h1 : paired m.e 1 4 0 2)
    (h2 : paired m.e 1 2 3 5)
    (h3 : paired m.e 0 1 2 3)
    (h4 : paired m.e 4 6 2 5)
    (h5 : paired m.e 2 3 4 6)
    (h6 : paired m.e 2 4 3 5)
    (h7 : paired m.e 0 2 5 6)
    (h8 : paired m.e 2 6 1 3)
    (h9 : paired m.e 1 6 0 5)
    (h10 : paired m.e 3 6 0 2)
    (h11 : paired m.e 4 5 1 2) : False := by
  apply m.separate (a := 0) (b := 1) (c := 4) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 2 5 0 1 +
        (-1 : ℤ) • sideSum m.e 1 4 0 2 +
        (-1 : ℤ) • sideSum m.e 1 2 3 5 +
        (-1 : ℤ) • sideSum m.e 0 1 2 3 +
        (-1 : ℤ) • sideSum m.e 4 6 2 5 +
        (1 : ℤ) • sideSum m.e 2 3 4 6 +
        (-1 : ℤ) • sideSum m.e 2 4 3 5 +
        (1 : ℤ) • sideSum m.e 0 2 5 6 +
        (-1 : ℤ) • sideSum m.e 2 6 1 3 +
        (1 : ℤ) • sideSum m.e 1 6 0 5 +
        (1 : ℤ) • sideSum m.e 3 6 0 2 +
        (-1 : ℤ) • sideSum m.e 4 5 1 2 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 6 0, m.symm 6 1, m.symm 6 2, m.symm 6 3, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8, vanishes h9, vanishes h10, vanishes h11]

theorem unit87 (m : Model G)
    (h0 : paired m.e 5 6 1 4)
    (h1 : paired m.e 3 4 2 6)
    (h2 : paired m.e 0 2 5 6)
    (h3 : paired m.e 1 4 3 5)
    (h4 : paired m.e 0 3 1 6)
    (h5 : paired m.e 4 6 2 5)
    (h6 : paired m.e 1 2 0 6)
    (h7 : paired m.e 2 4 3 5)
    (h8 : paired m.e 2 5 3 6) : False := by
  apply m.separate (a := 0) (b := 3) (c := 2) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 5 6 1 4 +
        (1 : ℤ) • sideSum m.e 3 4 2 6 +
        (-1 : ℤ) • sideSum m.e 0 2 5 6 +
        (1 : ℤ) • sideSum m.e 1 4 3 5 +
        (1 : ℤ) • sideSum m.e 0 3 1 6 +
        (1 : ℤ) • sideSum m.e 4 6 2 5 +
        (-1 : ℤ) • sideSum m.e 1 2 0 6 +
        (-1 : ℤ) • sideSum m.e 2 4 3 5 +
        (-1 : ℤ) • sideSum m.e 2 5 3 6 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 3 1, m.symm 3 2, m.symm 4 2, m.symm 4 3, m.symm 5 1, m.symm 5 3, m.symm 5 4, m.symm 6 1, m.symm 6 2, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8]

theorem unit88 (m : Model G)
    (h0 : paired m.e 3 6 0 2)
    (h1 : paired m.e 1 6 3 4)
    (h2 : paired m.e 1 3 2 4)
    (h3 : paired m.e 1 3 5 6)
    (h4 : paired m.e 0 1 4 6)
    (h5 : paired m.e 4 5 1 2)
    (h6 : paired m.e 0 5 2 4)
    (h7 : paired m.e 4 6 2 5)
    (h8 : paired m.e 3 6 4 5) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 3 6 0 2 +
        (1 : ℤ) • sideSum m.e 1 6 3 4 +
        (-1 : ℤ) • sideSum m.e 1 3 2 4 +
        (-1 : ℤ) • sideSum m.e 1 3 5 6 +
        (-1 : ℤ) • sideSum m.e 0 1 4 6 +
        (-1 : ℤ) • sideSum m.e 4 5 1 2 +
        (1 : ℤ) • sideSum m.e 0 5 2 4 +
        (1 : ℤ) • sideSum m.e 4 6 2 5 +
        (-1 : ℤ) • sideSum m.e 3 6 4 5 := by
      unfold sideSum
      rw [m.symm 3 0, m.symm 3 2, m.symm 4 1, m.symm 4 2, m.symm 5 1, m.symm 5 2, m.symm 5 4, m.symm 6 0, m.symm 6 2, m.symm 6 3, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8]

theorem unit89 (m : Model G)
    (h0 : paired m.e 1 5 2 6)
    (h1 : paired m.e 0 1 2 3)
    (h2 : paired m.e 1 4 0 5)
    (h3 : paired m.e 1 5 3 4)
    (h4 : paired m.e 1 3 4 6)
    (h5 : paired m.e 0 2 3 5)
    (h6 : paired m.e 1 2 0 6)
    (h7 : paired m.e 5 6 1 3)
    (h8 : paired m.e 4 5 0 3)
    (h9 : paired m.e 3 6 1 2) : False := by
  apply m.separate (a := 1) (b := 5) (c := 3) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 1 5 2 6 +
        (-1 : ℤ) • sideSum m.e 0 1 2 3 +
        (1 : ℤ) • sideSum m.e 1 4 0 5 +
        (-1 : ℤ) • sideSum m.e 1 5 3 4 +
        (1 : ℤ) • sideSum m.e 1 3 4 6 +
        (1 : ℤ) • sideSum m.e 0 2 3 5 +
        (-1 : ℤ) • sideSum m.e 1 2 0 6 +
        (-1 : ℤ) • sideSum m.e 5 6 1 3 +
        (1 : ℤ) • sideSum m.e 4 5 0 3 +
        (1 : ℤ) • sideSum m.e 3 6 1 2 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4, m.symm 6 1, m.symm 6 2, m.symm 6 3]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8, vanishes h9]

theorem unit90 (m : Model G)
    (h0 : paired m.e 0 5 4 6)
    (h1 : paired m.e 1 6 3 5)
    (h2 : paired m.e 4 6 0 2)
    (h3 : paired m.e 4 5 2 3)
    (h4 : paired m.e 5 6 0 3)
    (h5 : paired m.e 5 6 1 2)
    (h6 : paired m.e 0 1 5 6) : False := by
  apply m.separate (a := 1) (b := 4) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 5 4 6 +
        (1 : ℤ) • sideSum m.e 1 6 3 5 +
        (1 : ℤ) • sideSum m.e 4 6 0 2 +
        (-1 : ℤ) • sideSum m.e 4 5 2 3 +
        (-1 : ℤ) • sideSum m.e 5 6 0 3 +
        (-1 : ℤ) • sideSum m.e 5 6 1 2 +
        (1 : ℤ) • sideSum m.e 0 1 5 6 := by
      unfold sideSum
      rw [m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 2, m.symm 5 3, m.symm 5 4, m.symm 6 0, m.symm 6 1, m.symm 6 2, m.symm 6 3, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6]

theorem unit91 (m : Model G)
    (h0 : paired m.e 0 2 3 6)
    (h1 : paired m.e 0 2 1 4)
    (h2 : paired m.e 2 5 3 6)
    (h3 : paired m.e 4 5 2 3)
    (h4 : paired m.e 0 4 1 5)
    (h5 : paired m.e 1 4 3 5)
    (h6 : paired m.e 0 1 5 6)
    (h7 : paired m.e 4 6 0 1)
    (h8 : paired m.e 2 6 0 5) : False := by
  apply m.separate (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 0 2 3 6 +
        (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 2 5 3 6 +
        (1 : ℤ) • sideSum m.e 4 5 2 3 +
        (-1 : ℤ) • sideSum m.e 0 4 1 5 +
        (1 : ℤ) • sideSum m.e 1 4 3 5 +
        (1 : ℤ) • sideSum m.e 0 1 5 6 +
        (-1 : ℤ) • sideSum m.e 4 6 0 1 +
        (1 : ℤ) • sideSum m.e 2 6 0 5 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 4 0, m.symm 4 1, m.symm 4 2, m.symm 4 3, m.symm 5 2, m.symm 5 3, m.symm 6 0, m.symm 6 1, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8]

theorem unit92 (m : Model G)
    (h0 : paired m.e 0 6 2 4)
    (h1 : paired m.e 2 4 5 6)
    (h2 : paired m.e 2 3 4 6)
    (h3 : paired m.e 5 6 0 4)
    (h4 : paired m.e 4 5 0 2)
    (h5 : paired m.e 0 3 2 6) : False := by
  apply m.separate (a := 2) (b := 4) (c := 3) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 0 6 2 4 +
        (-1 : ℤ) • sideSum m.e 2 4 5 6 +
        (1 : ℤ) • sideSum m.e 2 3 4 6 +
        (-1 : ℤ) • sideSum m.e 5 6 0 4 +
        (-1 : ℤ) • sideSum m.e 4 5 0 2 +
        (-1 : ℤ) • sideSum m.e 0 3 2 6 := by
      unfold sideSum
      rw [m.symm 3 2, m.symm 4 0, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 2, m.symm 5 4, m.symm 6 0, m.symm 6 2, m.symm 6 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5]

theorem unit93 (m : Model G)
    (h0 : paired m.e 2 3 1 5)
    (h1 : paired m.e 1 5 3 6)
    (h2 : paired m.e 0 5 1 6)
    (h3 : paired m.e 1 4 0 6)
    (h4 : paired m.e 0 3 5 6)
    (h5 : paired m.e 4 6 2 5)
    (h6 : paired m.e 2 5 1 6)
    (h7 : paired m.e 5 6 3 4) : False := by
  apply m.separate (a := 0) (b := 2) (c := 4) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (1 : ℤ) • sideSum m.e 2 3 1 5 +
        (1 : ℤ) • sideSum m.e 1 5 3 6 +
        (1 : ℤ) • sideSum m.e 0 5 1 6 +
        (-1 : ℤ) • sideSum m.e 1 4 0 6 +
        (-1 : ℤ) • sideSum m.e 0 3 5 6 +
        (-1 : ℤ) • sideSum m.e 4 6 2 5 +
        (-1 : ℤ) • sideSum m.e 2 5 1 6 +
        (1 : ℤ) • sideSum m.e 5 6 3 4 := by
      unfold sideSum
      rw [m.symm 1 0, m.symm 2 1, m.symm 3 1, m.symm 4 0, m.symm 4 2, m.symm 5 1, m.symm 5 3, m.symm 5 4, m.symm 6 2, m.symm 6 3, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7]

theorem unit94 (m : Model G)
    (h0 : paired m.e 4 5 0 3)
    (h1 : paired m.e 3 5 1 4)
    (h2 : paired m.e 3 6 0 2)
    (h3 : paired m.e 1 6 2 4)
    (h4 : paired m.e 1 3 2 5)
    (h5 : paired m.e 3 4 0 1) : False := by
  apply m.separate (a := 0) (b := 4) (c := 5) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 4 5 0 3 +
        (1 : ℤ) • sideSum m.e 3 5 1 4 +
        (1 : ℤ) • sideSum m.e 3 6 0 2 +
        (-1 : ℤ) • sideSum m.e 1 6 2 4 +
        (1 : ℤ) • sideSum m.e 1 3 2 5 +
        (-1 : ℤ) • sideSum m.e 3 4 0 1 := by
      unfold sideSum
      rw [m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 4 0, m.symm 4 1, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 3, m.symm 5 4, m.symm 6 0, m.symm 6 2, m.symm 6 4]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5]

theorem unit95 (m : Model G)
    (h0 : paired m.e 3 5 0 4)
    (h1 : paired m.e 2 5 4 6)
    (h2 : paired m.e 0 6 4 5)
    (h3 : paired m.e 0 2 1 4)
    (h4 : paired m.e 2 3 0 6)
    (h5 : paired m.e 0 5 1 6)
    (h6 : paired m.e 4 6 3 5)
    (h7 : paired m.e 1 4 2 6)
    (h8 : paired m.e 0 3 2 4)
    (h9 : paired m.e 3 6 1 4)
    (h10 : paired m.e 1 2 3 6)
    (h11 : paired m.e 0 2 5 6) : False := by
  apply m.separate (a := 1) (b := 2) (c := 5) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    _ = (-1 : ℤ) • sideSum m.e 3 5 0 4 +
        (2 : ℤ) • sideSum m.e 2 5 4 6 +
        (-2 : ℤ) • sideSum m.e 0 6 4 5 +
        (1 : ℤ) • sideSum m.e 0 2 1 4 +
        (-1 : ℤ) • sideSum m.e 2 3 0 6 +
        (-1 : ℤ) • sideSum m.e 0 5 1 6 +
        (1 : ℤ) • sideSum m.e 4 6 3 5 +
        (1 : ℤ) • sideSum m.e 1 4 2 6 +
        (1 : ℤ) • sideSum m.e 0 3 2 4 +
        (1 : ℤ) • sideSum m.e 3 6 1 4 +
        (-1 : ℤ) • sideSum m.e 1 2 3 6 +
        (1 : ℤ) • sideSum m.e 0 2 5 6 := by
      unfold sideSum
      rw [m.symm 2 0, m.symm 2 1, m.symm 3 0, m.symm 3 1, m.symm 3 2, m.symm 4 2, m.symm 4 3, m.symm 5 0, m.symm 5 1, m.symm 5 4, m.symm 6 1, m.symm 6 3, m.symm 6 4, m.symm 6 5]
      abel
    _ = 0 := by simp [vanishes h0, vanishes h1, vanishes h2, vanishes h3, vanishes h4, vanishes h5, vanishes h6, vanishes h7, vanishes h8, vanishes h9, vanishes h10, vanishes h11]

end SevenDirections.Seeds
#print axioms SevenDirections.Seeds.unit84
#print axioms SevenDirections.Seeds.unit85
#print axioms SevenDirections.Seeds.unit86
#print axioms SevenDirections.Seeds.unit87
#print axioms SevenDirections.Seeds.unit88
#print axioms SevenDirections.Seeds.unit89
#print axioms SevenDirections.Seeds.unit90
#print axioms SevenDirections.Seeds.unit91
#print axioms SevenDirections.Seeds.unit92
#print axioms SevenDirections.Seeds.unit93
#print axioms SevenDirections.Seeds.unit94
#print axioms SevenDirections.Seeds.unit95
