import SignedOrder

/-! For five squared parameters with no unit four-term product, any repeated
circumradius must have a pair of triangles with just one common point. -/
namespace RectangularCircumradii.Signed

theorem five_collision (x : Fin 5 → ℝ) (hp : ∀ i, 0<x i) (ord : StrictMono x) (nu : Nonunit x)
    (bad : ¬ FiveGood x) :
    F (x 0) (x 1) (x 2) = F (x 0) (x 3) (x 4) ∨
    F (x 0) (x 1) (x 2) = F (x 1) (x 3) (x 4) ∨
    F (x 0) (x 1) (x 2) = F (x 2) (x 3) (x 4) ∨
    F (x 0) (x 1) (x 3) = F (x 0) (x 2) (x 4) ∨
    F (x 0) (x 1) (x 3) = F (x 1) (x 2) (x 4) ∨
    F (x 0) (x 1) (x 3) = F (x 2) (x 3) (x 4) ∨
    F (x 0) (x 1) (x 4) = F (x 0) (x 2) (x 3) ∨
    F (x 0) (x 1) (x 4) = F (x 1) (x 2) (x 3) ∨
    F (x 0) (x 1) (x 4) = F (x 2) (x 3) (x 4) ∨
    F (x 0) (x 2) (x 3) = F (x 1) (x 2) (x 4) ∨
    F (x 0) (x 2) (x 3) = F (x 1) (x 3) (x 4) ∨
    F (x 0) (x 2) (x 4) = F (x 1) (x 2) (x 3) ∨
    F (x 0) (x 2) (x 4) = F (x 1) (x 3) (x 4) ∨
    F (x 0) (x 3) (x 4) = F (x 1) (x 2) (x 3) ∨
    F (x 0) (x 3) (x 4) = F (x 1) (x 2) (x 4) := by
  by_contra! none
  rcases none with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩
  apply bad
  unfold FiveGood
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  repeat' apply And.intro
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 0) (hp 1) (hp 2) (hp 3) (ord.injective.ne (by decide))
        (nu 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 0) (hp 1) (hp 2) (hp 4) (ord.injective.ne (by decide))
        (nu 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 0) (hp 2) (hp 1) (hp 3) (ord.injective.ne (by decide))
        (nu 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 0) (hp 2) (hp 1) (hp 4) (ord.injective.ne (by decide))
        (nu 0 2 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact h0
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 1) (hp 2) (hp 0) (hp 3) (ord.injective.ne (by decide))
        (nu 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 1) (hp 2) (hp 0) (hp 4) (ord.injective.ne (by decide))
        (nu 1 2 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact h1
  · exact h2
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 0) (hp 1) (hp 3) (hp 4) (ord.injective.ne (by decide))
        (nu 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 0) (hp 3) (hp 1) (hp 2) (ord.injective.ne (by decide))
        (nu 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact h3
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 0) (hp 3) (hp 1) (hp 4) (ord.injective.ne (by decide))
        (nu 0 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 1) (hp 3) (hp 0) (hp 2) (ord.injective.ne (by decide))
        (nu 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact h4
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 1) (hp 3) (hp 0) (hp 4) (ord.injective.ne (by decide))
        (nu 1 3 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact h5
  · exact h6
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 0) (hp 4) (hp 1) (hp 2) (ord.injective.ne (by decide))
        (nu 0 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 0) (hp 4) (hp 1) (hp 3) (ord.injective.ne (by decide))
        (nu 0 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact h7
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 1) (hp 4) (hp 0) (hp 2) (ord.injective.ne (by decide))
        (nu 1 4 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 1) (hp 4) (hp 0) (hp 3) (ord.injective.ne (by decide))
        (nu 1 4 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact h8
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 0) (hp 2) (hp 3) (hp 4) (ord.injective.ne (by decide))
        (nu 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 0) (hp 3) (hp 2) (hp 4) (ord.injective.ne (by decide))
        (nu 0 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 2) (hp 3) (hp 0) (hp 1) (ord.injective.ne (by decide))
        (nu 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact h9
  · exact h10
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 2) (hp 3) (hp 0) (hp 4) (ord.injective.ne (by decide))
        (nu 2 3 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 0) (hp 4) (hp 2) (hp 3) (ord.injective.ne (by decide))
        (nu 0 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact h11
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 2) (hp 4) (hp 0) (hp 1) (ord.injective.ne (by decide))
        (nu 2 4 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact h12
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 2) (hp 4) (hp 0) (hp 3) (ord.injective.ne (by decide))
        (nu 2 4 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact h13
  · exact h14
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 3) (hp 4) (hp 0) (hp 1) (ord.injective.ne (by decide))
        (nu 3 4 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 3) (hp 4) (hp 0) (hp 2) (ord.injective.ne (by decide))
        (nu 3 4 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 1) (hp 2) (hp 3) (hp 4) (ord.injective.ne (by decide))
        (nu 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 1) (hp 3) (hp 2) (hp 4) (ord.injective.ne (by decide))
        (nu 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 2) (hp 3) (hp 1) (hp 4) (ord.injective.ne (by decide))
        (nu 2 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 1) (hp 4) (hp 2) (hp 3) (ord.injective.ne (by decide))
        (nu 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 2) (hp 4) (hp 1) (hp 3) (ord.injective.ne (by decide))
        (nu 2 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa only [F,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using
      shared_edge_ne (hp 3) (hp 4) (hp 1) (hp 2) (ord.injective.ne (by decide))
        (nu 3 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · simp

end RectangularCircumradii.Signed
