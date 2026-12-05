import HighQuad
namespace RectangularCircumradii.High

theorem five_collision (x : Fin 5 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x) (bad : ¬ FiveGood x) :
    F (x 0) (x 1) (x 4) = F (x 0) (x 2) (x 3) ∨
    F (x 0) (x 1) (x 4) = F (x 1) (x 2) (x 3) ∨
    F (x 0) (x 2) (x 4) = F (x 1) (x 2) (x 3) ∨
    F (x 0) (x 3) (x 4) = F (x 1) (x 2) (x 3) ∨
    F (x 0) (x 3) (x 4) = F (x 1) (x 2) (x 4) := by
  by_contra! hnone
  rcases hnone with ⟨h0,h1,h2,h3,h4⟩
  apply bad
  unfold FiveGood
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  repeat' apply And.intro
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 2) (d := 0) (e := 1) (f := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 2) (d := 0) (e := 1) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 2) (d := 0) (e := 2) (f := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 2) (d := 0) (e := 2) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 2) (d := 0) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 2) (d := 1) (e := 2) (f := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 2) (d := 1) (e := 2) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 2) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 2) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 3) (d := 0) (e := 1) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 3) (d := 0) (e := 2) (f := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 3) (d := 0) (e := 2) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 3) (d := 0) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 3) (d := 1) (e := 2) (f := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 3) (d := 1) (e := 2) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 3) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 3) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact h0
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 4) (d := 0) (e := 2) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 4) (d := 0) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact h1
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 4) (d := 1) (e := 2) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 4) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 1) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 2) (c := 3) (d := 0) (e := 2) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 2) (c := 3) (d := 0) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 2) (c := 3) (d := 1) (e := 2) (f := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 2) (c := 3) (d := 1) (e := 2) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 2) (c := 3) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 2) (c := 3) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 2) (c := 4) (d := 0) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact h2
  · exact (high_coordinate hx qh hord (a := 0) (b := 2) (c := 4) (d := 1) (e := 2) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 2) (c := 4) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 2) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact h3
  · exact h4
  · exact (high_coordinate hx qh hord (a := 0) (b := 3) (c := 4) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 0) (b := 3) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 1) (b := 2) (c := 3) (d := 1) (e := 2) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 1) (b := 2) (c := 3) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 1) (b := 2) (c := 3) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 1) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 1) (b := 2) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · exact (high_coordinate hx qh hord (a := 1) (b := 3) (c := 4) (d := 2) (e := 3) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).ne
  · simp

theorem bad_subfive (x : Fin 7 → ℝ) (hx : ∀ i, 0 < x i) (qh : HighQuad x) (hord : StrictMono x)
    (hbad : ¬ SevenGood x) (v : Fin 5 → Fin 7) (hv : StrictMono v) :
    F ((x ∘ v) 0) ((x ∘ v) 1) ((x ∘ v) 4) = F ((x ∘ v) 0) ((x ∘ v) 2) ((x ∘ v) 3) ∨
    F ((x ∘ v) 0) ((x ∘ v) 1) ((x ∘ v) 4) = F ((x ∘ v) 1) ((x ∘ v) 2) ((x ∘ v) 3) ∨
    F ((x ∘ v) 0) ((x ∘ v) 2) ((x ∘ v) 4) = F ((x ∘ v) 1) ((x ∘ v) 2) ((x ∘ v) 3) ∨
    F ((x ∘ v) 0) ((x ∘ v) 3) ((x ∘ v) 4) = F ((x ∘ v) 1) ((x ∘ v) 2) ((x ∘ v) 3) ∨
    F ((x ∘ v) 0) ((x ∘ v) 3) ((x ∘ v) 4) = F ((x ∘ v) 1) ((x ∘ v) 2) ((x ∘ v) 4) :=
  five_collision (x ∘ v) (fun i => hx (v i)) (highQuad_comp qh hv.injective) (hord.comp hv) (fun h => hbad ⟨v,hv,h⟩)
end RectangularCircumradii.High
