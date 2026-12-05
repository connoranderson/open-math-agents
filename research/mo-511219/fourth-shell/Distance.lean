import Mathlib

namespace EarDistance

theorem certify {V : Type*} (G : SimpleGraph V) (r : V) (p : V → ℤ)
    (nonneg : ∀ v, 0 ≤ p v) (zero : p r=0)
    (lip : ∀ x y, G.Adj x y → p y ≤ p x+1)
    (desc : ∀ x, x≠r → ∃ y, G.Adj x y ∧ p y < p x) (x : V) :
    G.Reachable r x ∧ (G.dist r x : ℤ)=p x := by
  classical
  have short (z : V) : ∃ w : G.Walk z r, w.length ≤ (p z).toNat := by
    induction h : (p z).toNat using Nat.strong_induction_on generalizing z with
    | h n ih =>
      by_cases e : z=r
      · subst z
        exact ⟨.nil, by simp⟩
      · obtain ⟨y,hy,less⟩ := desc z e
        have small : (p y).toNat<n := by have := nonneg y; have := nonneg z; omega
        obtain ⟨w,hw⟩ := ih _ small y rfl
        refine ⟨.cons hy w, ?_⟩
        simp only [SimpleGraph.Walk.length_cons]
        omega
  have lower {u v : V} (w : G.Walk u v) : p v ≤ p u+w.length := by
    induction w with
    | nil => simp
    | cons h w ih =>
      have e := lip _ _ h
      simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
      omega
  obtain ⟨w,hw⟩ := short x
  have reach : G.Reachable r x := ⟨w.reverse⟩
  obtain ⟨q,hq⟩ := reach.exists_walk_length_eq_dist
  have lo := lower q
  rw [zero,zero_add,hq] at lo
  have hi := G.dist_le w.reverse
  rw [SimpleGraph.Walk.length_reverse] at hi
  exact ⟨reach,by have := nonneg x; omega⟩

end EarDistance
