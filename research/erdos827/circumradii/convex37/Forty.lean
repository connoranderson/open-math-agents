import ObserverWindows
import PaletteForty

open Finset
namespace ConvexRainbow

/-- Native arithmetic/combinatorics after the polygon is put into cyclic order.
e j counts collisions along chords at boundary separation j+1, for j<19. -/
theorem forty_from_counts {α β : Type*} [DecidableEq β] (A : Finset α)
    (m : α→ℕ) (X : α→Finset β) (D : α→β→ℕ) (near : α→ℕ→Finset β)
    (e : ℕ→ℕ) (E poor shadow overlap covered good : ℕ)
    (mass : ∑i∈A,m i=29640)
    (sizes : ∀i∈A,(X i).card=39)
    (degCap : ∀i∈A,∀x∈X i,D i x≤2)
    (degreeSum : ∀i∈A,∑x∈X i,D i x=2*m i)
    (subset : ∀i∈A,∀k≤19,near i k ⊆ X i)
    (nearCard : ∀i∈A,∀k≤19,(near i k).card=2*k)
    (incidence : ∀k≤19,
      (∑i∈A,((near i k).filter (fun x=>D i x=2)).card)=2*∑j∈range k,e j)
    (chords : ∀j<19,e j≤40*(j+1)) (diameters : E≤(∑j∈range 19,e j)+380)
    (dle : poor≤E) (shadowCount : 5*shadow+2*overlap≤180*poor)
    (tripleCount : 12*poor≤overlap+6*9880) (wedgeCount : 2*E≤9880+covered)
    (cover : 658008+2*E+covered≤good+shadow+∑i∈A,(m i).choose 2) : 380≤good := by
  have cap (i : α) (hi : i∈A) : m i≤39 := by
    have b := sum_le_sum (s:=X i) (fun x hx => degCap i hi x hx)
    rw [degreeSum i hi] at b
    simp only [sum_const,nsmul_eq_mul,sizes i hi] at b
    omega
  have hinge (k : ℕ) (hk : k≤19) : ∑i∈A,(m i+k-39)≤20*k*(k+1) := by
    apply le_trans _ (chord_prefix e chords k hk)
    apply cumulative A m (fun i => ((near i k).filter (fun x=>D i x=2)).card) 39 k _
      (fun i hi=>local_hinge (X i) (near i k) (D i) 39 k (m i) (subset i hi k hk)
        (sizes i hi) (nearCard i hi k hk) (degCap i hi) (degreeSum i hi))
      (incidence k hk)
  have el := chord_prefix e chords 19 le_rfl
  exact rainbow_forty (palette_forty A m cap mass hinge) (by omega)
    dle shadowCount tripleCount wedgeCount cover

end ConvexRainbow
#print axioms ConvexRainbow.forty_from_counts
