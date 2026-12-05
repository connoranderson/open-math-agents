import PaletteForty

open Finset
namespace ConvexRainbow

/-- A radius class of m link edges can hit at most 2m distinct vertices among
any specified 2k vertices. All arguments are finite and independent of geometry. -/
theorem local_support {α : Type*} [DecidableEq α] (X U : Finset α) (D : α→ℕ)
    (k m : ℕ) (sub : U⊆X) (near : U.card=2*k) (degreeSum : ∑x∈X,D x=2*m) :
    (U.filter (fun x=>0<D x)).card ≤ 2*min m k := by
  have ltU := card_le_card (filter_subset (fun x=>0<D x) U)
  rw [near] at ltU
  have count := sum_le_sum (s:=U) (f:=fun x=>if 0<D x then 1 else 0)
      (g:=D) (fun x _=>by split_ifs <;> omega)
  rw [←card_filter] at count
  have tot : ∑x∈U,D x ≤ ∑x∈X,D x := sum_le_sum_of_subset sub
  omega

/-- For each near chord, n-2 triangulating vertices use n-2-e distinct
colors, where e is the number of paired equal-radius completions. -/
theorem complementary {α : Type*} (A : Finset α) (m hits : α→ℕ)
    (k total tracks short : ℕ) (mass : ∑i∈A,m i=total)
    (bound : ∀i∈A,hits i≤2*min (m i) k)
    (incidence : (∑i∈A,hits i)+2*short=2*tracks) :
    (∑i∈A,(m i-k)) + tracks ≤ total + short := by
  have eq : (∑i∈A,(m i-k))+(∑i∈A,min (m i) k)=total := by
    rw [←sum_add_distrib,←mass]
    exact sum_congr rfl (fun _ _=>by omega)
  have b:=sum_le_sum bound
  rw [←mul_sum] at b
  omega

/-- Each degree-two vertex contributes two incidences with edges. At most m+z
such incidences are possible, where z edges have two degree-two endpoints. -/
theorem path_three_lower (N m degreeTwo paths : ℕ)
    (vertices : 2 * m ≤ N + degreeTwo) (edges : 2 * degreeTwo ≤ m + paths) :
    3*m - 2*N ≤ paths := by omega

def chordCap (n j : ℕ) : ℕ := min ((n-2)*j-1) (n*((n-2)/2))
def prefixCap (n k : ℕ) : ℕ := ∑j∈range k,chordCap n (j+1)
def hingeCap (n k : ℕ) : ℕ :=
  if 2*k≤n-1 then n*(n-1).choose 2 - n*k*(n-2) + prefixCap n k
  else prefixCap n (n-1-k)

/-- For odd N, the low and high exponent bounds meet without overlap; for even N
their middle entries coincide since all N nonapical vertices are used. -/
theorem hinge_from_rows {α : Type*} (A : Finset α) (m : α→ℕ) (n : ℕ)
    (lower : ∀k,2*k≤n-1 → (∑i∈A,(m i-k)) + n*k*(n-2) ≤ n*(n-1).choose 2 + prefixCap n k)
    (upper : ∀k,2*k≤n-1 → (∑i∈A,(m i+k-(n-1))) ≤ prefixCap n k)
    (k : ℕ) (hk : k<n-1) : (∑i∈A,(m i-k))≤hingeCap n k := by
  unfold hingeCap
  split_ifs with h
  · have l:=lower k h
    omega
  · have u:=upper (n-1-k) (by omega)
    refine (le_of_eq (sum_congr rfl (fun i _ => ?_))).trans u
    omega

/-- Sum any explicit nonnegative, finite, piecewise-linear majorant. -/
theorem score_bound {α : Type*} (A : Finset α) (m score : α→ℕ) (n : ℕ)
    (w : ℕ→ℕ) (cell : ∀i∈A, score i≤∑j∈range (n-1),w j*(m i-j))
    (hinge : ∀k<n-1,(∑i∈A,(m i-k))≤hingeCap n k) :
    ∑i∈A,score i ≤ ∑j∈range (n-1),w j*hingeCap n j := by
  calc
    _ ≤ ∑i∈A,∑j∈range (n-1),w j*(m i-j) := sum_le_sum cell
    _ = ∑j∈range (n-1),w j*(∑i∈A,(m i-j)) := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ _ := sum_le_sum (fun j hj=>Nat.mul_le_mul_left _ (hinge j (mem_range.mp hj)))

end ConvexRainbow
#print axioms ConvexRainbow.local_support
#print axioms ConvexRainbow.complementary
#print axioms ConvexRainbow.path_three_lower
#print axioms ConvexRainbow.hinge_from_rows
#print axioms ConvexRainbow.score_bound
