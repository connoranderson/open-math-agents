import Mathlib

namespace ConvexRainbow.Examples

abbrev Point := ℤ × ℤ

def det (a b c : Point) : ℤ := (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)
def normSq (x : Point) : ℤ := x.1^2 + x.2^2
def normDiff (a b : Point) : ℤ := normSq (a.1-b.1,a.2-b.2)
def power (a b c d : Point) : ℤ :=
  normDiff a d * det d b c - normDiff b d * det d a c + normDiff c d * det d a b

/-- Integer determinant certificates for strict support of each edge in the prescribed
hull order, nondegeneracy, no common circle of four sites, and a radius-r link cycle.
The list of nonapical sites is in cycle order; the apex is index zero. -/
def check (p : Array Point) (hull : Array ℕ) (r : ℤ) : Bool := Id.run do
  let n := p.size
  if n < 4 || hull.size != n || p[0]! != (0,0) then return false
  for i in [:n] do
    if !(hull.contains i) then return false
    let left := hull[i]!
    let right := hull[(i+1)%n]!
    for j in [:n] do
      if j != left && j != right && det p[left]! p[right]! p[j]! ≤ 0 then return false
    for j in [i+1:n] do
      if i > 0 then
        let num := normSq p[i]! * normSq p[j]! * normDiff p[i]! p[j]!
        let den := 4 * (det (0,0) p[i]! p[j]!)^2
        if (num == r^2*den) != (j==i+1 || (i==1 && j+1==n)) then return false
      for k in [j+1:n] do
        if det p[i]! p[j]! p[k]! == 0 then return false
        for l in [k+1:n] do
          if power p[i]! p[j]! p[k]! p[l]! == 0 then return false
  return true

theorem five_cycle :
    check #[(0,0),(-17,-7),(-25,5),(-8,-12),(17,-17),(7,-17)] #[2,1,3,5,4,0] 13 =
      true := by decide +kernel

theorem six_cycle :
    check #[(0,0),(-8,0),(-1,7),(7,7),(4,8),(-5,5),(-9,-3)] #[6,0,3,4,2,5,1] 5 =
      true := by decide +kernel

end ConvexRainbow.Examples

#print axioms ConvexRainbow.Examples.five_cycle
#print axioms ConvexRainbow.Examples.six_cycle
