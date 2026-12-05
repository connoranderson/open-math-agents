import Complementary
import StarWindows

open Finset
namespace ConvexRainbow

def weight37 (k : ℕ) : ℕ :=
  if k=0 then 0 else if k=21 ∨ k=27 then 2 else if 22≤k ∧ k≤26 then 0 else 1

def effective37 (m : ℕ) := m.choose 2 - (3*m-72)

theorem effective_thirty_seven {α : Type*} (A : Finset α) (m : α→ℕ)
    (cap : ∀i∈A,m i≤36) (hinges : ∀k<36,(∑i∈A,(m i-k))≤hingeCap 37 k) :
    (∑i∈A,effective37 (m i)) ≤ 263612 := by
  have cells : ∀ x : Fin 37, effective37 x.val ≤ ∑j∈range 36,weight37 j*(x.val-j) := by decide +kernel
  exact (score_bound A m (fun i=>effective37 (m i)) 37 weight37
    (fun i hi=>cells ⟨m i,by have:=cap i hi;omega⟩) hinges).trans
    (by decide +kernel)

theorem rich_budget {d t H k2 k3 k4 : ℕ}
    (degrees : 12*d≤H+6*t) (facets : H=k2+3*k3+6*k4)
    (charge : 32*k4≤8*d+156*(k2+k3)) : 42*d≤24*t+129*(k2+k3) := by omega

/-- Shadow incidences and the class budget from every near chord imply the
37-point conclusion. G covers poor quartets; M counts quintets with 2 or 3 poor facets. -/
theorem thirty_seven {α : Type*} (A : Finset α) (m : α→ℕ)
    (cap : ∀i∈A,m i≤36) (hinges : ∀k<36,(∑i∈A,(m i-k))≤hingeCap 37 k)
    (E D G M good : ℕ) (edges : E≤5967) (poor : D≤E)
    (shadow : 2*G+M≤54*D+6*7770) (charge : 42*D≤24*7770+129*M)
    (cover : 435897 + 2*E ≤ good + G + ∑i∈A,effective37 (m i)) :
    49≤good := by
  have := effective_thirty_seven A m cap hinges
  omega

def unitWeight (k : ℕ) : ℕ := if k=0 then 0 else 1

private theorem plainMoment {α : Type*} (A : Finset α) (m : α→ℕ) (n : ℕ)
    (cells : ∀x : Fin n,x.val.choose 2 ≤ ∑j∈range (n-1),unitWeight j*(x.val-j))
    (cap : ∀i∈A,m i<n) (hinges : ∀k<n-1,(∑i∈A,(m i-k))≤hingeCap n k) :
    (∑i∈A,(m i).choose 2) ≤ ∑j∈range (n-1),unitWeight j*hingeCap n j :=
  score_bound A m _ n unitWeight (fun i hi=>cells ⟨m i,cap i hi⟩) hinges

theorem thirty_eight {α : Type*} (A : Finset α) (m : α→ℕ)
    (cap : ∀i∈A,m i<38) (hinges : ∀k<37,(∑i∈A,(m i-k))≤hingeCap 38 k)
    (E D G good : ℕ) (edges : E≤6480) (poor : D≤E)
    (shadow : 5*G≤146*D+12*8436) (cover : 501942+4*E ≤ good+G+8436+∑i∈A,(m i).choose 2) :
    6610≤good := by
  have moment := plainMoment A m 38 (by decide +kernel) cap hinges
  have total : (∑j∈range 37,unitWeight j*hingeCap 38 j)=303354 := by decide +kernel
  have bound := moment.trans_eq total
  omega

theorem thirty_nine {α : Type*} (A : Finset α) (m : α→ℕ)
    (cap : ∀i∈A,m i<39) (hinges : ∀k<38,(∑i∈A,(m i-k))≤hingeCap 39 k)
    (E D G good : ℕ) (edges : E≤7011) (poor : D≤E)
    (shadow : 5*G≤151*D+12*9139) (cover : 575757+4*E ≤ good+G+9139+∑i∈A,(m i).choose 2) :
    23215≤good := by
  have moment := plainMoment A m 39 (by decide +kernel) cap hinges
  have total : (∑j∈range 38,unitWeight j*hingeCap 39 j)=337782 := by decide +kernel
  have bound := moment.trans_eq total
  omega

theorem forty_enhanced {α : Type*} (A : Finset α) (m : α→ℕ)
    (cap : ∀i∈A,m i<40) (hinges : ∀k<39,(∑i∈A,(m i-k))≤hingeCap 40 k)
    (E D G good : ℕ) (edges : E≤7581) (poor : D≤E)
    (shadow : 5*G≤156*D+12*9880) (cover : 658008+4*E ≤ good+G+9880+∑i∈A,(m i).choose 2) :
    43153≤good := by
  have moment := plainMoment A m 40 (by decide +kernel) cap hinges
  have total : (∑j∈range 39,unitWeight j*hingeCap 40 j)=375060 := by decide +kernel
  have bound := moment.trans_eq total
  omega

end ConvexRainbow
#print axioms ConvexRainbow.effective_thirty_seven
#print axioms ConvexRainbow.rich_budget
#print axioms ConvexRainbow.thirty_seven
#print axioms ConvexRainbow.thirty_eight
#print axioms ConvexRainbow.thirty_nine
#print axioms ConvexRainbow.forty_enhanced
