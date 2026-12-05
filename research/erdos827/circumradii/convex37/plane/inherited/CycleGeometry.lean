import FormalConjectures.ErdosProblems.«827»
import WedgeDefs

/-! Equal-radius cycles, central reflection, and diagonal collisions. -/

open EuclideanGeometry Erdos827 Finset
namespace CircumradiusCycles
noncomputable section

private theorem reflected_dist (s x y : ℝ²) : dist (s-x) (s-y) = dist x y := by
  rw [dist_eq_norm,dist_eq_norm,show s-x-(s-y)= -(x-y) by abel,norm_neg]

theorem centres_sum {a q c d : ℝ²} {r : ℝ} (haq : a ≠ q) (hcd : c ≠ d)
    (hca : dist a c = r) (hcq : dist q c = r)
    (hda : dist a d = r) (hdq : dist q d = r) : c+d = a+q := by
  let s := a+q
  have ra : s-q=a := by dsimp [s]; abel
  have rq : s-a=q := by dsimp [s]; abel
  have inv (o : ℝ²) (oa : dist a o = r) (oq : dist q o = r) :
      s-o=c ∨ s-o=d := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (r₁:=r) (r₂:=r) (by simp) haq hcd
    · rwa [dist_comm]
    · rwa [dist_comm]
    · rw [←ra,reflected_dist,dist_comm,oq]
    · rwa [dist_comm]
    · rwa [dist_comm]
    · rw [←rq,reflected_dist,dist_comm,oa]
  rcases inv c hca hcq with fixed | yes
  · rcases inv d hda hdq with no | both
    · exact False.elim (hcd (by rw [←fixed] at no; exact (sub_right_inj.mp no).symm))
    · exfalso
      apply hcd
      ext i
      have h := congrArg (fun z : ℝ² => z i) fixed
      have h' := congrArg (fun z : ℝ² => z i) both
      change s i - c i = c i at h
      change s i - d i = d i at h'
      linarith
  · change c+d=s
    rw [←yes]
    abel

private theorem four_distinct_not_on {X : Finset ℝ²} (hx : NoFourConcyclic (X : Set ℝ²))
    {a b d e o : ℝ²} {r : ℝ} (mem : ({a,b,d,e} : Finset ℝ²) ⊆ X)
    (card : ({a,b,d,e} : Finset ℝ²).card=4)
    (ha : dist a o=r) (hb : dist b o=r) (hd : dist d o=r) (he : dist e o=r) : False := by
  apply hx (↑({a,b,d,e} : Finset ℝ²)) (Finset.coe_subset.mpr mem)
    (by simpa only [Set.ncard_coe_finset] using card)
  refine ⟨o,r,fun z hz => ?_⟩
  change z ∈ ({a,b,d,e} : Finset ℝ²) at hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl <;> assumption

/-- Cyclic order is indexed by addition modulo four. -/
def triangle (a : ℝ²) (q : Fin 4 → ℝ²) (i : Fin 4) : Finset ℝ² := {a,q i,q (i+1)}

def outer (q : Fin 4 → ℝ²) : Finset ℝ² := univ.image q

theorem parallelogram_of_circles {X : Finset ℝ²} (hx : NoFourConcyclic (X : Set ℝ²))
    {a : ℝ²} {q : Fin 4 → ℝ²} {r : ℝ} (ha : a ∈ X) (hq : ∀ i, q i ∈ X)
    (hi : Function.Injective q) (hn : ∀ i, a ≠ q i)
    (circle : ∀ i, OnCircleOfRadius (triangle a q i) r) : q 0+q 2 = q 1+q 3 := by
  choose c hc using circle
  have h0 (i : Fin 4) : dist a (c i) = r := hc i _ (by simp [triangle])
  have h1 (i : Fin 4) : dist (q i) (c i) = r := hc i _ (by simp [triangle])
  have h2 (i : Fin 4) : dist (q (i+1)) (c i) = r := hc i _ (by simp [triangle])
  have idx : ∀ i : Fin 4, i ≠ i+1 ∧ i ≠ i+1+1 ∧ i+1 ≠ i+1+1 := by decide
  have adj (i : Fin 4) : c i ≠ c (i+1) := by
    intro e
    have u := (idx i).1
    have v := (idx i).2.1
    have w := (idx i).2.2
    apply four_distinct_not_on hx (a:=a) (b:=q i) (d:=q (i+1)) (e:=q (i+1+1)) (o:=c i) (r:=r)
    · simp [insert_subset_iff, ha, hq]
    · simp [hn,hi.ne u,hi.ne v,hi.ne w]
    · exact h0 i
    · exact h1 i
    · exact h2 i
    · rw [e]; exact h2 (i+1)
  have key (i : Fin 4) : c i + c (i+1) = a + q (i+1) :=
    centres_sum (hn _) (adj i) (h0 i) (h2 i) (h0 (i+1)) (h1 (i+1))
  have e0 : c 0+c 1=a+q 1 := key 0
  have e1 : c 1+c 2=a+q 2 := key 1
  have e2 : c 2+c 3=a+q 3 := key 2
  have e3 : c 3+c 0=a+q 0 := key 3
  linear_combination (norm := abel) e0 - e1 + e2 - e3

end
end CircumradiusCycles
