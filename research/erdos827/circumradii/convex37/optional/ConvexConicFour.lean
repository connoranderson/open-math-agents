import HyperbolaPosition

/-! A convex-position subset of a rectangular hyperbola meeting both its
branches has at most two sites on each branch. -/
open Finset Set EuclideanGeometry
noncomputable section
namespace RectangularCircumradii

/-- Interpolation of the three functions 1, x and 1/x gives barycentric
coordinates of the middle positive point with respect to two positive outer
points and a negative point. -/
theorem middle_in_triangle {t p q r : ℝ} (ht : t<0) (hp : 0<p) (pq : p<q) (qr : q<r) :
    point q∈convexHull ℝ ({point t,point p,point r}:Set Plane) := by
  let A := (-t)*(q-p)*(r-q)/(q*(p-t)*(r-t))
  let B := p*(q-t)*(r-q)/(q*(p-t)*(r-p))
  let C := r*(q-t)*(q-p)/(q*(r-t)*(r-p))
  have hq : 0<q:=lt_trans hp pq
  have hr : 0<r:=lt_trans hq qr
  have tp : 0<p-t := by linarith
  have tq : 0<q-t := by linarith
  have tr : 0<r-t := by linarith
  have pr : 0<r-p := by linarith
  have nt := neg_pos.mpr ht
  have qp := sub_pos.mpr pq
  have rq := sub_pos.mpr qr
  have hA : 0<A := by dsimp [A];positivity
  have hB : 0<B := by dsimp [B];positivity
  have hC : 0<C := by dsimp [C];positivity
  have total : A+B+C=1 := by
    dsimp [A,B,C]
    field_simp
    ring
  have wx : A*t+B*p+C*r=q := by
    dsimp [A,B,C]
    field_simp
    ring
  have wy : A*t⁻¹+B*p⁻¹+C*r⁻¹=q⁻¹ := by
    dsimp [A,B,C]
    field_simp [ne_of_lt ht,ne_of_gt hp,ne_of_gt hq,ne_of_gt hr]
    ring
  let sites : Fin 3→Plane := ![point t,point p,point r]
  let weights : Fin 3→ℝ := ![A,B,C]
  have inside (i : Fin 3) : sites i∈convexHull ℝ ({point t,point p,point r}:Set Plane) := by
    apply subset_convexHull
    fin_cases i <;> simp [sites]
  have blend := (convex_convexHull ℝ ({point t,point p,point r}:Set Plane)).sum_mem
    (t:=univ) (w:=weights) (z:=sites) (fun i _=>by fin_cases i <;> first | exact hA.le | exact hB.le | exact hC.le)
    (by simpa [weights,Fin.sum_univ_three,add_assoc] using total) (fun i _=>inside i)
  have eq : ∑i : Fin 3,weights i • sites i=point q := by
    rw [Fin.sum_univ_three]
    ext i
    fin_cases i
    · exact wx
    · exact wy
  rwa [eq] at blend

/-- Extremality at the selected sites alone suffices for the branch-count
obstruction. -/
theorem no_three_on_positive {S : Finset ℝ} (conv : ∀x∈S,
    point x∉convexHull ℝ (point '' (↑(S.erase x):Set ℝ)))
    {t : ℝ} (ht : t∈S) (tn : t<0) : (S.filter (fun x=>0<x)).card≤2 := by
  classical
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩:=two_lt_card.mp h
  have triangle {p q r : ℝ} (pS : p∈S) (qS : q∈S) (rS : r∈S) (p0 : 0<p)
      (pq : p<q) (qr : q<r) : False := by
    apply conv q qS
    apply convexHull_mono _ (middle_in_triangle tn p0 pq qr)
    intro z hz
    have tq : t≠q := by linarith
    rcases hz with (rfl|rfl|hz)
    · exact ⟨t,mem_erase.mpr ⟨tq,ht⟩,rfl⟩
    · exact ⟨p,mem_erase.mpr ⟨pq.ne,pS⟩,rfl⟩
    · rw [Set.mem_singleton_iff] at hz
      subst z
      exact ⟨r,mem_erase.mpr ⟨qr.ne.symm,rS⟩,rfl⟩
  obtain ⟨aS,ap⟩:=mem_filter.mp ha
  obtain ⟨bS,bp⟩:=mem_filter.mp hb
  obtain ⟨cS,cp⟩:=mem_filter.mp hc
  rcases ab.lt_or_gt with u|u <;> rcases ac.lt_or_gt with v|v <;> rcases bc.lt_or_gt with w|w <;>
    first | exact triangle aS bS cS ap u w | exact triangle aS cS bS ap v w
          | exact triangle bS aS cS bp u v | exact triangle bS cS aS bp w v
          | exact triangle cS aS bS cp v u | exact triangle cS bS aS cp w u

end RectangularCircumradii
#print axioms RectangularCircumradii.no_three_on_positive
