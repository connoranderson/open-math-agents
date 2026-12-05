import ChordWeak

/-! A strict supporting vertex and a radial ordering give a positive planar orientation. -/

open Finset EuclideanGeometry Erdos827 RectangularCircumradii
open scoped ComplexConjugate
noncomputable section
namespace ConvexFiveOrder

def Xc (a : Plane) : ℝ := (toComplex a).re
def Yc (a : Plane) : ℝ := (toComplex a).im
def delta (o a b : Plane) : ℝ :=
  (Xc a-Xc o)*(Yc b-Yc o) - (Yc a-Yc o)*(Xc b-Xc o)
def axis (t : ℝ) (a : Plane) := Xc a+t*Yc a
def slope (t : ℝ) (o a : Plane) := (Yc a-Yc o)/(axis t a-axis t o)

theorem injective_axis (X : Finset Plane) : ∃t : ℝ, Set.InjOn (axis t) (X:Set Plane) := by
  classical
  let bad (w : Plane×Plane) := (Xc w.1-Xc w.2)/(Yc w.2-Yc w.1)
  obtain ⟨t,avoid⟩:=Infinite.exists_notMem_finset ((X×ˢX).image bad)
  refine ⟨t,?_⟩
  intro a ha b hb eq
  dsimp [axis] at eq
  by_cases same : Yc a=Yc b
  · apply toComplex.injective
    exact Complex.ext (by change Xc a=Xc b; rw [same] at eq;linarith) same
  · exfalso
    apply avoid
    apply mem_image.mpr
    refine ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩
    change (Xc a-Xc b)/(Yc b-Yc a)=t
    apply (div_eq_iff (sub_ne_zero.mpr (Ne.symm same))).mpr
    linarith only [eq]

theorem delta_ne {X : Finset Plane} (gp : InGeneralPosition (X:Set Plane))
    {o a b : Plane} (ho : o∈X) (ha : a∈X) (hb : b∈X)
    (ao : a≠o) (bo : b≠o) (ab : a≠b) : delta o a b ≠ 0 := by
  intro h
  apply gp.1 ha hb ho ab bo ao
  apply (ChordDirections.collinear_iff_equal_edges ao bo).mpr
  unfold ChordDirections.edge
  have nz {x : ℂ} (h : x≠0) : conj x≠0 := by
    simpa only [map_zero] using (starRingEnd ℂ).injective.ne h
  apply (div_eq_div_iff (nz (sub_ne_zero.mpr (toComplex.injective.ne ao)))
    (nz (sub_ne_zero.mpr (toComplex.injective.ne bo)))).mpr
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  · simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
    unfold delta Xc Yc at h
    linear_combination -2*h

theorem slope_det (t : ℝ) (o a b : Plane)
    (ao : 0<axis t a-axis t o) (bo : 0<axis t b-axis t o) :
     slope t o a < slope t o b ↔ 0<delta o a b := by
  unfold slope
  rw [div_lt_div_iff₀ ao bo]
  unfold delta axis at *
  constructor <;> intro h <;> linarith only [h]

theorem middle_mem {o a b c : Plane} (left : 0<delta o a b)
    (right : 0<delta o b c) (wide : 0<delta o a c) (wrong : delta a b c≤0) :
    b∈convexHull ℝ ({o,a,c}:Set Plane) := by
  let A:=delta o b c/delta o a c
  let C:=delta o a b/delta o a c
  let O:=1-A-C
  have ha : 0≤A := (div_pos right wide).le
  have hc : 0≤C := (div_pos left wide).le
  have sum : delta o b c+delta o a b≤delta o a c := by
    unfold delta at *
    linarith only [wrong]
  have ho : 0≤O := by
    have l : A+C≤1 := by
      change _/_+_/_≤1
      rw [←add_div,div_le_iff₀ wide,one_mul]
      exact sum
    dsimp [O]
    linarith
  have denom := wide.ne'
  have xeq : O*Xc o+A*Xc a+C*Xc c=Xc b := by
    dsimp [O,A,C]
    field_simp [denom]
    unfold delta
    ring
  have yeq : O*Yc o+A*Yc a+C*Yc c=Yc b := by
    dsimp [O,A,C]
    field_simp [denom]
    unfold delta
    ring
  let sites : Fin 3→Plane := ![o,a,c]
  let weights : Fin 3→ℝ := ![O,A,C]
  have inside (i : Fin 3) : sites i∈convexHull ℝ ({o,a,c}:Set Plane) := by
    apply subset_convexHull
    fin_cases i <;> simp [sites]
  have blend := (convex_convexHull ℝ ({o,a,c}:Set Plane)).sum_mem
    (t:=univ) (w:=weights) (z:=sites) (fun i _=>by fin_cases i <;> first | exact ho | exact ha | exact hc)
    (by simp [weights,Fin.sum_univ_three,O];ring) (fun i _=>inside i)
  have eq : ∑i : Fin 3,weights i • sites i=b := by
    rw [Fin.sum_univ_three]
    apply toComplex.injective
    simp only [map_add,map_smul,Complex.real_smul]
    apply Complex.ext
    · simp only [Complex.add_re,Complex.re_ofReal_mul]
      change O*Xc o+A*Xc a+C*Xc c=Xc b
      exact xeq
    · simp only [Complex.add_im,Complex.im_ofReal_mul]
      change O*Yc o+A*Yc a+C*Yc c=Yc b
      exact yeq
  rwa [eq] at blend

end ConvexFiveOrder
#print axioms ConvexFiveOrder.middle_mem
