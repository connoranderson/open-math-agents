import OMAStatements.S_mo_442224

/-!
Differentiating the area of the cone with endpoint (x,y) bounds the infinitesimal area swept out by the profile. Squaring the two nonnegative sides factors their difference by x y′−y x′. For a graph, convexity implies that f′(t)t−f(t) is nondecreasing.
-/


namespace OMA.S_mo_442224

lemma cone_slope (x y v w : ℝ) (hx : 0<x) (hy : 0≤y) (hv : 0≤v)
    (hangle : y*v ≤ x*w) :
    2*y*Real.sqrt (v^2+w^2) ≤ w*Real.sqrt (x^2+y^2) +
      y*(x*v+y*w)/Real.sqrt (x^2+y^2) := by
  have hw : 0≤w := nonneg_of_mul_nonneg_right ((mul_nonneg hy hv).trans hangle) hx
  have hr : 0 < Real.sqrt (x^2+y^2) := Real.sqrt_pos.2 (by positivity)
  have hd : 2*y*Real.sqrt (v^2+w^2)*Real.sqrt (x^2+y^2) ≤
      (x^2+2*y^2)*w + x*y*v := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc (2*y*Real.sqrt (v^2+w^2)*Real.sqrt (x^2+y^2))^2 =
        4*y^2*(v^2+w^2)*(x^2+y^2) := by
          simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ v^2+w^2),
            Real.sq_sqrt (by positivity : 0 ≤ x^2+y^2)]
          ring
      _ ≤ ((x^2+2*y^2)*w + x*y*v)^2 := by
          have hprod := mul_nonneg (sub_nonneg.mpr hangle)
            (show 0≤x^3*w+(3*x^2*y+4*y^3)*v by positivity)
          nlinarith only [hprod]
  apply (mul_le_mul_iff_left₀ hr).mp
  have hrr := Real.sq_sqrt (by positivity : 0 ≤ x^2+y^2)
  field_simp
  nlinarith [hd, congrArg (fun z : ℝ => w*z) hrr]

end OMA.S_mo_442224
namespace OMA.S_mo_442224
open Set MeasureTheory

lemma cone_area (a : ℝ) (x y v w : ℝ → ℝ) (ha : 0<a) (hx0 : x 0=0) (hy0 : y 0=0)
    (hx : regular a x v) (hy : regular a y w)
    (hs : ∀ t ∈ Ioo 0 a, 0<x t ∧ 0≤y t ∧ 0≤v t ∧ y t*v t ≤ x t*w t) :
    2*(∫ t in (0:ℝ)..a, y t * Real.sqrt ((v t)^2+(w t)^2)) ≤
        y a * Real.sqrt ((x a)^2+(y a)^2) := by
  let G := fun t => y t * Real.sqrt ((x t)^2+(y t)^2)
  let D := fun t => w t * Real.sqrt ((x t)^2+(y t)^2) +
      y t * (x t*v t+y t*w t) / Real.sqrt ((x t)^2+(y t)^2)
  let A := fun t => 2 * (y t * Real.sqrt ((v t)^2+(w t)^2))
  have hc : ContinuousOn G (Icc 0 a) := hy.1.mul
    (Real.continuous_sqrt.comp_continuousOn ((hx.1.pow 2).add (hy.1.pow 2)))
  have hcA : ContinuousOn A (Icc 0 a) := continuousOn_const.mul (hy.1.mul
    (Real.continuous_sqrt.comp_continuousOn ((hx.2.1.pow 2).add (hy.2.1.pow 2))))
  have hD (t : ℝ) (ht : t ∈ Ioo 0 a) : HasDerivAt G (D t) t := by
    have hx' := hx.2.2 t ht
    have hy' := hy.2.2 t ht
    have hpos := (hs t ht).1
    have hz : (x t)^2+(y t)^2 ≠ 0 := ne_of_gt (by positivity)
    have hd := hy'.mul (((hx'.pow 2).add (hy'.pow 2)).sqrt hz)
    convert hd using 1 <;> first | rfl | (simp [D]; ring)
  have hbound := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le ha.le hc
    (fun t ht => (hD t ht).hasDerivWithinAt) hcA.integrableOn_Icc
    (fun t ht => by
      obtain ⟨h1,h2,h3,h4⟩ := hs t ht
      simpa [A,D,mul_assoc] using cone_slope (x t) (y t) (v t) (w t) h1 h2 h3 h4)
  simpa [A,G,hx0,hy0,intervalIntegral.integral_const_mul] using hbound

lemma graph_cone (a b : ℝ) (f p q : ℝ → ℝ) (ha : 0<a) (_hb : 0<b)
    (h0 : f 0=0) (hb : f a=b) (hf : regular a f p)
    (hnn : ∀ t ∈ Icc 0 a, 0≤f t)
    (hq : ∀ t ∈ Ioo 0 a, HasDerivAt p (q t) t ∧ 0≤q t) :
    2*(∫ t in (0:ℝ)..a, f t * Real.sqrt (1+(p t)^2)) ≤ b * Real.sqrt (a^2+b^2) := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 a) : HasDerivAt (fun u => u*p u - f u) (t*q t) t := by
    convert (((hasDerivAt_id t).mul (hq t ht).1).sub (hf.2.2 t ht)) using 1 <;> first | rfl | simp
  have mono : MonotoneOn (fun t => t*p t - f t) (Icc 0 a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((continuousOn_id.mul hf.2.1).sub hf.1)
    · rw [interior_Icc]
      intro t ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      change 0 ≤ deriv (fun u => u*p u - f u) t
      rw [(hd t ht).deriv]
      exact mul_nonneg ht.1.le (hq t ht).2
  have hx : regular a id (fun _ => 1) := ⟨continuousOn_id, continuousOn_const, fun t _ => hasDerivAt_id t⟩
  have h := cone_area a id f (fun _ => 1) p ha rfl h0 hx hf (fun t ht => by
    have hineq := mono (left_mem_Icc.mpr ha.le) ⟨ht.1.le,ht.2.le⟩ ht.1.le
    refine ⟨ht.1, hnn t ⟨ht.1.le,ht.2.le⟩, by norm_num, ?_⟩
    simpa [h0] using hineq)
  simpa [hb] using h

end OMA.S_mo_442224

open OMA.S_mo_442224 in
theorem OMA.solution : type_of% @OMA.S_mo_442224.main := ⟨graph_cone, cone_area⟩
