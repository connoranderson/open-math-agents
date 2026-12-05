import Mathlib

open scoped InnerProductSpace
namespace CycleStrips

/-- The center of the parallelogram of sites in a four-cycle of equal-radius
circumtriangles. Opposite pairs of circle centers have midpoints p and q. -/
theorem equal_strips {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q u v : E) (s t : ℝ) (pu : ⟪p,u⟫_ℝ=0) (qv : ⟪q,v⟫_ℝ=0)
    (decomp : p+q=s • u+t • v)
    (radius : ‖p‖^2+‖u‖^2=‖q‖^2+‖v‖^2) :
    (s^2-1)*‖u‖^2=(t^2-1)*‖v‖^2 := by
  have hu := congrArg (fun z : E => ⟪z,u⟫_ℝ) decomp
  have hv := congrArg (fun z : E => ⟪z,v⟫_ℝ) decomp
  have hpq := congrArg (fun z : E => ⟪p-q,z⟫_ℝ) decomp
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,pu,zero_add] at hu
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,qv,add_zero] at hv
  simp only [inner_add_right,inner_sub_left,real_inner_smul_right,real_inner_self_eq_norm_sq,pu,qv] at hpq
  rw [real_inner_comm q p] at hpq
  rw [real_inner_comm u v] at hu
  linear_combination hpq - s*hu + t*hv - radius

theorem strip_status {s t U V : ℝ} (hU : 0<U) (hV : 0<V)
    (same : (s^2-1)*U=(t^2-1)*V) : 1 < s^2 ↔ 1 < t^2 := by
  constructor
  · intro h
    have pos := mul_pos (sub_pos.mpr h) hU
    rw [same] at pos
    exact sub_pos.mp ((mul_pos_iff_of_pos_right hV).mp pos)
  · intro h
    have pos := mul_pos (sub_pos.mpr h) hV
    rw [←same] at pos
    exact sub_pos.mp ((mul_pos_iff_of_pos_right hU).mp pos)

end CycleStrips
#print axioms CycleStrips.equal_strips
#print axioms CycleStrips.strip_status
