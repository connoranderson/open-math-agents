import FourthShellCone

namespace AssocFourth

/-- Positive fourth-shell gap for at least sixteen old diagonals. The hypotheses
are the degree bounds and the local expansions, with the maximal path and fork
corrections already absorbed in the upper bound on shell five. -/
theorem strict_of_bounds (d b : ℕ) (W t z s₃ s₄ s₅ : ℚ)
    (hd : 16≤d) (hb : 2*b+1≤d)
    (hw : 0≤W) (maxW : W≤cap d b) (minT : W≤t) (maxT : t≤2*W)
    (minZ : 0≤z) (maxZ : z≤6*(b:ℚ)+10*W)
    (three : s₃=T d b+t)
    (four : s₄=L d b+((d:ℚ)-4)*t+W+z)
    (five : s₅≤U d b+K d b*t+((d:ℚ)+62)*W+((d:ℚ)-4)*z) :
    s₃*s₅<s₄^2 := by
  obtain ⟨posT,cz,quad,left,right⟩ := degree_certificate d b hd hb
  have hr : (16:ℚ)≤d := by exact_mod_cast hd
  have nt := hw.trans minT
  have tcap : t≤2*cap d b := by linarith
  have zcap : z≤6*(b:ℚ)+10*cap d b := by linarith
  have cw : coefW d b ≤ 0 := by unfold coefW;linarith
  have boundW := mul_le_mul_of_nonpos_left maxW cw
  have boundZ := mul_le_mul_of_nonpos_left zcap (by linarith : coefZ d b≤0)
  have edge : 0<low d b+coefT d b*t := by
    by_cases sign : 0≤coefT d b
    · linarith [mul_nonneg sign nt]
    · unfold high at right
      nlinarith only [right,mul_le_mul_of_nonpos_left tcap (le_of_not_ge sign)]
  unfold low at edge
  have affine : 0 < L d b^2-T d b*U d b+coefT d b*t+coefW d b*W+coefZ d b*z := by linarith
  have remainder : 0 ≤ (((d:ℚ)-4)^2-K d b)*t^2+((d:ℚ)-70)*t*W+
      ((d:ℚ)-4)*t*z+(W+z)^2 := by
    nlinarith only [mul_nonneg (le_of_lt quad) (sq_nonneg t),
      mul_nonneg nt (sub_nonneg.mpr minT),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) nt) hw,
      mul_nonneg (mul_nonneg (show (0:ℚ)≤d-4 by linarith) nt) minZ,sq_nonneg (W+z)]
  have prod := mul_le_mul_of_nonneg_left five (show (0:ℚ) ≤ s₃ by rw [three]; linarith)
  rw [three] at prod ⊢
  rw [four]
  unfold coefW coefZ coefT at affine
  nlinarith only [affine,remainder,prod]

end AssocFourth
#print axioms AssocFourth.strict_of_bounds
