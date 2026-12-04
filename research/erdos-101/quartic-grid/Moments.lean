import Mathlib

namespace Erdos101Quartic

def polynomial4 (A B C D x : ℝ) : ℝ := x^4+A*x^3+B*x^2+C*x+D

/-- Four distinct points on a line on a monic quartic have line-independent
first and second elementary symmetric sums. -/
theorem quartic_moments (A B C D slope intercept a b c d : ℝ)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (onLine : ∀ x∈({a,b,c,d} : Finset ℝ), polynomial4 A B C D x=slope*x+intercept) :
    a+b+c+d= -A ∧ a*b+a*c+a*d+b*c+b*d+c*d=B := by
  let F (x : ℝ) := polynomial4 A B C D x-(slope*x+intercept)
  let G (x : ℝ) := x^3+(A+a)*x^2+(B+a*(A+a))*x+(C-slope+a*(B+a*(A+a)))
  let H (x : ℝ) := x^2+(A+a+b)*x+(B+a*(A+a)+b*(A+a+b))
  have zero (x : ℝ) (h : x∈({a,b,c,d} : Finset ℝ)) : F x=0 := sub_eq_zero.mpr (onLine x h)
  have g (x : ℝ) (hx : x≠a) (h : x∈({a,b,c,d} : Finset ℝ)) : G x=0 := by
    have id : (x-a)*G x=F x-F a := by dsimp [F,G,polynomial4]; ring
    rw [zero x h,zero a (by simp),sub_self] at id
    exact (mul_eq_zero.mp id).resolve_left (sub_ne_zero.mpr hx)
  have h (x : ℝ) (hx : x≠b) (gx : G x=0) : H x=0 := by
    have id : (x-b)*H x=G x-G b := by dsimp [G,H]; ring
    rw [gx,g b hab.ne' (by simp),sub_self] at id
    exact (mul_eq_zero.mp id).resolve_left (sub_ne_zero.mpr hx)
  have hc := h c hbc.ne' (g c (hab.trans hbc).ne' (by simp))
  have hd := h d (hbc.trans hcd).ne' (g d ((hab.trans hbc).trans hcd).ne' (by simp))
  have id : (d-c)*(A+a+b+c+d)=H d-H c := by dsimp [H]; ring
  rw [hc,hd,sub_self] at id
  have s := (mul_eq_zero.mp id).resolve_left (sub_ne_zero.mpr hcd.ne')
  refine ⟨by linarith,?_⟩
  dsimp [H] at hc
  linear_combination (a+b+c)*s-hc

/-- For a fixed pinned coordinate the two common moments fix the Eisenstein
norm of the two gaps in the remaining ordered triple. -/
theorem pinned_identity (p x y z : ℤ) :
    6*(p^2+x^2+y^2+z^2-p^2)-2*(p+x+y+z-p)^2 =
      4*((y-x)^2+(y-x)*(z-y)+(z-y)^2) := by ring

theorem equal_pinned_norm {p x y z a b c : ℤ}
    (h1 : p+x+y+z = p+a+b+c)
    (h2 : p^2+x^2+y^2+z^2 = p^2+a^2+b^2+c^2) :
    (y-x)^2+(y-x)*(z-y)+(z-y)^2 = (b-a)^2+(b-a)*(c-b)+(c-b)^2 := by
  have id := pinned_identity p x y z
  rw [h1,h2] at id
  linarith only [id,pinned_identity p a b c]

theorem triple_from_gaps {x y z a b c : ℤ} (hs : x+y+z=a+b+c)
    (h1 : y-x=b-a) (h2 : z-y=c-b) : x=a ∧ y=b ∧ z=c := by omega

end Erdos101Quartic

#print axioms Erdos101Quartic.quartic_moments
#print axioms Erdos101Quartic.equal_pinned_norm
