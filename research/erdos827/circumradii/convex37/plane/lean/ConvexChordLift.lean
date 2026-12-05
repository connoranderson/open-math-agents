import ChordDirections
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Increasing real lifts of the unoriented chord directions of a strictly
counterclockwise labelled polygon. -/
open Complex
open scoped ComplexConjugate
noncomputable section
namespace ConvexChordLift

def det (u v : ℂ) : ℝ := u.re*v.im-u.im*v.re
def turn (p q r : ℂ) : ℝ := det (q-p) (r-p)
def ray (t : ℝ) := Complex.exp ((t:ℂ)*I)
def HasArg (z : ℂ) (t : ℝ) : Prop := ∃r : ℝ, 0<r ∧ z=(r:ℂ)*ray t

private theorem ray_add (s t : ℝ) : ray (s+t)=ray s*ray t := by
  simp [ray,add_mul,Complex.exp_add]

private theorem ray_neg (t : ℝ) : conj (ray t)=ray (-t) := by
  simp [ray,← Complex.exp_conj]

private theorem ray_re (t : ℝ) : (ray t).re=Real.cos t := by
  simp [ray,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]

private theorem ray_im (t : ℝ) : (ray t).im=Real.sin t := by
  simp [ray,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]

private theorem base_arg {z : ℂ} (hz : z≠0) : HasArg z z.arg :=
  ⟨‖z‖,norm_pos_iff.mpr hz,(Complex.norm_mul_exp_arg_mul_I z).symm⟩

private theorem lift_add {u v : ℂ} {s t : ℝ} (hu : HasArg u s) (hv : HasArg v t) :
    HasArg (u*v) (s+t) := by
  obtain ⟨a,ha,rfl⟩:=hu
  obtain ⟨b,hb,rfl⟩:=hv
  refine ⟨a*b,mul_pos ha hb,?_⟩
  rw [ray_add,Complex.ofReal_mul]
  ring

private theorem lift_step {u v : ℂ} {t : ℝ} (hu : HasArg u t) (nz : u≠0) (nv : v≠0) :
    HasArg v (t+(v/u).arg) := by
  have h:=lift_add hu (base_arg (div_ne_zero nv nz))
  rwa [show u*(v/u)=v by field_simp] at h

private theorem positive_step {u v : ℂ} (nz : u≠0) (pos : 0<det u v) :
    0<(v/u).arg ∧ (v/u).arg<Real.pi := by
  have h : 0<(v/u).im := by
    rw [Complex.div_im,←sub_div]
    apply div_pos _ (Complex.normSq_pos.mpr nz)
    unfold det at pos
    linarith only [pos]
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le) ?_,
    Complex.arg_lt_pi_iff.mpr (Or.inr h.ne')⟩
  intro e
  have bad:=Complex.norm_mul_sin_arg (v/u)
  rw [←e,Real.sin_zero,mul_zero] at bad
  linarith

private theorem sine {u v : ℂ} {s t : ℝ} (hu : HasArg u s) (hv : HasArg v t)
    (pos : 0<det u v) : 0<Real.sin (t-s) := by
  obtain ⟨a,ha,rfl⟩:=hu
  obtain ⟨b,hb,rfl⟩:=hv
  simp only [det,Complex.re_ofReal_mul,Complex.im_ofReal_mul,ray_re,ray_im] at pos
  have h : 0<a*b*Real.sin (t-s) := by
    rw [Real.sin_sub]
    linarith only [pos]
  exact (mul_pos_iff_of_pos_left (mul_pos ha hb)).mp h

private theorem positive_turn {s t : ℝ} (lo : -Real.pi≤t-s) (hi : t-s≤2*Real.pi)
    (hs : 0<Real.sin (t-s)) : 0<t-s ∧ t-s<Real.pi := by
  constructor
  · by_contra! h
    exact hs.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le h lo)
  · by_contra! h
    have h' : 0≤Real.sin ((t-s)-Real.pi) :=
      Real.sin_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩
    rw [Real.sin_sub,Real.cos_pi,Real.sin_pi] at h'
    linarith

private theorem phase_of_arg {a b : ℂ} {t : ℝ} (h : HasArg (b-a) t) :
    Complex.exp ((2*(t:ℂ))*I)=ChordDirections.edge a b := by
  obtain ⟨r,hr,h⟩:=h
  rw [ChordDirections.edge_comm]
  unfold ChordDirections.edge
  rw [h,map_mul,Complex.conj_ofReal,ray_neg]
  rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
  unfold ray
  rw [←Complex.exp_sub]
  congr 1
  push_cast
  ring

def CCW (p : Fin 5→ℂ) : Prop := ∀i j k, i<j → j<k → 0<turn (p i) (p j) (p k)

private def theta (p : Fin 5→ℂ) (j : Fin 5) :=
  (p 1-p 0).arg + ((p j-p 0)/(p 1-p 0)).arg

private def firstAng (p : Fin 5→ℂ) (i j : Fin 5) :=
  if i=0 then theta p j else theta p i + ((p j-p i)/(p i-p 0)).arg

private theorem theta_zero (p : Fin 5→ℂ) : theta p 0=(p 1-p 0).arg := by
  simp [theta]

private theorem theta_lift {p : Fin 5→ℂ} (inj : Function.Injective p) {i : Fin 5} (hi : 0 < i) :
    HasArg (p i-p 0) (theta p i) := by
  have n₁ : p 1-p 0≠0 := sub_ne_zero.mpr (inj.ne (by decide))
  exact lift_step (base_arg n₁) n₁ (sub_ne_zero.mpr (inj.ne hi.ne'))

private theorem theta_bounds {p : Fin 5→ℂ} (inj : Function.Injective p) (ccw : CCW p)
    (i : Fin 5) : theta p 0≤theta p i ∧ theta p i<theta p 0+Real.pi := by
  have n₁ : p 1-p 0≠0 := sub_ne_zero.mpr (inj.ne (by decide))
  rw [theta_zero]
  by_cases h : i=0
  · subst i
    rw [theta_zero]
    exact ⟨le_rfl,by linarith [Real.pi_pos]⟩
  by_cases h' : i=1
  · subst i
    simp [theta,Real.pi_pos]
  have h1 : (1:Fin 5) < i := by omega
  obtain ⟨lo,hi⟩:=positive_step n₁ (ccw 0 1 i (by decide) h1)
  unfold theta
  constructor <;> linarith

private theorem theta_order {p : Fin 5→ℂ} (inj : Function.Injective p) (ccw : CCW p)
    {i j : Fin 5} (hi : 0 < i) (ij : i<j) : theta p i<theta p j := by
  obtain ⟨li,ui⟩:=theta_bounds inj ccw i
  obtain ⟨lj,uj⟩:=theta_bounds inj ccw j
  have h:=sine (theta_lift inj hi) (theta_lift inj (hi.trans ij)) (ccw 0 i j hi ij)
  have ord:=positive_turn (by linarith : -Real.pi≤theta p j-theta p i) (by linarith) h
  linarith

private theorem parallel_turn (a b c : ℂ) :
    det (b-a) (c-b)=turn a b c ∧ det (c-a) (c-b)=turn a b c := by
  simp only [det,turn,Complex.sub_re,Complex.sub_im]
  constructor <;> ring

private theorem chord_lift {p : Fin 5→ℂ} (inj : Function.Injective p) {i j : Fin 5}
    (ij : i<j) : HasArg (p j-p i) (firstAng p i j) := by
  by_cases hi : i=0
  · subst i
    simpa [firstAng] using theta_lift inj ij
  · have ih : 0 < i := by omega
    simpa only [firstAng,if_neg hi] using lift_step (theta_lift inj ih)
      (sub_ne_zero.mpr (inj.ne hi)) (sub_ne_zero.mpr (inj.ne ij.ne'))

private theorem row_col_bounds {p : Fin 5→ℂ} (inj : Function.Injective p) (ccw : CCW p)
    {i j : Fin 5} (ij : i<j) :
    (theta p i≤firstAng p i j ∧ firstAng p i j<theta p i+Real.pi) ∧
    (theta p j≤firstAng p i j ∧ firstAng p i j<theta p j+Real.pi) := by
  by_cases hi : i=0
  · subst i
    simpa [firstAng,Real.pi_pos] using theta_bounds inj ccw j
  have ih : 0 < i := by omega
  have pos:=ccw 0 i j ih ij
  have p₁ : 0<det (p i-p 0) (p j-p i) := by rwa [(parallel_turn _ _ _).1]
  have p₂ : 0<det (p j-p 0) (p j-p i) := by rwa [(parallel_turn _ _ _).2]
  obtain ⟨lo,up⟩:=positive_step (sub_ne_zero.mpr (inj.ne hi)) p₁
  have row : theta p i<firstAng p i j ∧ firstAng p i j<theta p i+Real.pi := by
    simp only [firstAng,if_neg hi]
    constructor <;> linarith
  have s:=sine (theta_lift inj (ih.trans ij)) (chord_lift inj ij) p₂
  have ord:=theta_order inj ccw ih ij
  obtain ⟨il,iu⟩:=theta_bounds inj ccw i
  obtain ⟨jl,ju⟩:=theta_bounds inj ccw j
  obtain ⟨l,h⟩:=positive_turn (by linarith : -Real.pi≤firstAng p i j-theta p j) (by linarith) s
  exact ⟨⟨row.1.le,row.2⟩,⟨by linarith,by linarith⟩⟩

private theorem three {p : Fin 5→ℂ} (inj : Function.Injective p) (ccw : CCW p)
    {i j k : Fin 5} (ij : i<j) (jk : j<k) :
    firstAng p i j < firstAng p i k ∧ firstAng p i k < firstAng p j k ∧
    firstAng p j k < firstAng p i j + Real.pi := by
  obtain ⟨⟨a1,a2⟩,⟨a3,a4⟩⟩:=row_col_bounds inj ccw ij
  obtain ⟨⟨b1,b2⟩,⟨b3,b4⟩⟩:=row_col_bounds inj ccw (ij.trans jk)
  obtain ⟨⟨c1,c2⟩,⟨c3,c4⟩⟩:=row_col_bounds inj ccw jk
  have pos:=ccw i j k ij jk
  have s₁:=sine (chord_lift inj ij) (chord_lift inj (ij.trans jk)) pos
  have pos₂ : 0<det (p k-p i) (p k-p j) := by rwa [(parallel_turn _ _ _).2]
  have pos₃ : 0<det (p j-p i) (p k-p j) := by rwa [(parallel_turn _ _ _).1]
  have s₂:=sine (chord_lift inj (ij.trans jk)) (chord_lift inj jk) pos₂
  have s₃:=sine (chord_lift inj ij) (chord_lift inj jk) pos₃
  obtain ⟨l₁,_⟩:=positive_turn (by linarith : -Real.pi≤firstAng p i k-firstAng p i j) (by linarith) s₁
  obtain ⟨l₂,_⟩:=positive_turn (by linarith : -Real.pi≤firstAng p j k-firstAng p i k) (by linarith) s₂
  obtain ⟨_,h₃⟩:=positive_turn (by linarith : -Real.pi≤firstAng p j k-firstAng p i j) (by linarith) s₃
  exact ⟨by linarith,by linarith,by linarith⟩

def angle (p : Fin 5→ℂ) (i j : Fin 5) : ℝ :=
  if i<j then firstAng p i j else firstAng p j i

theorem symmetric (p : Fin 5→ℂ) (i j : Fin 5) (ne : i≠j) :
    angle p i j=angle p j i := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · simp [angle,lt,lt.asymm]
  · simp [angle,gt,gt.asymm]

theorem phase {p : Fin 5→ℂ} (inj : Function.Injective p) (i j : Fin 5) (ne : i≠j) :
    Complex.exp ((2*(angle p i j:ℂ))*I)=ChordDirections.edge (p i) (p j) := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · simpa [angle,lt] using phase_of_arg (chord_lift inj lt)
  · rw [ChordDirections.edge_comm]
    simpa [angle,gt.asymm] using phase_of_arg (chord_lift inj gt)

theorem ordered {p : Fin 5→ℂ} (inj : Function.Injective p) (ccw : CCW p)
    (a b x : Fin 5) (ab : a<b) (xa : x≠a) (xb : x≠b) :
    0<angle p b x-angle p a x ∧ angle p b x-angle p a x<Real.pi := by
  rcases lt_or_gt_of_ne xa with xa|ax
  · obtain ⟨h1,h2,h3⟩:=three inj ccw xa ab
    simp only [angle,if_neg xa.asymm,if_neg (xa.trans ab).asymm]
    constructor <;> linarith
  rcases lt_or_gt_of_ne xb with xb|bx
  · obtain ⟨h1,h2,h3⟩:=three inj ccw ax xb
    simp only [angle,if_pos ax,if_neg xb.asymm]
    constructor <;> linarith
  · obtain ⟨h1,h2,h3⟩:=three inj ccw ab bx
    simp only [angle,if_pos bx,if_pos (ab.trans bx)]
    constructor <;> linarith

end ConvexChordLift
#print axioms ConvexChordLift.phase
#print axioms ConvexChordLift.ordered
