import ClosestPaschRoots
import PaschLower

/-! Rational boxes certify all distances and circle exclusions for a
twelve-point example with a prescribed closest pair. -/
open Finset EuclideanGeometry Erdos827 RectangularCircumradii RectangularCircumradii.Pasch12
noncomputable section
namespace ClosestPasch

def lo : Fin 6 → ℚ := ![1,1/16,254,158,1/64,5/4231]
def hi : Fin 6 → ℚ := ![1,1/16,255,159,1/64,10/8461]
def slo : Fin 6 → ℚ := ![1,1/4,159/10,25/2,1/8,34/1000]
def shi : Fin 6 → ℚ := ![1,1/4,16,1262/100,1/8,35/1000]
def Box (x : Fin 6→ℝ) := ∀i,(lo i:ℝ)≤x i ∧ x i≤(hi i:ℝ)
private theorem poslo : ∀i,0<lo i := by decide +kernel
private theorem sidebox : ∀i,0<slo i ∧ (slo i)^2≤lo i ∧ hi i≤(shi i)^2 ∧ 0<shi i := by decide +kernel
private theorem apart : ∀i j,i≠j → hi i<lo j ∨ hi j<lo i := by decide +kernel
set_option maxRecDepth 10000 in
private theorem notunit : ∀a b c d : Fin 6,a≤b → b≤c → c≤d → a<c → b<d →
    hi a*hi b*hi c*hi d<1 ∨ 1<lo a*lo b*lo c*lo d := by decide +kernel

theorem of_box {x : Fin 6→ℝ} (hx : Box x) :
    (∀i,0<x i) ∧ Function.Injective x ∧ Products x := by
  have lb (i : Fin 6) : 0<(lo i:ℝ) := by exact_mod_cast poslo i
  have pos (i) := (lb i).trans_le (hx i).1
  have ub (i) := (pos i).trans_le (hx i).2
  refine ⟨pos,?_,?_⟩
  · intro i j ij
    by_contra ne
    rcases apart i j ne with h|h
    · have z : (hi i:ℝ)<lo j := by exact_mod_cast h
      linarith [(hx i).2,(hx j).1]
    · have z : (hi j:ℝ)<lo i := by exact_mod_cast h
      linarith [(hx j).2,(hx i).1]
  · intro a b c d ab bc cd ac bd
    have pa := pos a
    have pb := pos b
    have pc := pos c
    have pd := pos d
    have la := lb a
    have lb' := lb b
    have lc := lb c
    have ld := lb d
    have ua := ub a
    have ub' := ub b
    have uc := ub c
    have ud := ub d
    rcases notunit a b c d ab bc cd ac bd with h|h
    · apply ne_of_lt
      have z : (hi a:ℝ)*hi b*hi c*hi d<1 := by exact_mod_cast h
      apply lt_of_le_of_lt _ z
      gcongr <;> exact (hx _).2
    · apply ne_of_gt
      have z : 1<(lo a:ℝ)*lo b*lo c*lo d := by exact_mod_cast h
      apply lt_of_lt_of_le z
      gcongr <;> exact (hx _).1

theorem exists_box : ∃x : Fin 6→ℝ, Box x ∧
    F (x 0) (x 1) (x 4)=F (x 0) (x 2) (x 5) ∧
    F (x 0) (x 1) (x 4)=F (x 1) (x 3) (x 5) ∧
    F (x 0) (x 1) (x 4)=F (x 2) (x 3) (x 4) := by
  obtain ⟨u,v,w,lu,hu,lv,hv,lw,hw,p,q,r⟩:=parameters
  let x : Fin 6→ℝ := ![1,1/16,u,v,1/64,1/w]
  have hp : 0<w := lt_of_lt_of_le (by norm_num : 0<loW) lw
  have bx : Box x := by
    intro i
    fin_cases i <;> norm_num [lo,hi,x] <;> try constructor <;> try linarith
    · rw [←one_div w,le_div_iff₀ hp]
      norm_num [hiW] at hw
      linarith
    · rw [←one_div w,div_le_iff₀ hp]
      norm_num [loW] at lw
      linarith
  have base : F 1 (1/16) (1/64)=K := by norm_num [F,h,K]
  exact ⟨x,bx,base.trans p.symm,base.trans q.symm,base.trans r.symm⟩

theorem square_root_box {x : Fin 6→ℝ} (hx : Box x) (i : Fin 6) :
    (slo i:ℝ)≤Real.sqrt (x i) ∧ Real.sqrt (x i)≤(shi i:ℝ) := by
  obtain ⟨sl,loq,hiq,su⟩:=sidebox i
  have l : (slo i:ℝ)^2≤lo i := by exact_mod_cast loq
  have h : (hi i:ℝ)≤(shi i:ℝ)^2 := by exact_mod_cast hiq
  have su' : 0<(shi i:ℝ) := by exact_mod_cast su
  exact ⟨Real.le_sqrt_of_sq_le (l.trans (hx i).1),(Real.sqrt_le_iff.mpr ⟨su'.le,(hx i).2.trans h⟩)⟩

def lowPos (i : Fin 6) (c : Fin 2) : ℚ := if c=0 then slo i else (shi i)⁻¹
def highPos (i : Fin 6) (c : Fin 2) : ℚ := if c=0 then shi i else (slo i)⁻¹
def lower (i : Fin 12) (c : Fin 2) : ℚ :=
  if i.val%2=1 then lowPos (mag i) c else -highPos (mag i) c
def upper (i : Fin 12) (c : Fin 2) : ℚ :=
  if i.val%2=1 then highPos (mag i) c else -lowPos (mag i) c

theorem site_bounds {x : Fin 6→ℝ} (hx : Box x) (i : Fin 12) (k : Fin 2) :
    (lower i k:ℝ)≤point (parameter x i) k ∧ point (parameter x i) k≤(upper i k:ℝ) := by
  obtain ⟨lb,ub⟩:=square_root_box hx (mag i)
  have sl : 0<(slo (mag i):ℝ) := by exact_mod_cast (sidebox (mag i)).1
  have lp := inv_anti₀ (sl.trans_le lb) ub
  have up := inv_anti₀ sl lb
  by_cases eq : i.val%2=1 <;> fin_cases k <;>
    simp [lower,upper,lowPos,highPos,point,xy,parameter,eq] at * <;> exact ⟨by linarith,by linarith⟩

private theorem coordinate_gap : ∀i j : Fin 12,i≠j → (mag i≠0 ∨ mag j≠0) →
    ∃c : Fin 2,upper i c+3≤lower j c ∨ upper j c+3≤lower i c := by decide +kernel

theorem separated {x : Fin 6→ℝ} (hx : Box x) (i j : Fin 12)
    (ne : i≠j) (other : mag i≠0 ∨ mag j≠0) : 9≤dist (point (parameter x i)) (point (parameter x j))^2 := by
  obtain ⟨k,hgap⟩:=coordinate_gap i j ne other
  let a:=point (parameter x i)
  let b:=point (parameter x j)
  have gap : a k+3≤b k ∨ b k+3≤a k := by
    obtain ⟨il,ih⟩:=site_bounds hx i k
    obtain ⟨jl,jh⟩:=site_bounds hx j k
    rcases hgap with h|h
    · have z : (upper i k:ℝ)+3≤lower j k := by exact_mod_cast h
      exact Or.inl (by change point _ _+3≤point _ _; linarith)
    · have z : (upper j k:ℝ)+3≤lower i k := by exact_mod_cast h
      exact Or.inr (by change point _ _+3≤point _ _; linarith)
  have big : 9≤(a k-b k)^2 := by
    rcases gap with h|h
    · nlinarith [sq_nonneg (a k-b k+3)]
    · nlinarith [sq_nonneg (a k-b k-3)]
  change 9≤dist a b^2
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp only [Real.dist_eq,sq_abs]
  fin_cases k
  · change 9≤(a 0-b 0)^2 at big
    linarith [sq_nonneg (a 1-b 1)]
  · change 9≤(a 1-b 1)^2 at big
    linarith [sq_nonneg (a 0-b 0)]

end ClosestPasch
#print axioms ClosestPasch.exists_box
#print axioms ClosestPasch.separated
