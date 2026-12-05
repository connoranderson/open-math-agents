import SignedHomogeneous
import PaschPosition

/-! The symmetric twelve-point configuration associated to six squared magnitudes. -/
open Finset EuclideanGeometry
namespace RectangularCircumradii.Pasch12

def mag (i : Fin 12) : Fin 6 := ⟨i.val/2,by omega⟩

noncomputable def parameter (x : Fin 6 → ℝ) (i : Fin 12) : ℝ :=
  if i.val%2=1 then Real.sqrt (x (mag i)) else -Real.sqrt (x (mag i))

theorem parameter_sq (x : Fin 6 → ℝ) (pos : ∀ i,0<x i) (i : Fin 12) :
    parameter x i^2=x (mag i) := by
  unfold parameter
  split <;> simp [Real.sq_sqrt (pos _).le]

theorem parameter_ne (x : Fin 6 → ℝ) (pos : ∀ i,0<x i) (i : Fin 12) :
    parameter x i≠0 := by
  have h := pos (mag i)
  rw [← parameter_sq x pos i] at h
  exact fun e => by simp [e] at h

theorem parameter_injective (x : Fin 6 → ℝ) (pos : ∀ i,0<x i) (inj : Function.Injective x) :
    Function.Injective (parameter x) := by
  intro i j he
  have eq := congrArg (·^2) he
  rw [parameter_sq x pos,parameter_sq x pos] at eq
  have m := inj eq
  have ij : i.val/2=j.val/2 := congrArg Fin.val m
  have pp := Real.sqrt_pos.mpr (pos (mag j))
  unfold parameter at he
  rw [m] at he
  apply Fin.ext
  split at he <;> split at he <;> first | omega | linarith

noncomputable def points (x : Fin 6 → ℝ) : Finset Plane := univ.image (point ∘ parameter x)

theorem cardinal (x : Fin 6 → ℝ) (pos : ∀ i,0<x i) (inj : Function.Injective x) :
    (points x).card=12 := by
  rw [points,card_image_of_injective _ (point_injective.comp (parameter_injective x pos inj))]
  simp

def Products (x : Fin 6 → ℝ) : Prop :=
  ∀ a b c d : Fin 6, a≤b → b≤c → c≤d → a<c → b<d → x a*x b*x c*x d≠1

theorem general (x : Fin 6 → ℝ) (pos : ∀ i,0<x i) (no : Products x) :
    InGeneralPosition (points x : Set Plane) := by
  classical
  have gap {i j k : Fin 12} (h : i<j) (h' : j<k) : mag i < mag k := by
    change i.val/2 < k.val/2
    omega
  have mono {i j : Fin 12} (h : i<j) : mag i ≤ mag j := by
    change i.val/2 ≤ j.val/2
    omega
  have no12 : Signed.Nonunit (x ∘ mag) := by
    apply Signed.nonunit_of_sorted
    intro a b c d ab bc cd
    exact no _ _ _ _ (mono ab) (mono bc) (mono cd) (gap ab bc) (gap bc cd)
  have gp := hyperbola_general (S:=Set.range (parameter x)) (by
    rintro _ ⟨i,rfl⟩
    exact parameter_ne x pos i) (by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ _ ⟨d,rfl⟩ ab ac ad bc bd cd eq
    apply no12 a b c d (fun e => ab (congrArg _ e)) (fun e => ac (congrArg _ e))
      (fun e => ad (congrArg _ e)) (fun e => bc (congrArg _ e))
      (fun e => bd (congrArg _ e)) (fun e => cd (congrArg _ e))
    have e : (parameter x a*parameter x b*parameter x c*parameter x d)^2=(1:ℝ)^2 := congrArg (fun t : ℝ => t^2) eq
    simpa only [Function.comp_apply,mul_pow,parameter_sq x pos,one_pow] using e)
  have sub : (points x : Set Plane) ⊆ point '' Set.range (parameter x) := by
    intro q hq
    obtain ⟨i,_,rfl⟩:=mem_image.mp hq
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  exact ⟨gp.1.mono sub,fun S hs => gp.2 S (hs.trans sub)⟩

end RectangularCircumradii.Pasch12
