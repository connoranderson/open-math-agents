import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Erdos101Quartic
open Finset

abbrev ResidueQuad (m : ℕ) := ZMod m × ZMod m × ZMod m × ZMod m

def residueGood {m : ℕ} (q : ResidueQuad m) : Prop :=
  q.1 + q.2.1 + q.2.2.1 + q.2.2.2 = 0 ∧
  q.1^2 + q.2.1^2 + q.2.2.1^2 + q.2.2.2^2 = -4

section
variable {F : Type*} [Field F]

private def splitParam [DecidableEq F] : F × Option F → F × F × F
  | (s,none) => (1,0,s)
  | (s,some v) => if v=0 then (-1,0,s) else (s,v,(1-s^2)/v)

private theorem splitParam_inj [DecidableEq F] (h₂ : (2:F)≠0) :
    Function.Injective (splitParam (F:=F)) := by
  have hsign : (1:F) ≠ -1 := by
    intro e
    apply h₂
    linear_combination e
  rintro ⟨s,o⟩ ⟨t,l⟩ he
  cases o with
  | none =>
    cases l with
    | none => simpa [splitParam] using he
    | some v =>
      by_cases hv : v=0
      · simp [splitParam,hv,hsign] at he
      · simp [splitParam,hv,Ne.symm hv] at he
  | some u =>
    cases l with
    | none =>
      by_cases hu : u=0
      · simp [splitParam,hu,Ne.symm hsign] at he
      · simp [splitParam,hu] at he
    | some v =>
      by_cases hu : u=0 <;> by_cases hv : v=0 <;>
        simp [splitParam,hu,hv] at he ⊢ <;> aesop

private theorem splitParam_eq [DecidableEq F] (s : F×Option F) :
    (splitParam s).1^2 + (splitParam s).2.1*(splitParam s).2.2 = 1 := by
  obtain ⟨s,_|v⟩ := s
  · simp [splitParam]
  · by_cases hv : v=0
    · simp [splitParam,hv]
    · simp only [splitParam,if_neg hv]
      field_simp
      ring

private def rotate (a b : F) (uvw : F×F×F) : F×F×F :=
  let u := uvw.1
  let x := (uvw.2.1-uvw.2.2)/2
  let t := (uvw.2.1+uvw.2.2)/2
  (x,-a*u-b*t,-b*u+a*t)

private theorem rotate_inj (a b : F) (hab : a^2+b^2 = -1) (h₂ : (2:F)≠0) :
    Function.Injective (rotate a b) := by
  let recover := fun (q : F×F×F) =>
    (a*q.2.1+b*q.2.2, b*q.2.1-a*q.2.2+q.1, b*q.2.1-a*q.2.2-q.1)
  apply Function.LeftInverse.injective (g:=recover)
  rintro ⟨u,v,w⟩
  simp only [recover,rotate,Prod.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · linear_combination -u*hab
  · field_simp
    linear_combination -(v+w)*hab
  · field_simp
    linear_combination -(v+w)*hab

private theorem rotate_eq (a b : F) (hab : a^2+b^2 = -1) (h₂ : (2:F)≠0) (uvw : F×F×F)
    (hs : uvw.1^2+uvw.2.1*uvw.2.2=1) :
    (rotate a b uvw).1^2+(rotate a b uvw).2.1^2+(rotate a b uvw).2.2^2 = -1 := by
  rcases uvw with ⟨u,v,w⟩
  change u^2+v*w=1 at hs
  let x := (v-w)/2
  let t := (v+w)/2
  change x^2+(-a*u-b*t)^2+(-b*u+a*t)^2= -1
  calc
    _ = x^2+(a^2+b^2)*(u^2+t^2) := by ring
    _ = -(u^2+v*w) := by rw [hab]; dsimp [x,t]; field_simp; ring
    _ = -1 := by rw [hs]

private def hadamard (q : F×F×F) : F×F×F×F :=
  let x := q.1
  let y := q.2.1
  let z := q.2.2
  (x+y+z,x-y-z,-x+y-z,-x-y+z)

private theorem hadamard_inj (h₂ : (2:F)≠0) : Function.Injective (hadamard (F:=F)) := by
  let recover := fun (h : F×F×F×F) => ((h.1+h.2.1)/2,(h.1+h.2.2.1)/2,(h.1+h.2.2.2)/2)
  apply Function.LeftInverse.injective (g:=recover)
  rintro ⟨x,y,z⟩
  simp only [recover,hadamard,Prod.mk.injEq]
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring

end

theorem residue_field (p : ℕ) (hp : p.Prime) (hodd : 2 < p) :
    ∃ S : Finset (ResidueQuad p), S.card = p*(p+1) ∧ ∀ q∈S, residueGood q := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have h₂ : (2:ZMod p)≠0 := by
    intro e
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e)
    exact (Nat.not_le_of_lt hodd) (Nat.le_of_dvd (by decide) this)
  obtain ⟨a,b,hab⟩ := ZMod.sq_add_sq p (-1)
  let enc := (hadamard (F:=ZMod p)) ∘ rotate a b ∘ splitParam
  have hinj : Function.Injective enc := (hadamard_inj h₂).comp ((rotate_inj a b hab h₂).comp (splitParam_inj h₂))
  refine ⟨univ.image enc,?_,?_⟩
  · rw [card_image_of_injective _ hinj]
    simp [ZMod.card]
  · intro q hq
    obtain ⟨s,_,rfl⟩ := mem_image.mp hq
    have h := rotate_eq a b hab h₂ (splitParam s) (splitParam_eq s)
    generalize hh : rotate a b (splitParam s)=r at h
    change residueGood (hadamard (rotate a b (splitParam s)))
    rw [hh]
    rcases r with ⟨x,y,z⟩
    change x^2+y^2+z^2 = -1 at h
    constructor
    · change x+y+z+(x-y-z)+(-x+y-z)+(-x-y+z)=0
      ring
    · change (x+y+z)^2+(x-y-z)^2+(-x+y-z)^2+(-x-y+z)^2= -4
      linear_combination 4*h

end Erdos101Quartic
#print axioms Erdos101Quartic.residue_field
