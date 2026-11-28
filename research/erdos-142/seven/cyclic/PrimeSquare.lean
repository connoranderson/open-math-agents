import DigitDef
import Blocking

namespace Erdos142Cyclic
open Finset

section
variable (p : ℕ) [Fact p.Prime]

private def high (y : ZMod p) : ZMod (p*p) := ((p*y.val : ℕ):ZMod (p*p))
private def code (z : ZMod p × ZMod p) : ZMod (p*p) := (z.1.val : ZMod (p*p))+high p z.2
private def low : ZMod (p*p) →+* ZMod p := ZMod.castHom (dvd_mul_right p p) (ZMod p)

private lemma high_nat (n : ℕ) : high p (n : ZMod p) = (p : ZMod (p*p))*(n : ZMod (p*p)) := by
  simp only [high,ZMod.val_natCast]
  rw [← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq n p).mul_left' p)

private lemma high_line (u v : ZMod p) (i : ℕ) : high p (v+(i:ZMod p)*u) =
    high p v+(i:ZMod (p*p))*high p u := by
  calc
    _ = high p ((v.val+i*u.val : ℕ):ZMod p) := by simp
    _ = _ := by rw [high_nat]; simp only [Nat.cast_add,Nat.cast_mul,high]; ring

private lemma low_high (u : ZMod p) : low p (high p u)=0 := by
  simp [low,high]

private lemma low_code (z : ZMod p × ZMod p) : low p (code p z)=z.1 := by
  simp [code,low_high]

private lemma code_val (z : ZMod p × ZMod p) : (code p z).val=z.1.val+p*z.2.val := by
  have h₁ := ZMod.val_lt z.1
  have h₂ := ZMod.val_lt z.2
  have hb : z.1.val+p*z.2.val < p*p := by
    calc
      _ < p*(z.2.val+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left p h₂
  change ((z.1.val : ZMod (p*p)) + ((p*z.2.val : ℕ):ZMod (p*p))).val = _
  rw [← Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt hb]

private lemma code_inj : Function.Injective (code p) := by
  intro z w h
  have hu : z.1=w.1 := by simpa only [low_code] using congrArg (low p) h
  have hm := congrArg ZMod.val h
  simp only [code_val,hu] at hm
  apply Prod.ext hu
  apply ZMod.val_injective p
  exact Nat.eq_of_mul_eq_mul_left (Nat.Prime.pos (Fact.out : p.Prime)) (Nat.add_left_cancel hm)

private noncomputable def digitEquiv : (ZMod p × ZMod p) ≃ ZMod (p*p) :=
  Equiv.ofBijective (code p) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨code_inj p,by simp [ZMod.card]⟩)

private lemma vertical_step (x : ZMod p) (i : Fin p) :
    code p (x,(i.val:ZMod p)) = (x.val:ZMod (p*p))+(i.val:ZMod (p*p))*(p:ZMod (p*p)) := by
  simp only [code,high_nat,mul_comm]

private lemma sloping_step (u v : ZMod p) (i : Fin p) :
    code p ((i.val:ZMod p),v+(i.val:ZMod p)*u) =
      high p v+(i.val:ZMod (p*p))*(1+high p u) := by
  simp only [code,high_line, ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]
  ring

private lemma p_step : (p:ZMod (p*p))≠0 := by
  have hp := (Fact.out : p.Prime).one_lt
  have hb : p < p*p := by nlinarith
  exact fun hz => (Nat.not_le_of_gt hb)
    (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hz))

private lemma slope_nonzero (u : ZMod p) : 1+high p u≠0 := by
  intro h
  have hh := congrArg (low p) h
  simp [low_high] at hh

/-- The cyclic p-progression-free complement meets every affine line of
the digit plane, so the planar blocking bound applies. -/
theorem primeSquare_upper (S : Finset (ZMod (p*p))) (hf : safe p S) : S.card≤(p-1)^2 := by
  classical
  let e := digitEquiv p
  let H := (univ \ S).map e.symm.toEmbedding
  have mem (z : ZMod p × ZMod p) : z∈H ↔ code p z∉S := by simp [H,e,digitEquiv]
  have hit (a b t : ZMod p) (hn : a≠0 ∨ b≠0) :
      ∃ z∈H, a*z.1+b*z.2=t := by
    by_cases hb : b=0
    · subst b
      have ha := hn.resolve_right (by simp)
      let x := t/a
      obtain ⟨i,hi⟩ := not_forall.mp (hf (x.val:ZMod (p*p)) p (p_step p))
      refine ⟨(x,(i.val:ZMod p)),(mem _).mpr ?_,?_⟩
      · rwa [vertical_step]
      · dsimp [x]; field_simp; ring
    · let u := -a/b
      let v := t/b
      obtain ⟨i,hi⟩ := not_forall.mp (hf (high p v) (1+high p u) (slope_nonzero p u))
      refine ⟨((i.val:ZMod p),v+(i.val:ZMod p)*u),(mem _).mpr ?_,?_⟩
      · rwa [sloping_step]
      · dsimp [v,u]; field_simp; ring
  have h := affine_plane_blocking H hit
  have hc : H.card=p*p-S.card := by simp [H,ZMod.card,card_sdiff_of_subset]
  have hS := card_le_card (subset_univ S)
  simp only [card_univ,ZMod.card] at hS
  rw [hc,ZMod.card] at h
  have hp := (Fact.out : p.Prime).two_le
  have hid : (p-1)^2+2*(p-1)+1=p*p := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
    rw [hj]; simp; ring
  omega

/-- Both digits are nonzero. Its complement is the two coordinate axes
in the digit plane. -/
noncomputable def squareDigits : Finset (ZMod (p*p)) :=
  (((univ.erase 0 : Finset (ZMod p)) ×ˢ (univ.erase 0 : Finset (ZMod p))).map
    (digitEquiv p).toEmbedding)

private lemma square_mem (z : ZMod p × ZMod p) :
    code p z∈squareDigits p ↔ z.1≠0 ∧ z.2≠0 := by
  change digitEquiv p z∈_ ↔ _
  simp [squareDigits]

theorem primeSquare_lower : (squareDigits p).card=(p-1)^2 ∧ safe p (squareDigits p) := by
  classical
  refine ⟨by simp [squareDigits,card_erase_of_mem,pow_two,ZMod.card],?_⟩
  intro a d hd hall
  let e := digitEquiv p
  obtain ⟨⟨x,y⟩,ha⟩ := e.surjective a
  obtain ⟨⟨u,v⟩,he⟩ := e.surjective d
  change code p (x,y)=a at ha
  change code p (u,v)=d at he
  have enough (i : Fin p) (w : ZMod p × ZMod p) (hw : a+(i.val:ZMod (p*p))*d=code p w) :
      w.1≠0 ∧ w.2≠0 := (square_mem p _).mp (hw ▸ hall i)
  by_cases hu : u=0
  · subst u
    have hv : v≠0 := by
      rintro rfl
      apply hd
      rw [← he]
      simp [code,high]
    let z := -y/v
    let i : Fin p := ⟨z.val,ZMod.val_lt z⟩
    have hi : (i.val:ZMod p)=z := ZMod.natCast_zmod_val _
    have hy : y+(i.val:ZMod p)*v=0 := by rw [hi]; dsimp [z]; field_simp; ring
    have h := enough i (x,y+(i.val:ZMod p)*v) (by
      rw [← ha,← he]
      simp only [code,ZMod.val_zero,Nat.cast_zero,zero_add,high_line]
      ring)
    exact h.2 hy
  · let z := -x/u
    let i : Fin p := ⟨z.val,ZMod.val_lt z⟩
    have hi : (i.val:ZMod p)=z := ZMod.natCast_zmod_val _
    obtain ⟨w,hw⟩ := e.surjective (a+(i.val:ZMod (p*p))*d)
    change code p w=a+(i.val:ZMod (p*p))*d at hw
    have hh := congrArg (low p) hw
    rw [← ha,← he] at hh
    simp only [low_code,map_add,map_mul,map_natCast,hi] at hh
    have hz : w.1=0 := by rw [hh]; dsimp [z]; field_simp; ring
    exact (enough i w hw.symm).1 hz

theorem primeSquare_exact : (∀ S : Finset (ZMod (p*p)), safe p S → S.card≤(p-1)^2) ∧
    ∃ S : Finset (ZMod (p*p)), S.card=(p-1)^2 ∧ safe p S :=
  ⟨primeSquare_upper p, squareDigits p,primeSquare_lower p⟩


end
end Erdos142Cyclic

#print axioms Erdos142Cyclic.primeSquare_upper

#print axioms Erdos142Cyclic.primeSquare_exact
