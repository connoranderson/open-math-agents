import Mathlib

namespace Erdos101Quartic

def cyclo (r : ℕ) := r^2+r+1

private theorem no_nine (r : ℕ) : ¬ 9 ∣ cyclo r := by
  intro bad
  have e := (ZMod.natCast_eq_natCast_iff (cyclo r) 0 9).mpr (Nat.modEq_zero_iff_dvd.mpr bad)
  have check : ∀ t : ZMod 9, t^2+t+1≠0 := by decide
  exact check r (by simpa [cyclo] using e)

def rootLabel (R m r : ℕ) := (R-r).gcd m

/-- The factor of the modulus dividing the difference is a unitary divisor.
Its complement divides the other linear factor of the difference of cubics. -/
theorem rootLabel_spec {R m r : ℕ} (hm : 0 < m) (hr : r ≤ R)
    (hR : m ∣ cyclo R) (hx : m ∣ cyclo r) :
    let g := rootLabel R m r
    g*(m/g)=m ∧ g.Coprime (m/g) ∧ g ∣ R-r ∧ m/g ∣ R+r+1 := by
  let Δ := R-r
  let g := Δ.gcd m
  let h := m/g
  change g*h=m ∧ g.Coprime h ∧ g ∣ Δ ∧ h ∣ R+r+1
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ hm
  have gd : g∣Δ := Nat.gcd_dvd_left _ _
  have gm : g∣m := Nat.gcd_dvd_right _ _
  have eqm : g*h=m := Nat.mul_div_cancel' gm
  have eqd : g*(Δ/g)=Δ := Nat.mul_div_cancel' gd
  have dr : Δ+r=R := Nat.sub_add_cancel hr
  have ident : cyclo R = cyclo r + Δ*(R+r+1) := by
    rw [← dr]; unfold cyclo; ring
  have dm : m∣Δ*(R+r+1) := (Nat.dvd_add_iff_right hx).mpr (ident ▸ hR)
  have dd : h∣(Δ/g)*(R+r+1) := by
    apply Nat.dvd_of_mul_dvd_mul_left gp
    rw [← Nat.mul_assoc,eqm,eqd]
    exact dm
  have cop : (Δ/g).Coprime h := Nat.coprime_div_gcd_div_gcd gp
  have hs : h∣R+r+1 := cop.symm.dvd_of_dvd_mul_left dd
  refine ⟨eqm,?_,gd,hs⟩
  by_contra hbad
  obtain ⟨p,hp,pg,ph⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have pΔ := pg.trans gd
  have ps := ph.trans hs
  have pR : p ∣ 2*R+1 := by
    convert Nat.dvd_add pΔ ps using 1; omega
  have pc : p∣cyclo R := pg.trans (gm.trans hR)
  have pfour : p∣4*cyclo R := dvd_mul_of_dvd_right pc _
  have pid : 4*cyclo R = (2*R+1)^2+3 := by unfold cyclo; ring
  rw [pid] at pfour
  have p3 : p∣3 := (Nat.dvd_add_iff_right (dvd_pow pR (by decide : 2≠0))).mpr pfour
  have eq : p=3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp p3 |>.resolve_left hp.ne_one
  subst p
  have d9 : 9∣m := by rw [← eqm]; exact Nat.mul_dvd_mul pg ph
  exact no_nine R (d9.trans hR)

/-- In the least residue system distinct roots get distinct unitary divisors. -/
theorem rootLabel_injective {R m r s : ℕ} (hm : 0 < m) (base : m ≤ R)
    (hr : r < m) (hs : s < m) (hR : m∣cyclo R) (hx : m∣cyclo r) (hy : m∣cyclo s)
    (same : rootLabel R m r=rootLabel R m s) : r=s := by
  let g := rootLabel R m r
  have first := rootLabel_spec hm (hr.le.trans base) hR hx
  have second := rootLabel_spec hm (hs.le.trans base) hR hy
  dsimp only at first second
  rw [← same] at second
  obtain ⟨comp,cop,diff,sum⟩ := first
  obtain ⟨_,_,diff',sum'⟩ := second
  have gr : r ≡ R [MOD g] := (Nat.modEq_iff_dvd' (hr.le.trans base)).mpr diff
  have gs : s ≡ R [MOD g] := (Nat.modEq_iff_dvd' (hs.le.trans base)).mpr diff'
  have other : R+r+1 ≡ R+s+1 [MOD m/g] :=
    (Nat.modEq_zero_iff_dvd.mpr sum).trans (Nat.modEq_zero_iff_dvd.mpr sum').symm
  have together := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    ⟨gr.trans gs.symm,Nat.ModEq.add_left_cancel Nat.ModEq.rfl (Nat.ModEq.add_right_cancel Nat.ModEq.rfl other)⟩
  rw [comp] at together
  exact together.eq_of_lt_of_lt hr hs

end Erdos101Quartic

#print axioms Erdos101Quartic.rootLabel_injective
