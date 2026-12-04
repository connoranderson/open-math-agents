import Mathlib

namespace Erdos101Quartic

def qnorm (a b : ℕ) := a^2+a*b+b^2

private theorem denominator_coprime {a b : ℕ} (cop : a.Coprime b) :
    b.Coprime (qnorm a b) := by
  by_contra bad
  obtain ⟨p,hp,pb,pc⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have ps : p ∣ b^2 := dvd_pow pb (by decide : 2≠0)
  have px : p ∣ a*b := dvd_mul_of_dvd_right pb _
  have pa : p ∣ a^2 := (Nat.dvd_add_iff_left px).mpr ((Nat.dvd_add_iff_left ps).mpr pc)
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hp.dvd_of_dvd_pow pa,pb⟩ cop

noncomputable def residue (m a b : ℕ) := ((a : ZMod m)*(b : ZMod m)⁻¹).val

private theorem cross_residue {m a b : ℕ} [NeZero m] (cop : b.Coprime m) :
    ((residue m a b : ℕ) : ZMod m)*(b : ZMod m) = a := by
  unfold residue
  rw [ZMod.natCast_zmod_val,mul_assoc,mul_comm ((b : ZMod m)⁻¹),ZMod.coe_mul_inv_eq_one _ cop,mul_one]

theorem residue_root {m a b : ℕ} [NeZero m] (cop : a.Coprime b) (normeq : qnorm a b=m) :
    m ∣ (residue m a b)^2+residue m a b+1 := by
  have cb : b.Coprime m := normeq ▸ denominator_coprime cop
  let r := residue m a b
  have he : (r : ZMod m)*b=a := cross_residue cb
  have zero : (a : ZMod m)^2+a*b+b^2=0 := by
    have h := (ZMod.natCast_eq_zero_iff (qnorm a b) m).mpr (normeq ▸ dvd_refl _)
    simpa [qnorm] using h
  have z : ((r : ZMod m)^2+r+1)*(b : ZMod m)^2=0 := by
    calc
      _ = ((r:ZMod m)*b)^2+((r:ZMod m)*b)*b+b^2 := by ring
      _ = 0 := by rw [he]; exact zero
  have unit : IsUnit (b : ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr cb
  have rr : (r : ZMod m)^2+r+1=0 := (unit.pow 2).mul_left_inj.mp (by simpa using z)
  exact (ZMod.natCast_eq_zero_iff _ m).mp (by push_cast; exact rr)

private theorem cross_lt {a b m : ℕ} (ha : a^2 < m) (hb : b^2 < m) : a*b < m := by
  zify at ha hb ⊢
  nlinarith [sq_nonneg ((a:ℤ)-b)]

theorem positive_pair_unique {m a b c d : ℕ} [NeZero m]
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a.Coprime b) (hcd : c.Coprime d)
    (h1 : qnorm a b=m) (h2 : qnorm c d=m) (same : residue m a b=residue m c d) :
    a=c ∧ b=d := by
  have cb : b.Coprime m := h1 ▸ denominator_coprime hab
  have dd : d.Coprime m := h2 ▸ denominator_coprime hcd
  have x1 := cross_residue (a:=a) cb
  have x2 := cross_residue (a:=c) dd
  rw [← same] at x2
  have cross : (a : ZMod m)*d=c*b := by rw [←x1,←x2]; ring
  have modeq : a*d ≡ c*b [MOD m] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact cross)
  unfold qnorm at h1 h2
  have eq := modeq.eq_of_lt_of_lt
    (cross_lt (by nlinarith : a^2 < m) (by nlinarith : d^2 < m))
    (cross_lt (by nlinarith : c^2 < m) (by nlinarith : b^2 < m))
  have bd : b ∣ d := hab.symm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left _ _)
  have db : d ∣ b := hcd.symm.dvd_of_dvd_mul_left (eq.symm ▸ dvd_mul_left _ _)
  have be : b=d := Nat.dvd_antisymm bd db
  subst d
  exact ⟨Nat.eq_of_mul_eq_mul_right hb eq,rfl⟩

end Erdos101Quartic

#print axioms Erdos101Quartic.residue_root
#print axioms Erdos101Quartic.positive_pair_unique
