import Mathlib

/-! # A strict divisor-pair bijection for two unit fractions -/

namespace EgyptianCount

abbrev Splits (d m : ℕ) := {s : ℕ × ℕ // 0 < s.1 ∧ s.1 < s.2 ∧ d*s.1*s.2 = m*(s.1+s.2)}
abbrev Factors (d m : ℕ) := {s : ℕ × ℕ // s.1 < s.2 ∧ s.1*s.2 = m^2 ∧ d ∣ m+s.1 ∧ d ∣ m+s.2}

theorem bounds {d m y z : ℕ} (hm : 0 < m) (hy : 0 < y) (hz : 0 < z)
    (h : d*y*z = m*(y+z)) : m < d*y ∧ m < d*z := by
  constructor
  · by_contra! hn
    have hle := Nat.mul_le_mul_right z hn
    nlinarith [Nat.mul_pos hm hy]
  · by_contra! hn
    have hle := Nat.mul_le_mul_right y hn
    nlinarith [Nat.mul_pos hm hz]

def toFactors {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (s : Splits d m) : Factors d m :=
  ⟨(d*s.val.1-m,d*s.val.2-m),by
    rcases s with ⟨⟨y,z⟩,hy,hyz,eqn⟩
    dsimp at hy hyz eqn ⊢
    obtain ⟨hl,hr⟩ := bounds hm hy (lt_trans hy hyz) eqn
    have hdyz := Nat.mul_lt_mul_of_pos_left hyz hd
    refine ⟨by omega,?_,⟨y,by omega⟩,⟨z,by omega⟩⟩
    zify [hl.le,hr.le] at eqn ⊢
    linear_combination (d:ℤ)*eqn⟩

def fromFactors {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (s : Factors d m) : Splits d m :=
  ⟨((m+s.val.1)/d,(m+s.val.2)/d),by
    rcases s with ⟨⟨u,v⟩,huv,hprod,hu,hv⟩
    dsimp at huv hprod hu hv ⊢
    let y := (m+u)/d
    let z := (m+v)/d
    have hy : d*y = m+u := Nat.mul_div_cancel' hu
    have hz : d*z = m+v := Nat.mul_div_cancel' hv
    have hypos : 0 < y := Nat.div_pos (Nat.le_of_dvd (by omega) hu) hd
    have hyz : y < z := by
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      omega
    change 0 < y ∧ y < z ∧ d*y*z = m*(y+z)
    refine ⟨hypos,hyz,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hd
    nlinarith only [congrArg₂ (·*·) hy hz, hprod, congrArg (m*·) hy, congrArg (m*·) hz]⟩

def splitEquiv (d m : ℕ) (hd : 0 < d) (hm : 0 < m) : Splits d m ≃ Factors d m where
  toFun := toFactors hd hm
  invFun := fromFactors hd hm
  left_inv := by
    rintro ⟨⟨y,z⟩,hy,hyz,eqn⟩
    dsimp at hy hyz eqn
    obtain ⟨hl,hr⟩ := bounds hm hy (lt_trans hy hyz) eqn
    apply Subtype.ext
    apply Prod.ext
    · change (m+(d*y-m))/d=y
      rw [Nat.add_sub_of_le hl.le, Nat.mul_div_cancel_left _ hd]
    · change (m+(d*z-m))/d=z
      rw [Nat.add_sub_of_le hr.le, Nat.mul_div_cancel_left _ hd]
  right_inv := by
    rintro ⟨⟨u,v⟩,_,_,hu,hv⟩
    apply Subtype.ext
    apply Prod.ext
    · change d*((m+u)/d)-m=u
      rw [Nat.mul_div_cancel' hu]; omega
    · change d*((m+v)/d)-m=v
      rw [Nat.mul_div_cancel' hv]; omega

theorem card_splits (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    Nat.card (Splits d m) = Nat.card (Factors d m) := Nat.card_congr (splitEquiv d m hd hm)

end EgyptianCount

#print axioms EgyptianCount.splitEquiv
#print axioms EgyptianCount.card_splits
