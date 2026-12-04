import Mathlib

/-!
# The two three-variable Jacobi identities proposed in MathOverflow 365121

We compare coefficients of q^E t^k z^c. The sign change on the right selects
even or odd charge, and the common factor 2 cancels. An occupied single slot
contributes one power of t and charge ±1. A double slot contributes no t and
charge ±2. The second product factor starts at q^0.

The printed source uses addition between the two counts in the t-exponent.
The subsequent paper uses subtraction in Proposition 3.6. This statement keeps
the printed sign. Slots are indexed from zero, so slot j represents position j+1.

Source: https://mathoverflow.net/questions/365121
Related paper: https://doi.org/10.1007/s40687-022-00342-2
Credit: @connoranderson
-/

namespace OMA.S_mo_365121

def ground (oddPhase : Bool) (j : ℕ) : ℤ :=
  if j % 2 = (if oddPhase then 0 else 1) then 1 else 0

def entry (oddPhase : Bool) (d : ℕ →₀ ℤ) (j : ℕ) : ℤ :=
  ground oddPhase j + d j

def admissible (oddPhase : Bool) (d : ℕ →₀ ℤ) : Prop :=
  (∀ j, 0 ≤ entry oddPhase d j) ∧
    (∀ j, entry oddPhase d j ≠ 0 ∨ entry oddPhase d (j + 1) ≠ 0)

def energy (d : ℕ →₀ ℤ) : ℤ :=
  d.sum fun j v => (j + 1 : ℕ) * v

def marks (oddPhase : Bool) (d : ℕ →₀ ℤ) : ℕ :=
  2 * ∑ j ∈ d.support,
    if (ground oddPhase j = 0 ∧ 0 < entry oddPhase d j) ∨
      (ground oddPhase j = 1 ∧ entry oddPhase d j = 0) then 1 else 0

def seriesTerms (oddPhase : Bool) (m : ℤ) (E k : ℕ) :=
  {d : ℕ →₀ ℤ // admissible oddPhase d ∧
    energy d + (if oddPhase then (m + 1) ^ 2 else m * (m + 1)) = E ∧
    marks oddPhase d + (if oddPhase then 1 else 0) = k}

def productTerms (oddPhase : Bool) (m : ℤ) (E k : ℕ) :=
  {v : (Fin (E + 1) → Fin 3) × (Fin (E + 1) → Fin 3) //
    (∑ j, ((j.val + 1) * (v.1 j).val + j.val * (v.2 j).val)) = E ∧
    (∑ j, (((v.1 j).val : ℤ) - (v.2 j).val)) = 2 * m + (if oddPhase then 1 else 0) ∧
    (∑ j, ((if (v.1 j).val = 1 then 1 else 0) + (if (v.2 j).val = 1 then 1 else 0))) = k}

theorem main : ∀ (oddPhase : Bool) (m : ℤ) (E k : ℕ),
    Nonempty (seriesTerms oddPhase m E k ≃ productTerms oddPhase m E k) := by
  sorry

end OMA.S_mo_365121

