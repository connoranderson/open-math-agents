import LinearSeriesMass

/-! Weighted logarithmic derivatives add over products of series with unit constant term. -/
open Finset PowerSeries
namespace LinearShell
noncomputable section

def euler (p : Series) : Series := X*derivative ℝ p
def logDerivative (p : Seriesˣ) : Series := euler p* ↑(p⁻¹)

theorem coeff_euler (p : Series) (i : ℕ) : coeff i (euler p)=(i:ℝ)*coeff i p := by
  cases i with
  | zero => simp [euler]
  | succ i => rw [euler,coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

theorem euler_mul (p q : Series) : euler (p*q)=euler p*q+p*euler q := by
  simp only [euler,Derivation.leibniz,smul_eq_mul];ring

@[simp] theorem logDerivative_one : logDerivative 1=0 := by simp [logDerivative,euler]

theorem logDerivative_mul (p q : Seriesˣ) : logDerivative (p*q)=logDerivative p+logDerivative q := by
  simp only [logDerivative,Units.val_mul,euler_mul,mul_inv_rev]
  calc
    _ = euler (↑p)*((↑q:Series)*↑q⁻¹)*↑p⁻¹ +
        euler (↑q)*((↑p:Series)*↑p⁻¹)*↑q⁻¹ := by ring
    _ = _ := by simp

theorem mass_euler_bound {r : ℝ} (hr : 0≤r) (M : ℕ) (p : Series) :
    mass r M (euler p)≤(M:ℝ)*mass r M (p-1) := by
  simp only [mass,mul_sum]
  apply sum_le_sum
  intro i hi
  by_cases z : i=0
  · subst i
    simp only [term,coeff_euler,Nat.cast_zero,zero_mul,abs_zero,pow_zero,mul_one]
    positivity
  · have eq : coeff i (p-1)=coeff i p:=by simp [coeff_one,z]
    have le : (i:ℝ)≤M:=by exact_mod_cast (by have := mem_range.mp hi;omega : i≤M)
    unfold term
    rw [coeff_euler,eq,abs_mul,abs_of_nonneg (Nat.cast_nonneg i),mul_assoc]
    exact mul_le_mul_of_nonneg_right le (mul_nonneg (abs_nonneg _) (pow_nonneg hr _))

theorem logDerivative_bound {r δ : ℝ} (hr : 0≤r) (d0 : 0≤δ) (d1 : δ<1)
    (M : ℕ) (p : Seriesˣ) (small : mass r M ((p:Series)-1)≤δ) :
    mass r M (logDerivative p)≤(M:ℝ)*δ/(1-δ) := by
  have h := (mass_euler_bound hr M p).trans (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg M))
  have iv := mass_inverse_bound hr d1 M p small
  have prod := mul_le_mul h iv (mass_nonneg hr M _) (mul_nonneg (Nat.cast_nonneg M) d0)
  exact (mass_mul_le hr M _ _).trans (prod.trans_eq (by ring))

/-- Apply the deletion bound successively at one fixed truncation order. -/
theorem total_logDerivative_bound {α : Type*} [DecidableEq α] {r δ : ℝ}
    (hr : 0≤r) (d0 : 0≤δ) (d1 : δ<1) (P : Finset α→Seriesˣ) (empty : P ∅=1)
    (M : ℕ) (U : Finset α)
    (small : ∀A⊆U,∀x∈A,mass r M (↑(P A*(P (A.erase x))⁻¹)-1)≤δ) :
    mass r M (logDerivative (P U))≤(U.card:ℝ)*((M:ℝ)*δ/(1-δ)) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [empty]
  | @insert x S absent ih =>
    have sub : S⊆insert x S:=subset_insert .. 
    have prev:=ih (fun A h=>small A (h.trans sub))
    let Q:=P (insert x S)*(P S)⁻¹
    have h := small _ Subset.rfl x (mem_insert_self ..)
    rw [erase_insert absent] at h
    have one:=logDerivative_bound hr d0 d1 M Q h
    have e : P (insert x S)=Q*P S:=by dsimp [Q];group
    rw [e,logDerivative_mul,card_insert_of_notMem absent,Nat.cast_add,Nat.cast_one]
    exact (mass_add_le hr M _ _).trans (by linarith only [one,prev])

end
end LinearShell
#print axioms LinearShell.total_logDerivative_bound
