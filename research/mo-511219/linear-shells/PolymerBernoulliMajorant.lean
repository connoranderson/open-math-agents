import PolymerBernoulliWeights
import PolymerSharpActivity

open Classical Finset OMA.S_mo_511219 AssocFar AssocCuts LinearShell
noncomputable section
namespace PolygonPolymer.Bernoulli

theorem weight_le {h e : ℕ} (pos : 1≤h) (ext : e≤2*h+2) :
    (4:ℝ)^(h-1)*sharpRadius^h*factor^(3*h+1) ≤ delta*p^(h-1)*q^e := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel] at *
  have ecap : e≤2*k+4 := by omega
  have epow:=pow_le_pow_of_le_one (by norm_num : 0≤q) (by norm_num : q≤1) ecap
  have growth := pow_le_pow_left₀ (by norm_num : 0≤4*sharpRadius*factor^3)
    (by norm_num : 4*sharpRadius*factor^3≤p*q^2) k
  have seed : sharpRadius*factor^4≤delta*q^4 := by norm_num
  calc
    _ = (sharpRadius*factor^4)*(4*sharpRadius*factor^3)^k := by
      rw [show 3*(k+1)+1=3*k+4 by omega,pow_add factor (3*k) 4,pow_mul factor 3 k,pow_succ sharpRadius k]
      simp only [mul_pow];ring
    _ ≤ (delta*q^4)*(p*q^2)^k := mul_le_mul seed growth (by positivity) (by positivity)
    _ = delta*p^k*q^(2*k+4) := by rw [pow_add,pow_mul,mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left epow (by positivity)

theorem majorant {n} (T : Tri n) (U : Finset (Diag n)) (sub : U⊆T.val) (x : Diag n) (xu : x∈U)
    (cost : Finset (Diag n)→ℝ)
    (bound : ∀C∈anchored T U x,cost C≤4^(C.card-1)*sharpRadius^C.card*factor^(3*C.card+1)) :
    ∑C∈anchored T U x,cost C≤delta := by
  classical
  calc
    _ ≤ ∑C∈anchored T U x,delta*probability T U C := by
      apply sum_le_sum
      intro C hc
      obtain ⟨cu,xc,con⟩:=mem_filter.mp hc
      have w:=weight_le (card_pos.mpr con.1) (exterior_le T U C ((mem_powerset.mp cu).trans sub) xc xu con)
      exact (bound C hc).trans (w.trans_eq (by rw [probability,mul_assoc]))
    _ = _ := by rw [←mul_sum,total T U sub x xu,mul_one]

theorem mass_sum {ι : Type*} (s : Finset ι) (f : ι→Series) (M : ℕ) :
    mass sharpRadius M (∑i∈s,f i)≤∑i∈s,mass sharpRadius M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s fresh ih =>
    rw [sum_insert fresh,sum_insert fresh]
    exact (mass_add_le (by norm_num) M _ _).trans (add_le_add le_rfl ih)

end PolygonPolymer.Bernoulli
#print axioms PolygonPolymer.Bernoulli.majorant
