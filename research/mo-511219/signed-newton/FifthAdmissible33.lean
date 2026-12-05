import FifthBernstein33
import SignedNewton
open Classical Finset PowerSeries LinearShell PolygonPolymer OMA.S_mo_511219
namespace PolygonShell.FifthBernstein33
noncomputable section

private theorem scaled {B d l u:ℝ} {j:ℕ} (big:33≤d) (lo:l≤0) (hi:0≤u)
    (x:l*d≤B ∧ B≤u*d) : l≤33^j*(B/(d*d^j)) ∧ 33^j*(B/(d*d^j))≤u := by
  have dp:0<d:=by linarith
  have b : l≤B/d ∧ B/d≤u:=⟨(le_div_iff₀ dp).mpr x.1,(div_le_iff₀ dp).mpr x.2⟩
  have pos : 0≤(33/d)^j:=by positivity
  have cap : (33/d)^j≤1:=pow_le_one₀ (by positivity) ((div_le_one dp).mpr big)
  have identity : (33:ℝ)^j*(B/(d*d^j))=B/d*(33/d)^j :=by rw [div_pow];ring
  rw [identity]
  constructor
  · calc l=l*1:=by ring
         _ ≤ l*(33/d)^j:=mul_le_mul_of_nonpos_left cap lo
         _ ≤ _:=mul_le_mul_of_nonneg_right b.1 pos
  · calc _ ≤ u*(33/d)^j:=mul_le_mul_of_nonneg_right b.2 pos
         _ ≤ u*1:=mul_le_mul_of_nonneg_left cap hi
         _ = u:=by ring

theorem fifth_from_33_of_six {n} (hn:3≤n) (T:Tri n) (large:33≤T.val.card) (six: let p:=partitionUnit (by omega:2≤n) T T.val; -250295*(T.val.card:ℝ)≤coeff 6 (logDerivative p) ∧ coeff 6 (logDerivative p)≤13583*(T.val.card:ℝ)) : s n T 4*s n T 6<s n T 5^2 := by
  let p:=partitionUnit (by omega : 2≤n) T T.val
  let d:ℝ:=T.val.card
  have big : 33≤d:=by dsimp [d];exact_mod_cast large
  have dp : 0<d:=by linarith
  have zero : coeff 0 (p:Series)=1:=partition_zero_real (by omega) T T.val
  have one : coeff 1 (p:Series)=d:=partition_one_real hn T T.val Subset.rfl
  have n0 : normalA d p 0=1:=by simp [normalA,zero]
  have b0 : normalB d d p 0=1:=by simp [normalB,first_logDerivative p zero,one,dp.ne']
  obtain ⟨c2,c3,c4,c5⟩:=NewtonFootprints.signed hn T (by omega)
  have c6:=six
  have c6' : -250295*d≤coeff 6 (logDerivative p) ∧ coeff 6 (logDerivative p)≤13583*d:=c6
  have c2' : 0*d≤coeff 2 (logDerivative p) ∧ coeff 2 (logDerivative p)≤2*d:=by simpa only [zero_mul] using c2
  have step (k:ℕ) (_:k≤5) : ((k:ℝ)+1)*normalA d p (k+1)=convolution (normalB d d p) (normalA d p) 0 k:=by
    simpa only [div_self dp.ne',mul_one] using scaled_newton d d dp dp p k
  have r:=fifth_strict (normalA d p) (normalB d d p) n0 b0 (scaled big (by norm_num) (by norm_num) c2')
    (scaled big (by norm_num) (by norm_num) c3) (scaled big (by norm_num) (by norm_num) c4)
    (scaled big (by norm_num) (by norm_num) c5) (scaled big (by norm_num) (by norm_num) c6') step
  simp only [normalA] at r
  rw [div_mul_div_comm,div_pow,show d^4*d^6=(d^5)^2 by ring,div_lt_div_iff_of_pos_right (by positivity)] at r
  simp only [p,partitionUnit_val,coeff_partition_all_real] at r
  exact_mod_cast r

end
end PolygonShell.FifthBernstein33
#print axioms PolygonShell.FifthBernstein33.fifth_from_33_of_six
