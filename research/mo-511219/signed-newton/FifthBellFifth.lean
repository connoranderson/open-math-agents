import FifthBellRankFive
import FifthBellLocal
open Classical Finset PowerSeries LinearShell PolygonPolymer OMA.S_mo_511219 AssocFar
namespace PolygonShell.FifthBell
noncomputable section
open PolygonShell.Fifth

theorem choose5 (d : ℕ) (hd : 5≤d) :
    (d.choose 5:ℝ)=(d:ℝ)*(d-1)*(d-2)*(d-3)*(d-4)/120 := by
  have eq:=congrArg (fun x:ℕ=>(x:ℝ)) (Nat.descFactorial_eq_factorial_mul_choose d 5)
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.factorial_succ,Nat.factorial_zero,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at eq
  rw [Nat.cast_sub (show 4≤d by omega),Nat.cast_sub (show 3≤d by omega),
    Nat.cast_sub (show 2≤d by omega),Nat.cast_sub (show 1≤d by omega)] at eq
  simp only [Nat.sub_zero,Nat.cast_ofNat] at eq
  linear_combination -eq/120

def mixedDifference {n} (T:Tri n) : ℤ :=
  (∑S∈T.val.powersetCard 5,mixed T S)-((conflictPairs T).card:ℤ)*totalE T
def connectedFive {n} (T:Tri n) : ℤ :=∑S∈T.val.powersetCard 5,quintic T S

theorem fifth_log {n} (hn : 3≤n) (T : Tri n) (rank : 5≤T.val.card) :
    let p:=partitionUnit (by omega : 2≤n) T T.val
    coeff 5 (logDerivative p)=(T.val.card:ℝ)-10*(conflictPairs T).card+60*tripleClass T 3-
      10*tripleClass T 2+45*(totalE T:ℝ)-25*(totalZ T:ℝ)+25*fourPaths T+5*connectedClass T 4 4+
      5*(mixedDifference T:ℝ)+5*(connectedFive T:ℝ) := by
  let p:=partitionUnit (by omega : 2≤n) T T.val
  let d:ℝ:=T.val.card
  let a:ℝ:=(conflictPairs T).card
  let b:ℝ:=tripleClass T 3
  let W:ℝ:=tripleClass T 2
  let e:ℝ:=totalE T
  let z:ℝ:=totalZ T
  let f:ℝ:=fourPaths T
  let g:ℝ:=connectedClass T 4 4
  let M:ℝ:=∑S∈T.val.powersetCard 5,mixed T S
  let Q:ℝ:=∑S∈T.val.powersetCard 5,quintic T S
  have hx : (mixedDifference T:ℝ)=M-a*e:=by simp [mixedDifference,M,a,e]
  have hq : (connectedFive T:ℝ)=Q:=by simp [connectedFive,Q]
  dsimp only
  rw [hx,hq]
  change coeff 5 (logDerivative p)=d-10*a+60*b-10*W+45*e-25*z+25*f+5*g+5*(M-a*e)+5*Q
  have h5 : coeff 5 (p:Series)=d*(d-1)*(d-2)*(d-3)*(d-4)/120+
      (d-2)*(d-3)*(d-4)/6*a+(d-3)*(d-4)/2*e+(d-4)*(a*(a-1)/2-W-3*b)+
      (d-3)*(2*W-e)+(d-5)*z+5*f+g+M+Q := by
    have eq : (s n T 5:ℝ)=(T.val.card.choose 5:ℝ)+((T.val.card-2).choose 3:ℝ)*a+
      ((T.val.card-3).choose 2:ℝ)*e+(d-4)*(((conflictPairs T).card.choose 2:ℝ)-W-3*b)+
      (d-3)*(2*W-e)+(d-5)*z+5*f+g+M+Q:=by
      dsimp only [d,a,b,W,e,z,f,g,M,Q];exact_mod_cast shell_five_exact hn T rank
    rw [choose5 _ rank,choose3 _ (by omega),Nat.cast_choose_two,Nat.cast_choose_two,
      Nat.cast_sub (show 2≤T.val.card by omega),Nat.cast_sub (show 3≤T.val.card by omega),Nat.cast_ofNat,Nat.cast_ofNat] at eq
    simp only [p,partitionUnit_val,coeff_partition_all_real]
    dsimp only [d,a]
    dsimp only [d,a] at eq
    linear_combination eq
  obtain ⟨h0,h1,h2,h3,h4⟩:=shell_polynomials hn T (by omega)
  change coeff 0 (p:Series)=1 at h0
  change coeff 1 (p:Series)=d at h1
  change coeff 2 (p:Series)=d*(d-1)/2+a at h2
  change coeff 3 (p:Series)=d*(d-1)*(d-2)/6+(d-2)*a+e at h3
  change coeff 4 (p:Series)=d*(d-1)*(d-2)*(d-3)/24+(d-2)*(d-3)/2*a+a*(a-1)/2+(d-4)*e+W-3*b+z at h4
  have l1 : coeff 1 (logDerivative p)=d:=(first_logDerivative p h0).trans h1
  have l2 : coeff 2 (logDerivative p)=2*a-d:=by rw [second_logDerivative p h0,h1,h2];ring
  obtain ⟨l3,l4⟩:=third_fourth_log hn T (by omega)
  change coeff 3 (logDerivative p)=d-6*a+3*e at l3
  change coeff 4 (logDerivative p)= -d+10*a-16*e+4*W-12*b+4*z at l4
  have eq:=newton p 4
  norm_num [sum_range_succ,h0,h1,h2,h3,h4,h5,l1,l2,l3,l4] at eq
  linear_combination eq

theorem fifth_log_bound {n} (hn : 3≤n) (T : Tri n) (rank : 5≤T.val.card) :
    |coeff 5 (logDerivative (partitionUnit (by omega : 2≤n) T T.val))|≤660000*(T.val.card:ℝ) := by
  rw [fifth_log hn T rank,abs_le]
  have tree:=dual_tree_budget hn T (by omega)
  have aa:=tree.pairs
  have bb:=tree.stars
  have ww:=tree.paths
  have ff:=tree.extensions
  have ee:=sum_E_bounds hn T
  have zz:=totalZ_lower hn T
  have fk:=four_forks_le hn T
  have zu:=sum_quartic_bound hn T
  have ml:=mixed_lower hn T
  change _ ≤ mixedDifference T at ml
  have mu : mixedDifference T≤ -2*totalE T+7*tripleClass T 3 := by
    unfold mixedDifference
    linarith only [sum_mixed hn T]
  have ql:=sum_quintic_lower hn T
  change _ ≤ connectedFive T at ql
  have qu:=sum_quintic hn T
  change connectedFive T≤_ at qu
  let D : ℤ:=(T.val.card:ℤ)-10*(conflictPairs T).card+60*tripleClass T 3-10*tripleClass T 2+
    45*totalE T-25*totalZ T+25*fourPaths T+5*connectedClass T 4 4+5*mixedDifference T+5*connectedFive T
  have bounds : -(660000*(T.val.card:ℤ))≤D ∧ D≤660000*(T.val.card:ℤ) := by
    dsimp only [D];constructor <;> omega
  dsimp only [D] at bounds
  exact_mod_cast bounds

end
end PolygonShell.FifthBell
#print axioms PolygonShell.FifthBell.fifth_log
#print axioms PolygonShell.FifthBell.fifth_log_bound
