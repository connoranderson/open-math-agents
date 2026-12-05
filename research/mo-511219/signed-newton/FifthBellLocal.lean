import ThirdShellAll
import FourthQuarticLower
import FourthForks
import PolymerUnits
import LinearNewton

open Classical Finset PowerSeries LinearShell PolygonPolymer OMA.S_mo_511219 AssocFar
namespace PolygonShell.FifthBell
noncomputable section

theorem choose3 (d : ℕ) (hd : 3≤d) :
    (d.choose 3:ℝ)=(d:ℝ)*(d-1)*(d-2)/6 := by
  have eq := congrArg (fun x : ℕ => (x:ℝ)) (Nat.descFactorial_eq_factorial_mul_choose d 3)
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.factorial_succ,Nat.factorial_zero,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at eq
  rw [Nat.cast_sub (show 2≤d by omega),Nat.cast_sub (show 1≤d by omega)] at eq
  simp only [Nat.sub_zero,Nat.cast_ofNat] at eq
  linear_combination -eq/6

theorem choose4 (d : ℕ) (hd : 4≤d) :
    (d.choose 4:ℝ)=(d:ℝ)*(d-1)*(d-2)*(d-3)/24 := by
  have eq := congrArg (fun x : ℕ => (x:ℝ)) (Nat.descFactorial_eq_factorial_mul_choose d 4)
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.factorial_succ,Nat.factorial_zero,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at eq
  rw [Nat.cast_sub (show 3≤d by omega),Nat.cast_sub (show 2≤d by omega),Nat.cast_sub (show 1≤d by omega)] at eq
  simp only [Nat.sub_zero,Nat.cast_ofNat] at eq
  linear_combination -eq/24

theorem shell_polynomials {n} (hn : 3≤n) (T : Tri n) (rank : 4≤T.val.card) :
    let p:=partitionUnit (by omega : 2≤n) T T.val
    let d:ℝ:=T.val.card
    let a:ℝ:=(conflictPairs T).card
    let b:ℝ:=tripleClass T 3
    let W:ℝ:=tripleClass T 2
    let e:ℝ:=totalE T
    let z:ℝ:=totalZ T
    coeff 0 (p:Series)=1 ∧ coeff 1 (p:Series)=d ∧ coeff 2 (p:Series)=d*(d-1)/2+a ∧
    coeff 3 (p:Series)=d*(d-1)*(d-2)/6+(d-2)*a+e ∧ coeff 4 (p:Series)=
      d*(d-1)*(d-2)*(d-3)/24+(d-2)*(d-3)/2*a+a*(a-1)/2+(d-4)*e+W-3*b+z := by
  dsimp only
  let p:=partitionUnit (by omega : 2≤n) T T.val
  let d:ℝ:=T.val.card
  let a:ℝ:=(conflictPairs T).card
  let b:ℝ:=tripleClass T 3
  let W:ℝ:=tripleClass T 2
  let e:ℝ:=totalE T
  let z:ℝ:=totalZ T
  have h0 : coeff 0 (p:Series)=1:=partition_zero_real (by omega) T T.val
  have h1 : coeff 1 (p:Series)=d:=partition_one_real hn T T.val Subset.rfl
  have h2 : coeff 2 (p:Series)=d*(d-1)/2+a := by
    have eq : (s n T 2:ℝ)=(T.val.card.choose 2:ℝ)+((conflictPairs T).card:ℝ):=by
      exact_mod_cast two_shell_exact (by omega : 2≤n) T
    rw [Nat.cast_choose_two] at eq
    simpa only [p,partitionUnit_val,coeff_partition_all_real,d,a] using eq
  have h3 : coeff 3 (p:Series)=d*(d-1)*(d-2)/6+(d-2)*a+e := by
    have eq : (s n T 3:ℝ)=(T.val.card.choose 3:ℝ)+(d-2)*a+e:=by
      dsimp [d,a,e];exact_mod_cast shell_three_exact hn T (by omega)
    rw [choose3 _ (by omega)] at eq
    simpa only [p,partitionUnit_val,coeff_partition_all_real,d] using eq
  have h4 : coeff 4 (p:Series)=d*(d-1)*(d-2)*(d-3)/24+
      (d-2)*(d-3)/2*a+a*(a-1)/2+(d-4)*e+W-3*b+z := by
    have eq : (s n T 4:ℝ)=(T.val.card.choose 4:ℝ)+((T.val.card-2).choose 2:ℝ)*a+
      ((conflictPairs T).card.choose 2:ℝ)+(d-4)*e+W-3*b+z:=by
      dsimp [d,a,b,W,e,z];exact_mod_cast shell_four_exact hn T (by omega)
    rw [choose4 _ rank,Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_sub (by omega : 2≤T.val.card),Nat.cast_ofNat] at eq
    change (s n T 4:ℝ)=d*(d-1)*(d-2)*(d-3)/24+(d-2)*(d-2-1)/2*a+a*(a-1)/2+(d-4)*e+W-3*b+z at eq
    rw [show d-2-1=d-3 by ring] at eq
    simpa only [p,partitionUnit_val,coeff_partition_all_real] using eq
  exact ⟨h0,h1,h2,h3,h4⟩

theorem third_fourth_log {n} (hn : 3≤n) (T : Tri n) (rank : 4≤T.val.card) :
    let p:=partitionUnit (by omega : 2≤n) T T.val
    let d:ℝ:=T.val.card
    let a:ℝ:=(conflictPairs T).card
    let b:ℝ:=tripleClass T 3
    let W:ℝ:=tripleClass T 2
    let e:ℝ:=totalE T
    let z:ℝ:=totalZ T
    coeff 3 (logDerivative p)=d-6*a+3*e ∧
      coeff 4 (logDerivative p)= -d+10*a-16*e+4*W-12*b+4*z := by
  dsimp only
  let p:=partitionUnit (by omega : 2≤n) T T.val
  let d:ℝ:=T.val.card
  let a:ℝ:=(conflictPairs T).card
  let b:ℝ:=tripleClass T 3
  let W:ℝ:=tripleClass T 2
  let e:ℝ:=totalE T
  let z:ℝ:=totalZ T
  change coeff 3 (logDerivative p)=d-6*a+3*e ∧ coeff 4 (logDerivative p)= -d+10*a-16*e+4*W-12*b+4*z
  obtain ⟨h0,h1,h2,h3,h4⟩:=shell_polynomials hn T rank
  change coeff 0 (p:Series)=1 at h0
  change coeff 1 (p:Series)=d at h1
  change coeff 2 (p:Series)=d*(d-1)/2+a at h2
  change coeff 3 (p:Series)=d*(d-1)*(d-2)/6+(d-2)*a+e at h3
  change coeff 4 (p:Series)=d*(d-1)*(d-2)*(d-3)/24+(d-2)*(d-3)/2*a+a*(a-1)/2+(d-4)*e+W-3*b+z at h4
  have l1 : coeff 1 (logDerivative p)=d:=(first_logDerivative p h0).trans h1
  have l2 : coeff 2 (logDerivative p)=2*a-d := by rw [second_logDerivative p h0,h1,h2];ring
  have eq3:=newton p 2
  norm_num [sum_range_succ,h0,l1,l2,h1,h2,h3] at eq3
  have l3 : coeff 3 (logDerivative p)=d-6*a+3*e := by linear_combination eq3
  have eq4:=newton p 3
  norm_num [sum_range_succ,h0,l1,l2,l3,h1,h2,h3,h4] at eq4
  exact ⟨l3,by linear_combination eq4⟩

theorem local_bounds {n} (hn : 3≤n) (T : Tri n) (rank : 4≤T.val.card) :
    let p:=partitionUnit (by omega : 2≤n) T T.val
    |coeff 3 (logDerivative p)|≤16*(T.val.card:ℝ) ∧ |coeff 4 (logDerivative p)|≤200*(T.val.card:ℝ) := by
  obtain ⟨eq3,eq4⟩:=third_fourth_log hn T rank
  dsimp only
  rw [eq3,eq4,abs_le,abs_le]
  have tree:=dual_tree_budget hn T (by omega)
  have aa:=tree.pairs
  have bb:=tree.stars
  have ww:=tree.paths
  have ff:=tree.extensions
  have ee:=sum_E_bounds hn T
  have zz:=Fifth.totalZ_lower hn T
  have fk:=Fifth.four_forks_le hn T
  have zu:=sum_quartic_bound hn T
  set d:=T.val.card
  let a:ℤ:=(conflictPairs T).card
  let b:ℤ:=tripleClass T 3
  let w:ℤ:=tripleClass T 2
  have h3 : -(16*(d:ℤ))≤(d:ℤ)-6*a+3*totalE T ∧ (d:ℤ)-6*a+3*totalE T≤16*d := by
    dsimp [a,d];constructor <;> omega
  have h4 : -(200*(d:ℤ)) ≤ -(d:ℤ)+10*a-16*totalE T+4*w-12*b+4*totalZ T ∧
      -(d:ℤ)+10*a-16*totalE T+4*w-12*b+4*totalZ T ≤ 200*d := by
    dsimp [a,b,w,d];constructor <;> omega
  dsimp [a] at h3
  dsimp [a,b,w] at h4
  exact ⟨by exact_mod_cast h3,by exact_mod_cast h4⟩

end
end PolygonShell.FifthBell
#print axioms PolygonShell.FifthBell.third_fourth_log
#print axioms PolygonShell.FifthBell.local_bounds
