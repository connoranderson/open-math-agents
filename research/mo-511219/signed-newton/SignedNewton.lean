import NewtonRange
open Classical Finset PowerSeries LinearShell PolygonPolymer OMA.S_mo_511219 AssocFar
namespace PolygonShell.NewtonFootprints
open PolygonShell.FifthBell PolygonShell.Fifth
noncomputable section

theorem signed {n} (hn:3≤n) (T:Tri n) (rank:5≤T.val.card) :
    let p:=partitionUnit (by omega : 2≤n) T T.val
    let d:ℝ:=T.val.card
    (0≤coeff 2 (logDerivative p) ∧ coeff 2 (logDerivative p)≤2*d) ∧
    (-10*d≤coeff 3 (logDerivative p) ∧ coeff 3 (logDerivative p)≤6*d) ∧
    (-100*d≤coeff 4 (logDerivative p) ∧ coeff 4 (logDerivative p)≤90*d) ∧
    (-4500*d≤coeff 5 (logDerivative p) ∧ coeff 5 (logDerivative p)≤1200*d) := by
  let p:=partitionUnit (by omega : 2≤n) T T.val
  let d:ℝ:=T.val.card
  let a:ℝ:=(conflictPairs T).card
  obtain ⟨h0,h1,h2,_,_⟩:=shell_polynomials hn T (by omega)
  change coeff 0 (p:Series)=1 at h0
  change coeff 1 (p:Series)=d at h1
  change coeff 2 (p:Series)=d*(d-1)/2+a at h2
  have two : coeff 2 (logDerivative p)=2*a-d:=by rw [second_logDerivative p h0,h1,h2];ring
  obtain ⟨three,four⟩:=third_fourth_log hn T (by omega)
  have five:=fifth_log hn T rank
  have mag:=sharp_fifth_numerator hn T rank
  change |coeff 5 (logDerivative p)|≤4500*d at mag
  obtain ⟨neg,_⟩:=abs_le.mp mag
  dsimp only
  refine ⟨?_,?_,?_,⟨by simpa only [neg_mul] using neg,?_⟩⟩
  all_goals try rw [show coeff 2 (logDerivative (partitionUnit (by omega : 2≤n) T T.val))=2*a-d from two]
  all_goals try rw [three]
  all_goals try rw [four]
  all_goals try rw [five]
  all_goals
    have tree:=dual_tree_budget hn T (by omega)
    have aa:=tree.pairs
    have bb:=tree.stars
    have ww:=tree.paths
    have ff:=tree.extensions
    have ee:=sum_E_bounds hn T
    have el:=sum_E_lower hn T
    have zl:=totalZ_lower hn T
    have fk:=four_forks_le hn T
    have zu:=sum_quartic_bound hn T
    have mu : mixedDifference T≤ -2*totalE T+7*tripleClass T 3 := by
      unfold mixedDifference;linarith only [sum_mixed hn T]
    have qu:=sum_quintic hn T
    change connectedFive T≤_ at qu
    try dsimp only [a,d]
  · have eq : 0≤2*((conflictPairs T).card:ℤ)-(T.val.card:ℤ) ∧
        2*((conflictPairs T).card:ℤ)-(T.val.card:ℤ)≤2*(T.val.card:ℤ):=by constructor <;> omega
    exact_mod_cast eq
  · let v:ℤ:=T.val.card-6*((conflictPairs T).card:ℤ)+3*totalE T
    have eq : -10*(T.val.card:ℤ)≤v ∧ v≤6*T.val.card:=by dsimp [v];constructor <;> omega
    dsimp only [v] at eq;exact_mod_cast eq
  · let v:ℤ:= -(T.val.card:ℤ)+10*(conflictPairs T).card-16*totalE T+4*tripleClass T 2-12*tripleClass T 3+4*totalZ T
    have eq : -100*(T.val.card:ℤ)≤v ∧ v≤90*T.val.card:=by dsimp [v];constructor <;> omega
    dsimp only [v] at eq;exact_mod_cast eq
  · let v : ℤ:=(T.val.card:ℤ)-10*(conflictPairs T).card+60*tripleClass T 3-10*tripleClass T 2+
        45*totalE T-25*totalZ T+25*fourPaths T+5*connectedClass T 4 4+5*mixedDifference T+5*connectedFive T
    have eq : v≤1200*(T.val.card:ℤ):=by dsimp only [v];omega
    dsimp only [v] at eq;exact_mod_cast eq

end
end PolygonShell.NewtonFootprints
#print axioms PolygonShell.NewtonFootprints.signed
