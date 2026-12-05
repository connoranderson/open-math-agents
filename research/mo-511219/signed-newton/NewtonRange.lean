import LocalNewtonTransport
import ClusterSizes
import FifthBellFifth
open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar PolygonPolymer
namespace PolygonShell.NewtonFootprints
noncomputable section
open PolygonShell.FifthBell PolygonShell.Fifth

def locBound : ℕ→ℕ
  | 1=>1|2=>2|3=>147|4=>312|5=>504|6=>252|_=>0

theorem zero_contribution {n} (hn:2≤n) (T:Tri n) (j:ℕ) : contribution T j ∅=0 := by
  rw [contribution,BooleanDiff.empty]
  have eq:=moment_real hn T j ∅
  simp [LinearShell.logDerivative_one] at eq
  exact_mod_cast eq

theorem moment_bound {n} (hn:3≤n) (T:Tri n)
    (localRows : ∀r:Fin 7,0<r.val → ∀U:Tri (r.val+3),|contribution U 5 U.val|≤(locBound r:ℤ)) :
    |moment T 5 T.val|≤250295*(T.val.card:ℤ) := by
  classical
  let F:=T.val.powerset
  let G:=ClusterSizes.family T
  let w (r:ℕ):ℤ:=locBound r
  have inv: (∑S∈F,contribution T 5 S)=moment T 5 T.val:=BooleanDiff.inversion _ _
  have bound (S) (hs:S∈F) : |contribution T 5 S| ≤ ∑r∈range 7, if S∈G r then w r else 0 := by
    have sub:=mem_powerset.mp hs
    have nn : 0≤∑r∈range 7,if S∈G r then w r else 0 :=
      sum_nonneg (fun r _=>ite_nonneg (Int.natCast_nonneg _) (le_refl _))
    by_cases ep:S=∅
    · rw [ep,zero_contribution (by omega) _ _,abs_zero];exact ep ▸ nn
    by_cases con:linked T S
    swap
    · rw [contribution_unlinked hn T S sub (nonempty_iff_ne_empty.mpr ep) con 5,abs_zero];exact nn
    by_cases big:6<S.card
    · rw [show contribution T 5 S=0 from moment_rank (by omega) T 5 S big,abs_zero];exact nn
    have m:S∈G S.card:=mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,rfl⟩,con⟩
    obtain ⟨j,U,f,dim,lab,model⟩:=connected_model n hn T S sub con
    have q:|contribution T 5 S|≤w S.card:=by
      rw [←lab,model_contribution model Subset.rfl,lab]
      subst j
      exact localRows ⟨S.card,by omega⟩ (card_pos.mpr (nonempty_iff_ne_empty.mpr ep)) U
    have single:=Finset.single_le_sum (s:=range 7) (f:=fun r=>if S∈G r then w r else 0)
      (fun r _=>ite_nonneg (Int.natCast_nonneg _) (le_refl _)) (show S.card∈range 7 by simp;omega)
    rw [if_pos m] at single
    exact q.trans single
  have each (r:ℕ) : (∑S∈F,if S∈G r then w r else 0)=(G r).card*w r := by
    rw [←sum_filter]
    have same:F.filter (fun S=>S∈G r)=G r :=by
      ext S;exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨mem_powerset.mpr
        (mem_powersetCard.mp (mem_filter.mp h).1).1,h⟩⟩
    rw [same,sum_const,nsmul_eq_mul]
  have cardBound (r:ℕ) : ((G r).card:ℤ)*w r≤(T.val.card:ℤ)*(r.factorial*w r) := by
    by_cases pos:1≤r
    · have cnt : ((G r).card:ℤ)≤(T.val.card:ℤ)*r.factorial:=by exact_mod_cast ClusterSizes.total T r pos
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right cnt (by dsimp [w];positivity)
    · obtain rfl:r=0:=by omega
      simp [w,locBound]
  rw [←inv]
  calc
    _ ≤ ∑S∈F,|contribution T 5 S|:=Finset.abs_sum_le_sum_abs .. 
    _ ≤ _ := sum_le_sum bound
    _ = ∑r∈range 7,((G r).card:ℤ)*w r:=by rw [sum_comm];simp_rw [each]
    _ ≤ ∑r∈range 7,(T.val.card:ℤ)*(r.factorial*w r):=sum_le_sum (fun r _=>cardBound r)
    _ = _ :=by rw [←mul_sum];norm_num [sum_range_succ,w,locBound,Nat.factorial];ring

theorem sharp_fifth_numerator {n} (hn:3≤n) (T:Tri n) (rank:5≤T.val.card) :
    |PowerSeries.coeff 5 (LinearShell.logDerivative (partitionUnit (by omega : 2≤n) T T.val))|≤4500*(T.val.card:ℝ) := by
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
  have bound (S:Finset (Diag n)) (hs:S∈T.val.powersetCard 5) :
      (if linked T S then (-2:ℤ) else 0)≤quintic T S := by
    obtain ⟨sub,sz⟩:=mem_powersetCard.mp hs
    rcases face_dichotomy n hn T S sub (card_pos.mp (by omega)) with ⟨m,U,f,dim,lab,model⟩|cut
    · obtain rfl : m=8:=by omega
      have con : linked T S:=lab ▸ model.map_linked (Subset.rfl) (AssocDual.linked_all (by decide) U)
      rw [if_pos con,←lab,quintic_map model Subset.rfl]
      obtain ⟨i,rfl⟩:=Octagon.catalog.vertex_bijective.2 U
      have eq:=congrArg (fun p:Octagon.Profile=>p.2.2.2.2) (Octagon.profile_eq i)
      change quintic _ _= _ at eq
      rw [eq]
      have known:∀j:Fin 11,(-2:ℤ)≤Octagon.classes[j.val]!.2.2.2.2:=by decide
      exact known _
    · rw [quintic_split hn T S sub sz cut];split <;> decide
  have ql:=sum_le_sum bound
  rw [←sum_filter,sum_const,nsmul_eq_mul] at ql
  change ((ClusterSizes.family T 5).card:ℤ)*(-2)≤connectedFive T at ql
  have pop: (ClusterSizes.family T 5).card≤T.val.card*120:=ClusterSizes.total T 5 (by decide)
  have qu:=sum_quintic hn T
  change connectedFive T≤_ at qu
  let D : ℤ:=(T.val.card:ℤ)-10*(conflictPairs T).card+60*tripleClass T 3-10*tripleClass T 2+
    45*totalE T-25*totalZ T+25*fourPaths T+5*connectedClass T 4 4+5*mixedDifference T+5*connectedFive T
  have bounds : -(4500*(T.val.card:ℤ))≤D ∧ D≤4500*(T.val.card:ℤ) := by
    dsimp only [D];constructor <;> omega
  dsimp only [D] at bounds
  exact_mod_cast bounds

end
end PolygonShell.NewtonFootprints
#print axioms PolygonShell.NewtonFootprints.moment_bound
#print axioms PolygonShell.NewtonFootprints.sharp_fifth_numerator
