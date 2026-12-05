import NewtonFootprints
import FourthQuarticLower
import PolymerFactorization
open Classical Finset PowerSeries LinearShell OMA.S_mo_511219 AssocCuts AssocFar PolygonPolymer
namespace PolygonShell.NewtonFootprints
noncomputable section

private theorem separate_sum {α M : Type*} [DecidableEq α] [AddCommMonoid M] (L R:Finset α)
    (dis:Disjoint L R) (f:Finset α→M) :
    (∑S∈(L∪R).powerset,f S)=∑A∈L.powerset,∑B∈R.powerset,f (A∪B) := by
  classical
  rw [←sum_product']
  symm
  apply sum_bij' (fun p _=>p.1∪p.2) (fun S _=>(S∩L,S∩R))
  · rintro ⟨a,b⟩ h
    obtain ⟨as,br⟩:=mem_product.mp h
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp as) (mem_powerset.mp br))
  · intro A _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨al,br⟩:=mem_product.mp h
    have da:=dis.mono_left (mem_powerset.mp al)
    have db:=dis.symm.mono_left (mem_powerset.mp br)
    simp [union_inter_distrib_right,inter_eq_left.mpr (mem_powerset.mp al),inter_eq_left.mpr (mem_powerset.mp br),
      disjoint_iff_inter_eq_empty.mp da,disjoint_iff_inter_eq_empty.mp db]
  · intro A ha
    exact (inter_union_distrib_left A L R).symm.trans (inter_eq_left.mpr (mem_powerset.mp ha))
  · intro _ _;rfl

private theorem partition_mul {n} {T:Tri n} {L R:Finset (Diag n)} (ind:Independent T L R) :
    partition T (L∪R)=partition T L*partition T R := by
  unfold partition
  rw [separate_sum L R ind.dis,sum_mul_sum]
  apply sum_congr rfl;intro A ha;apply sum_congr rfl;intro B hb
  apply Polynomial.coe_injective ℕ
  simpa only [Polynomial.coe_mul,activity_series] using ind.profile_mul A (mem_powerset.mp ha) B (mem_powerset.mp hb)

private theorem moment_add {n} (hn:2≤n) {T:Tri n} {L R:Finset (Diag n)}
    (ind:Independent T L R) (k:ℕ) : moment T k (L∪R)=moment T k L+moment T k R := by
  have u : partitionUnit hn T (L∪R)=partitionUnit hn T L*partitionUnit hn T R :=by
    apply Units.ext; simp only [Units.val_mul,partitionUnit_val,partition_mul ind,map_mul]
  have eq : (moment T k (L∪R):ℝ)=(moment T k L:ℝ)+(moment T k R:ℝ) := by
    rw [moment_real hn,moment_real hn,moment_real hn,u,logDerivative_mul,map_add]
  exact_mod_cast eq

private theorem diff_one {α:Type*} [DecidableEq α] (C:Finset α) (pos:C.Nonempty) :
    BooleanDiff.diff (fun _:Finset α=>(1:ℤ)) C=0 := by
  obtain ⟨x,hx⟩:=pos
  have h:=BooleanDiff.insert_diff (fun _:Finset α=>(1:ℤ)) (C.erase x) x (Finset.notMem_erase x C)
  rw [insert_erase hx] at h
  exact h.trans (sub_self _)

def contribution {n} (T:Tri n) (k:ℕ) := BooleanDiff.diff (moment T k)

theorem contribution_split {n} (hn:2≤n) (T:Tri n) (S:Finset (Diag n)) (cut:splitFace T S) (k:ℕ) :
    contribution T k S=0 := by
  obtain ⟨L,R,rfl,ds,lp,rp,law⟩:=cut
  let ind : Independent T L R:=⟨ds,law⟩
  have eq:=BooleanDiff.product_pair ds (moment T k) (moment T k) (fun _=>1) (fun _=>1) (moment T k)
    (fun A a B b=>by
      have small : Independent T A B:=⟨ds.mono a b,fun _ h _ j=>ind.profile_mul _ (h.trans a) _ (j.trans b)⟩
      simpa only [one_mul,mul_one] using moment_add hn small k)
  simpa only [contribution,diff_one L lp,diff_one R rp,mul_zero,zero_mul,add_zero] using eq

theorem contribution_unlinked {n} (hn:3≤n) (T:Tri n) (S:Finset (Diag n)) (sub:S⊆T.val)
    (pos:S.Nonempty) (off:¬linked T S) (k:ℕ) : contribution T k S=0 := by
  by_contra ne
  rcases face_dichotomy n hn T S sub pos with ⟨m,U,f,dim,lab,model⟩|cut
  · have rank:=card_pos.mpr pos
    have h4 : 4 ≤ m:=by omega
    exact off (lab ▸ model.map_linked (Subset.rfl) (AssocDual.linked_all h4 U))
  · exact ne (contribution_split (by omega) T S cut k)

end
end PolygonShell.NewtonFootprints
#print axioms PolygonShell.NewtonFootprints.contribution_unlinked
