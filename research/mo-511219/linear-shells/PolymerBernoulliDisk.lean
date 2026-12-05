import PolymerComplexDisk
import PolymerBernoulliMajorant

open Classical Finset OMA.S_mo_511219 AssocFar AssocCuts LinearShell
noncomputable section
namespace PolygonPolymer
open _root_.PolygonPolymer.Bernoulli

theorem bernoulli_disk_quotient {n} (hn : 3≤n) (T : Tri n) (z : ℂ) (hz : ‖z‖≤ sharpRadius) (U : Finset (Diag n))
    (sub : U⊆T.val) :
    evalAt z (partition T U)≠0 ∧ ∀x∈U, ‖evalAt z (partition T U)/evalAt z (partition T (U.erase x))-1‖≤delta := by
  classical
  let Z (A : Finset (Diag n)):=evalAt z (partition T A)
  change Z U≠0 ∧ ∀x∈U, ‖Z U/Z (U.erase x)-1‖≤delta
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have one (x) (xu : x∈U) : ‖Z U/Z (U.erase x)-1‖≤delta := by
      let E:=U.erase x
      have prior (A : Finset (Diag n)) (ae : A⊆E) := ih A (lt_of_le_of_lt ae (erase_ssubset xu))
        (ae.trans ((erase_subset ..).trans sub))
      have nz : Z E≠0 := (prior E Subset.rfl).1
      have tel:=complex_telescope Z E (fun A a=>(prior A a).1) (fun A a=>(prior A a).2)
      have split : Z U=Z E+∑C∈anchored T U x,evalAt z (activity T C)*Z (U\closedN T C) := by
        simpa only [Z,E,map_mul,map_sum,map_add] using congrArg (evalAt z) (partition_delete hn T U sub x)
      change ‖Z U/Z E-1‖≤delta
      rw [split,add_div,div_self nz,add_sub_cancel_left,Finset.sum_div]
      apply (norm_sum_le ..).trans
      apply majorant T U sub x xu
      intro C hc
      obtain ⟨cu,xc,con⟩:=mem_filter.mp hc
      have h:=neighborhood_loss T U C ((mem_powerset.mp cu).trans sub) xc con
      rw [mul_div_assoc]
      rw [norm_mul]
      have ct:=(mem_powerset.mp cu).trans sub
      have act:=activity_norm_le (by omega : 2≤n) T C z (hz.trans (by norm_num : sharpRadius≤1))
      have scale : ((targets T C).card:ℝ)≤4^(C.card-1) := by exact_mod_cast targets_sharp hn T C ct con
      have act':=act.trans (mul_le_mul scale (pow_le_pow_left₀ (norm_nonneg z) hz C.card) (by positivity) (by positivity))
      have ratio:=(tel _ h.1).trans (pow_le_pow_right₀ (by norm_num : 1≤factor) h.2)
      exact mul_le_mul act' ratio (norm_nonneg _) (by positivity)
    refine ⟨?_,one⟩
    by_cases ne : U.Nonempty
    · obtain ⟨x,hx⟩:=ne
      intro zero
      have h:=one x hx
      rw [zero,zero_div,zero_sub,norm_neg,norm_one] at h
      norm_num [delta] at h
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp [Z,partition]

theorem bernoulli_zero_free {n} (hn : 3≤n) (T : Tri n) (z : ℂ) (hz : ‖z‖≤1/56) :
    (partition T T.val).eval₂ (Nat.castRingHom ℂ) z≠0 :=
  (bernoulli_disk_quotient hn T z hz T.val Subset.rfl).1

end PolygonPolymer
#print axioms PolygonPolymer.bernoulli_zero_free
