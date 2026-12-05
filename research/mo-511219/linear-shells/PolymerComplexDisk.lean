import PolymerComplexTelescope
import PolymerQuotient

open Classical Finset OMA.S_mo_511219 AssocFar AssocCuts LinearShell
noncomputable section
namespace PolygonPolymer

def evalAt (z : ℂ) : Polynomial ℕ →+* ℂ := Polynomial.eval₂RingHom (Nat.castRingHom ℂ) z

private theorem term_norm {n} (hn : 3≤n) (T : Tri n) (U C : Finset (Diag n)) (sub : U⊆T.val)
    (x : Diag n) (ca : C∈anchored T U x) (z : ℂ) (hz : ‖z‖≤radius)
    (v : ℂ) (bound : ‖v‖≤factor^((U.erase x)\(U\closedN T C)).card) :
    ‖evalAt z (activity T C)*v‖≤layerWeight C.card := by
  classical
  obtain ⟨cu,xc,con⟩:=mem_filter.mp ca
  have ct:=(mem_powerset.mp cu).trans sub
  obtain ⟨_,lost⟩:=neighborhood_loss T U C ct xc con
  have q:=bound.trans (pow_le_pow_right₀ (by norm_num : 1≤factor) lost)
  rw [norm_mul]
  cases sz : C.card with
  | zero => exact (Nat.ne_of_gt (card_pos.mpr con.1) sz).elim
  | succ j =>
    cases j with
    | zero =>
      obtain ⟨a,eq⟩:=card_eq_one.mp sz
      have ha:=ct (eq.symm ▸ mem_singleton_self a)
      rw [eq,activity_singleton hn T ha]
      change ‖(Polynomial.X:Polynomial ℕ).eval₂ (Nat.castRingHom ℂ) z‖*‖v‖≤_
      rw [Polynomial.eval₂_X]
      rw [sz] at q
      exact mul_le_mul hz q (norm_nonneg _) (by norm_num)
    | succ j =>
      have act:=norm_connected hn T C ct con z (hz.trans (by norm_num : radius≤1))
      have rad:=pow_le_pow_left₀ (norm_nonneg z) hz C.card
      have scale:=mul_le_mul_of_nonneg_left rad (by positivity : 0≤2*(4:ℝ)^(C.card-1))
      have lim:=act.trans scale
      rw [sz] at lim q
      exact mul_le_mul lim q (norm_nonneg _) (by positivity)

theorem disk_quotient {n} (hn : 3≤n) (T : Tri n) (z : ℂ) (hz : ‖z‖≤radius) (U : Finset (Diag n))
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
      apply anchored_majorant T U sub x
      intro C hc
      obtain ⟨cu,xc,con⟩:=mem_filter.mp hc
      have h:=neighborhood_loss T U C ((mem_powerset.mp cu).trans sub) xc con
      rw [mul_div_assoc]
      exact term_norm hn T U C sub x hc z hz _ (tel _ h.1)
    refine ⟨?_,one⟩
    by_cases ne : U.Nonempty
    · obtain ⟨x,hx⟩:=ne
      intro zero
      have h:=one x hx
      rw [zero,zero_div,zero_sub,norm_neg,norm_one] at h
      norm_num [delta] at h
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp [Z,partition]

theorem shell_polynomial_zero_free {n} (hn : 3≤n) (T : Tri n) (z : ℂ) (hz : ‖z‖≤1/128) :
    (partition T T.val).eval₂ (Nat.castRingHom ℂ) z≠0 :=
  (disk_quotient hn T z hz T.val Subset.rfl).1

end PolygonPolymer
#print axioms PolygonPolymer.disk_quotient
#print axioms PolygonPolymer.shell_polynomial_zero_free
