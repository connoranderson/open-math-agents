import HyperbolaPosition

/-! A test for general position on a normalized rectangular hyperbola. -/
open EuclideanGeometry
namespace RectangularCircumradii.Pasch12

theorem hyperbola_general {S : Set ℝ} (nz : ∀ t∈S,t≠0)
    (nprod : ∀ a∈S, ∀ b∈S, ∀ c∈S, ∀ d∈S,
      a≠b → a≠c → a≠d → b≠c → b≠d → c≠d → a*b*c*d≠1) :
    InGeneralPosition (point '' S) := by
  constructor
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩ hab hbc hac
    obtain ⟨ka,kb,kc⟩ := three_distances (nz a ha) (nz b hb) (nz c hc)
    apply affineIndependent_iff_not_collinear_set.mp
    apply Cospherical.affineIndependent_of_ne _ hab hac hbc
    refine ⟨center a b c,Real.sqrt (radiusSq a b c),?_⟩
    intro p hp
    rcases hp with (rfl|rfl|h)
    · exact ka
    · exact kb
    · exact (Set.mem_singleton_iff.mp h) ▸ kc
  · intro T hT hn hs
    obtain ⟨A,B,C,D,hab,hac,had,hbc,hbd,hcd,rfl⟩ := Set.ncard_eq_four.mp hn
    obtain ⟨a,ha,rfl⟩:=hT (show A∈({A,B,C,D} : Set Plane) by simp)
    obtain ⟨b,hb,rfl⟩:=hT (show B∈({point a,B,C,D} : Set Plane) by simp)
    obtain ⟨c,hc,rfl⟩:=hT (show C∈({point a,point b,C,D} : Set Plane) by simp)
    obtain ⟨d,hd,rfl⟩:=hT (show D∈({point a,point b,point c,D} : Set Plane) by simp)
    obtain ⟨o,r,rr⟩ := hs
    have ea:=rr _ (show point a∈({point a,point b,point c,point d} : Set Plane) by simp)
    have eb:=rr _ (show point b∈({point a,point b,point c,point d} : Set Plane) by simp)
    have ec:=rr _ (show point c∈({point a,point b,point c,point d} : Set Plane) by simp)
    have ed:=rr _ (show point d∈({point a,point b,point c,point d} : Set Plane) by simp)
    obtain ⟨ka,kb,kc⟩ := three_distances (nz a ha) (nz b hb) (nz c hc)
    have eq : o=center a b c := by
      by_contra no
      rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) no hab ea eb ec ka kb kc with h|h
      · exact hac h.symm
      · exact hbc h.symm
    have p := circle_power (nz a ha) (nz b hb) (nz c hc) (nz d hd)
    have rs := radius_formula (nz a ha) (nz b hb) (nz c hc) (fun e => hab (congrArg point e))
      (fun e => hac (congrArg point e)) (fun e => hbc (congrArg point e)) o ea eb ec
    rw [← eq,ed,rs,sub_self] at p
    have nd (w) (h : point w≠point d) : d-w≠0 := sub_ne_zero.mpr fun e => h (congrArg point e.symm)
    have e : d=(a*b*c)⁻¹ := sub_eq_zero.mp ((mul_eq_zero.mp
      ((div_eq_zero_iff.mp p.symm).resolve_right (pow_ne_zero _ (nz d hd)))).resolve_left
       (mul_ne_zero (mul_ne_zero (nd _ had) (nd _ hbd)) (nd _ hcd)))
    apply nprod a ha b hb c hc d hd
      (fun e => hab (congrArg point e)) (fun e => hac (congrArg point e))
      (fun e => had (congrArg point e)) (fun e => hbc (congrArg point e))
      (fun e => hbd (congrArg point e)) (fun e => hcd (congrArg point e))
    rw [e,mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero (nz a ha) (nz b hb)) (nz c hc))]

end RectangularCircumradii.Pasch12
