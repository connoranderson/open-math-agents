import HyperbolaGeometry
import FormalConjectures.ErdosProblems.«827»

/-! The large real branches of a rectangular hyperbola form a general-position set. -/
open EuclideanGeometry
namespace RectangularCircumradii

theorem point_injective : Function.Injective point := fun _ _ h => congrArg (fun p : Plane => p 0) h

theorem three_distances {a b c : ℝ} (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    let o := center a b c
    let r := Real.sqrt (radiusSq a b c)
    dist (point a) o=r ∧ dist (point b) o=r ∧ dist (point c) o=r := by
  intro o r
  have eq (t : ℝ) (ht : t≠0) (belongs : t=a ∨ t=b ∨ t=c) : dist (point t) o=r := by
    have sq : dist (point t) o^2=radiusSq a b c := by
      apply sub_eq_zero.mp
      rw [show o=center a b c from rfl,circle_power ha hb hc ht]
      rcases belongs with e|e|e <;> simp [e]
    change _=Real.sqrt _
    rw [← sq,Real.sqrt_sq dist_nonneg]
  exact ⟨eq _ ha (.inl rfl),eq _ hb (.inr (.inl rfl)),eq _ hc (.inr (.inr rfl))⟩

theorem big_hyperbola_general : InGeneralPosition (point '' {t : ℝ | 1 < |t|}) := by
  have ne {a : ℝ} (h : 1 < |a|) : a≠0 := fun e => by subst a; norm_num at h
  constructor
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩ hab hbc hac
    obtain ⟨ka,kb,kc⟩ := three_distances (ne ha) (ne hb) (ne hc)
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
    obtain ⟨ka,kb,kc⟩ := three_distances (ne ha) (ne hb) (ne hc)
    have eq : o=center a b c := by
      by_contra no
      rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) no hab ea eb ec ka kb kc with h|h
      · exact hac h.symm
      · exact hbc h.symm
    have p := circle_power (ne ha) (ne hb) (ne hc) (ne hd)
    have rs := radius_formula (ne ha) (ne hb) (ne hc) (fun e => hab (congrArg point e))
      (fun e => hac (congrArg point e)) (fun e => hbc (congrArg point e)) o ea eb ec
    rw [← eq,ed,rs,sub_self] at p
    have nd (w) (h : point w≠point d) : d-w≠0 := sub_ne_zero.mpr fun e => h (congrArg point e.symm)
    have e : d=(a*b*c)⁻¹ := sub_eq_zero.mp ((mul_eq_zero.mp
      ((div_eq_zero_iff.mp p.symm).resolve_right (pow_ne_zero _ (ne hd)))).resolve_left
       (mul_ne_zero (mul_ne_zero (nd _ had) (nd _ hbd)) (nd _ hcd)))
    have g : 1 < |a*b*c| := by
      rw [abs_mul,abs_mul]; exact one_lt_mul_of_lt_of_le ((one_lt_mul_of_lt_of_le ha hb.le)) hc.le
    change 1 < |d| at hd
    have lt : |d| < 1 := by rw [e,abs_inv]; exact inv_lt_one_of_one_lt₀ g
    exact (not_lt_of_ge hd.le) lt

end RectangularCircumradii
