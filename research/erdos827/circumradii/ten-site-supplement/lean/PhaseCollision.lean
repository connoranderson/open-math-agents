import PhaseChord
import ChordWeak

/-! Equality of endpoint phases rules out a chord with precisely two unpaired
observers. A chord with exactly one unpaired observer has distinct phases. -/
open Finset Complex EuclideanGeometry Erdos827 RectangularCircumradii CircumradiusColour
open scoped ComplexConjugate
noncomputable section
namespace PhaseChord
open Classical

theorem phase_ne_zero (X : Finset Plane) (a : Plane) : phase X a≠0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ hx=>direction_ne (Finset.mem_erase.mp hx).1.symm)

theorem one_phase_ne {X : Finset Plane} (hg : InGeneralPosition (X:Set Plane)) {a b c : Plane}
    (ha : a∈X) (hb : b∈X) (hc : c∈X) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (pairs : FullyPaired (((X.erase a).erase b).erase c) a b) :
    phase X a≠phase X b := by
  intro eq
  have p:=except_one hg ha hb hc ab ac bc pairs
  rw [eq] at p
  exact hg.1 ha hb hc ab bc ac ((ChordDirections.collinear_iff_equal_edges ac bc).mpr
    (mul_left_cancel₀ (phase_ne_zero X b) p).symm)

private theorem circle_rule {a x o : ℂ} (ne : a≠x) (same : ‖a-o‖=‖x-o‖) :
    ChordDirections.edge a x * conj (x-o) = -(a-o) := by
  have normeq : (a-o)*conj (a-o)=(x-o)*conj (x-o) := by
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,same]
  have den : conj (a-x)≠0 := by
    simpa only [map_zero] using (starRingEnd ℂ).injective.ne (sub_ne_zero.mpr ne)
  unfold ChordDirections.edge
  field_simp
  rw [map_sub,map_sub] at normeq
  simp only [map_sub]
  linear_combination normeq

theorem radius_of_product {X : Finset Plane} (hg : InGeneralPosition (X:Set Plane))
    {a b c d : Plane} (ha : a∈X) (hb : b∈X) (hc : c∈X) (hd : d∈X)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d)
    (pair : direction a c*direction a d=direction b c*direction b d) :
    radiusAt a b c=radiusAt a b d := by
  obtain ⟨o,ho⟩:=on_rad hg (T:=insert c {a,b}) (by simp [insert_subset_iff,ha,hb,hc])
    (by simp [ac.symm,bc.symm,ab])
  obtain ⟨v,hv⟩:=on_rad hg (T:=insert d {a,b}) (by simp [insert_subset_iff,ha,hb,hd])
    (by simp [ad.symm,bd.symm,ab])
  have data {z x y : Plane} (ne : z≠x) (same : dist z y=dist x y) :
      direction z x * conj (toComplex x-toComplex y) = -(toComplex z-toComplex y) := by
    apply circle_rule (toComplex.injective.ne ne)
    simpa only [←dist_eq_norm,toComplex.isometry.dist_eq] using same
  have ca:=data ac ((ho a (by simp)).trans (ho c (by simp)).symm)
  have cb:=data bc ((ho b (by simp)).trans (ho c (by simp)).symm)
  have da:=data ad ((hv a (by simp)).trans (hv d (by simp)).symm)
  have db:=data bd ((hv b (by simp)).trans (hv d (by simp)).symm)
  have eq : (toComplex a-toComplex o)*(toComplex a-toComplex v)=
      (toComplex b-toComplex o)*(toComplex b-toComplex v) := by
    calc _ = (direction a c*conj (toComplex c-toComplex o))*
          (direction a d*conj (toComplex d-toComplex v)) := by rw [ca,da];ring
         _ = (direction b c*conj (toComplex c-toComplex o))*
          (direction b d*conj (toComplex d-toComplex v)) := by
            linear_combination conj (toComplex c-toComplex o)*conj (toComplex d-toComplex v)*pair
         _ = _ := by rw [cb,db];ring
  have e : (toComplex a-toComplex b)*(toComplex a+toComplex b-toComplex o-toComplex v)=0 := by
    linear_combination eq
  have z:=(mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (toComplex.injective.ne ab))
  have flip : toComplex a-toComplex o= -(toComplex b-toComplex v) := by linear_combination z
  change rad (insert c {a,b})=rad (insert d {a,b})
  rw [←ho a (by simp),←hv b (by simp),←toComplex.isometry.dist_eq,←toComplex.isometry.dist_eq]
  rw [dist_eq_norm,dist_eq_norm,flip,norm_neg]

theorem two_remaining_match {X : Finset Plane} (hg : InGeneralPosition (X:Set Plane))
    {a b c d : Plane} (ha : a∈X) (hb : b∈X) (hc : c∈X) (hd : d∈X)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d)
    (same : phase X a=phase X b)
    (pairs : FullyPaired ((((X.erase a).erase b).erase c).erase d) a b) :
    radiusAt a b c=radiusAt a b d := by
  let S := ((X.erase a).erase b).erase c
  have hS : S⊆(X.erase a).erase b := Finset.erase_subset ..
  have pd := PhaseChord.direction_product hg ha hb ab ((Finset.erase_subset d S).trans hS) pairs
  have ha' : a∈X.erase b := mem_erase.mpr ⟨ab,ha⟩
  have hb' : b∈X.erase a := mem_erase.mpr ⟨ab.symm,hb⟩
  have hc' : c∈(X.erase a).erase b := mem_erase.mpr ⟨bc.symm,mem_erase.mpr ⟨ac.symm,hc⟩⟩
  have hd' : d∈S := mem_erase.mpr ⟨cd.symm,mem_erase.mpr ⟨bd.symm,mem_erase.mpr ⟨ad.symm,hd⟩⟩⟩
  unfold phase at same
  rw [←prod_erase_mul _ (direction a) hb',←prod_erase_mul _ (direction b) ha',
    show (X.erase b).erase a=(X.erase a).erase b by ext z; simp [and_left_comm],
    direction_symm a b] at same
  have eq:=mul_right_cancel₀ (direction_ne ab.symm) same
  rw [←prod_erase_mul _ (direction a) hc',←prod_erase_mul _ (direction b) hc'] at eq
  change (∏x∈S,direction a x)*direction a c=(∏x∈S,direction b x)*direction b c at eq
  rw [←prod_erase_mul _ (direction a) hd',←prod_erase_mul _ (direction b) hd',pd,mul_assoc,mul_assoc] at eq
  have nz : ∏x∈S.erase d,direction b x ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun x hx=>direction_ne (mem_erase.mp (hS (mem_erase.mp hx).2)).1.symm)
  apply radius_of_product hg ha hb hc hd ab ac ad bc bd
  simpa only [mul_comm] using mul_left_cancel₀ nz eq

end PhaseChord
#print axioms PhaseChord.one_phase_ne
#print axioms PhaseChord.radius_of_product
#print axioms PhaseChord.two_remaining_match
