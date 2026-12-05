import GeometryBridge
import RadiusAPI

/-! A nearly full pair of representatives for each squared parameter makes
a unit product of four distinct squared parameters incompatible with general position. -/
open Classical Finset Erdos827 RectangularCircumradii EuclideanGeometry
namespace ConicSigns
noncomputable def squares (T : Finset ℝ) := T.image (fun x => x^2)

private theorem cap (T : Finset ℝ) (u : ℝ) : (T.filter (fun x => x^2=u)).card≤2 := by
  classical
  by_cases h : (T.filter (fun x => x^2=u)).Nonempty
  · obtain ⟨v,hv⟩ := h
    apply (card_le_card (t:={v,-v}) _).trans (card_le_two ..)
    intro z hz
    have e := (sq_eq_sq_iff_eq_or_eq_neg).mp ((mem_filter.mp hz).2.trans (mem_filter.mp hv).2.symm)
    simpa using e
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem card_squares (T : Finset ℝ) : T.card≤2*(squares T).card :=
  card_le_mul_card_image T 2 (fun u _ => cap T u)

theorem two_signs {T : Finset ℝ} (size : 19≤T.card) (few : (squares T).card≤10)
    {a b : ℝ} (ha : a∈T) (hb : b∈T) (hd : a^2≠b^2) : -a∈T ∨ -b∈T := by
  classical
  by_contra! h
  let W := squares T
  let f (u : ℝ) := (T.filter (fun z => z^2=u)).card
  have single {z : ℝ} (hz : -z∉T) : f (z^2)≤1 := by
    apply (card_le_card (t:={z}) _).trans (by simp)
    intro x hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mem_filter.mp hx).2 with same|neg
    · exact mem_singleton.mpr same
    · exact (hz (neg ▸ (mem_filter.mp hx).1)).elim
  have aw : a^2∈W := mem_image_of_mem _ ha
  have bw : b^2∈W.erase (a^2) := mem_erase.mpr ⟨hd.symm,mem_image_of_mem _ hb⟩
  let V := (W.erase (a^2)).erase (b^2)
  have cardV : V.card≤8 := by dsimp [V];rw [card_erase_of_mem bw,card_erase_of_mem aw];change (squares T).card-1-1≤8;omega
  have bounded : (∑ u∈V, f u)≤V.card*2 := by
    simpa [f] using (sum_le_sum (s:=V) (fun u _ => cap T u))
  have total : T.card=∑u∈W,f u :=
    card_eq_sum_card_fiberwise (f:=fun z : ℝ => z^2) (fun _ hx => mem_image_of_mem _ hx)
  rw [← sum_erase_add _ _ aw, ← sum_erase_add _ _ bw] at total
  change T.card = (∑u∈V,f u)+f (b^2)+f (a^2) at total
  have f1 := single h.1
  have f2 := single h.2
  omega

private theorem four_cospherical (a b c d : ℝ) (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0)
    (one : a*b*c*d=1) : Cospherical ({point a,point b,point c,point d} : Set Plane) := by
  let o := center a b c
  have hd' : d=(a*b*c)⁻¹ := by field_simp;linear_combination one
  have ea : dist (point a) o^2=radiusSq a b c := sub_eq_zero.mp (by simpa [o] using circle_power ha hb hc ha)
  have eb : dist (point b) o^2=radiusSq a b c := sub_eq_zero.mp (by simpa [o] using circle_power ha hb hc hb)
  have ec : dist (point c) o^2=radiusSq a b c := sub_eq_zero.mp (by simpa [o] using circle_power ha hb hc hc)
  have ed : dist (point d) o^2=radiusSq a b c := sub_eq_zero.mp (by simpa [o,hd'] using circle_power ha hb hc hd)
  refine ⟨o,dist (point a) o,?_⟩
  intro p hp
  rcases hp with rfl|rfl|rfl|h
  · rfl
  · nlinarith [(show 0 ≤ dist (point a) o from dist_nonneg),(show 0 ≤ dist (point b) o from dist_nonneg)]
  · nlinarith [(show 0 ≤ dist (point a) o from dist_nonneg),(show 0 ≤ dist (point c) o from dist_nonneg)]
  · obtain rfl := Set.mem_singleton_iff.mp h
    nlinarith [(show 0 ≤ dist (point a) o from dist_nonneg),(show 0 ≤ dist (point d) o from dist_nonneg)]

theorem exclude_one {T : Finset ℝ} (nz : ∀ t∈T,t≠0) (gp : NoFourConcyclic (T.image point : Set Plane))
    {a b c d : ℝ} (ma : a∈T) (mb : b∈T) (mc : c∈T) (md : d∈T)
    (ab : a^2≠b^2) (ac : a^2≠c^2) (ad : a^2≠d^2) (bc : b^2≠c^2) (bd : b^2≠d^2) (cd : c^2≠d^2) :
    a*b*c*d≠1 := by
  classical
  intro one
  let Q : Finset Plane := {point a,point b,point c,point d}
  have nin {x y : ℝ} (h : x^2≠y^2) : point x≠point y := fun he =>
    h (congrArg (fun (p : Plane) => (p 0)^2) he)
  have h4 : Q.card=4 := by simp [Q,nin ab,nin ac,nin ad,nin bc,nin bd,nin cd]
  apply gp (Q : Set Plane) _ (by rwa [Set.ncard_coe_finset])
  · simpa [Q] using four_cospherical a b c d (nz _ ma) (nz _ mb) (nz _ mc) (nz _ md) one
  · intro p hp
    change p∈Q at hp
    simp only [Q,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> apply mem_image_of_mem <;> assumption

theorem no_unit_boundary {T : Finset ℝ} (nz : ∀ t∈T,t≠0) (gp : NoFourConcyclic (T.image point : Set Plane))
    (size : 19≤T.card) (few : (squares T).card≤10) {A B C D : ℝ}
    (ma : A∈squares T) (mb : B∈squares T) (mc : C∈squares T) (md : D∈squares T)
    (ab : A≠B) (ac : A≠C) (ad : A≠D) (bc : B≠C) (bd : B≠D) (cd : C≠D) :
    A*B*C*D≠1 := by
  classical
  obtain ⟨a,haT,rfl⟩:=mem_image.mp ma
  obtain ⟨b,hbT,rfl⟩:=mem_image.mp mb
  obtain ⟨c,hcT,rfl⟩:=mem_image.mp mc
  obtain ⟨d,hdT,rfl⟩:=mem_image.mp md
  intro he
  have one : (a*b*c*d)^2=1^2 := by simpa only [mul_pow,one_pow] using he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp one with plus|minus
  · exact exclude_one nz gp haT hbT hcT hdT ab ac ad bc bd cd plus
  · rcases two_signs size few haT hbT ab with ha|hb
    · exact exclude_one nz gp ha hbT hcT hdT (by simpa using ab) (by simpa using ac) (by simpa using ad)
        bc bd cd (by linear_combination -minus)
    · exact exclude_one nz gp haT hb hcT hdT (by simpa using ab) ac ad (by simpa using bc) (by simpa using bd)
        cd (by linear_combination -minus)

end ConicSigns
