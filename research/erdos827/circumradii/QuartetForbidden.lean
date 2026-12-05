import QuartetGeometry
import QuartetFibers
import SignBoundary

/-! Forbidden quartets of signed hyperbola parameters use only singleton fibers.
A triple determines the missing square by its reciprocal product. -/
open Classical Finset MagnitudeCounting RectangularCircumradii EuclideanGeometry Erdos827
namespace HyperbolaQuartets

noncomputable def excluded (T : Finset ℝ) := (sel square T 4).filter (fun Q=>weight Q=1)

theorem square_cap (T : Finset ℝ) : FiberCap square T := by
  classical
  intro u
  by_cases some : (fiber square T u).Nonempty
  · obtain ⟨a,ha⟩:=some
    apply (card_le_card (t:={a,-a}) _).trans (card_le_two ..)
    intro b hb
    have e := sq_eq_sq_iff_eq_or_eq_neg.mp ((mem_filter.mp hb).2.trans (mem_filter.mp ha).2.symm)
    simpa using e
  · change (fiber square T u).card≤2
    rw [not_nonempty_iff_eq_empty.mp some];decide

theorem excluded_singles {T : Finset ℝ} (nz : ∀t∈T,t≠0)
    (gp : NoFourConcyclic (T.image point : Set Plane)) : excluded T ⊆ (singles square T).powersetCard 4 := by
  classical
  intro Q hQ
  obtain ⟨hq,unit⟩:=mem_filter.mp hQ
  obtain ⟨sub,size,inj⟩:=mem_sel.mp hq
  refine mem_powersetCard.mpr ⟨?_,size⟩
  intro a ha
  obtain ⟨b,c,d,bc,bd,cd,tri⟩:=card_eq_three.mp
    (show (Q.erase a).card=3 by rw [card_erase_of_mem ha,size])
  have all : insert a {b,c,d}=Q := tri ▸ insert_erase ha
  have out : a∉({b,c,d} : Finset ℝ):=tri ▸ notMem_erase a Q
  simp only [mem_insert,mem_singleton,not_or] at out
  have mb : b∈Q:=all ▸ (by simp)
  have mc : c∈Q:=all ▸ (by simp)
  have md : d∈Q:=all ▸ (by simp)
  have dis {x y : ℝ} (hx : x∈Q) (hy : y∈Q) (ne : x≠y) : x^2≠y^2:=fun e=>ne (inj hx hy e)
  have ab:=dis ha mb out.1
  have ac:=dis ha mc out.2.1
  have ad:=dis ha md out.2.2
  have bcs:=dis mb mc bc
  have bds:=dis mb md bd
  have cds:=dis mc md cd
  have pos:=ConicSigns.exclude_one nz gp (sub ha) (sub mb) (sub mc) (sub md) ab ac ad bcs bds cds
  rw [←all,weight_four out.1 out.2.1 out.2.2 bc bd cd] at unit
  have sign : a*b*c*d= -1:=(sq_eq_sq_iff_eq_or_eq_neg.mp (unit.trans (one_pow 2).symm)).resolve_left pos
  have absent : -a∉T:=fun na=>ConicSigns.exclude_one nz gp na (sub mb) (sub mc) (sub md)
    (by simpa using ab) (by simpa using ac) (by simpa using ad) bcs bds cds (by linear_combination -sign)
  refine mem_filter.mpr ⟨sub ha,?_⟩
  have f : fiber square T (square a)={a} := by
    ext v
    simp only [fiber,mem_filter,square,sq_eq_sq_iff_eq_or_eq_neg,mem_singleton]
    exact ⟨fun ⟨hv,e⟩=>e.resolve_right (fun h=>absent (h ▸ hv)),fun e=>⟨e ▸ sub ha,Or.inl e⟩⟩
  rw [f,card_singleton]

private theorem complete_triple {K Q : Finset ℝ} (k3 : K.card=3) (q4 : Q.card=4) (sub : K⊆Q) :
    ∃ a,a∉K ∧ Q=insert a K := by
  have loss:=card_sdiff_add_card_eq_card sub
  obtain ⟨a,h⟩:=card_eq_one.mp (show (Q\K).card=1 by omega)
  have out:=(mem_sdiff.mp (h ▸ mem_singleton_self a)).2
  have total:=sdiff_union_of_subset sub
  rw [h,singleton_union] at total
  exact ⟨a,out,total.symm⟩

theorem excluded_packing {T : Finset ℝ} (nz : ∀t∈T,t≠0)
    (gp : NoFourConcyclic (T.image point : Set Plane)) :
    ∀ Q∈excluded T,∀ Q'∈excluded T,∀ U : Finset ℝ,U.card=3 → U⊆Q → U⊆Q' → Q=Q' := by
  classical
  intro Q h Q' h' U size sub sub'
  obtain ⟨hi,u⟩:=mem_filter.mp h
  obtain ⟨hi',u'⟩:=mem_filter.mp h'
  obtain ⟨a,na,rfl⟩:=complete_triple size (mem_sel.mp hi).2.1 sub
  obtain ⟨b,nb,rfl⟩:=complete_triple size (mem_sel.mp hi').2.1 sub'
  have as:=(mem_powersetCard.mp (excluded_singles nz gp h)).1 (mem_insert_self ..)
  have bs:=(mem_powersetCard.mp (excluded_singles nz gp h')).1 (mem_insert_self ..)
  rw [weight,prod_insert na] at u
  rw [weight,prod_insert nb] at u'
  have w : (∏t∈U,square t)≠0:=by intro e;rw [e,mul_zero] at u;norm_num at u
  rw [singles_inj square T as bs (mul_right_cancel₀ w (u.trans u'.symm))]

#print axioms excluded_packing
end HyperbolaQuartets
