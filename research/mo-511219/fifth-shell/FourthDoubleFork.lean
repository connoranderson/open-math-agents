import FourthBranchCenters

open Classical Finset SimpleGraph OMA.S_mo_511219 AssocThird.Tree
namespace AssocDual

noncomputable def parentStar {n : ℕ} (T : Tri n) (v : Face T) : Finset (graph T).edgeSet :=
  if h : base v ∈ T.val then incident (graph T) v ∪ incident (graph T) (outside T ⟨base v,h⟩) else ∅

theorem parentStar_inside {n : ℕ} (T : Tri n) (d : T.val) : parentStar T (inside T d) =
    incident (graph T) (inside T d) ∪ incident (graph T) (outside T d) := by
  have eq := (flanks T d).inner_base
  unfold parentStar
  rw [dif_pos (eq ▸ d.prop)]
  have labels : (⟨base (inside T d), eq ▸ d.prop⟩ : T.val) = d := Subtype.ext eq
  rw [labels]

theorem double_forks_bound {n : ℕ} (hn : 3 ≤ n) (T : Tri n) :
    (treeClass (graph T) 5 6).card ≤ branchCount (graph T) := by
  classical
  let G := graph T
  let branches := univ.filter (fun v => G.degree v=3)
  have sub : treeClass G 5 6 ⊆ branches.image (parentStar T) := by
    intro S hs
    obtain ⟨mem,linked,ct⟩ := mem_filter.mp hs
    have sz := (mem_powersetCard.mp mem).2
    have counts := contacts_centers hn T S linked
    change (meetingPairs G S).card = 6 at ct
    rw [ct,sz] at counts
    change 6 = 5 - 1 + (centers G S).card at counts
    obtain ⟨v,vc,w,wc,vw⟩ := one_lt_card.mp (show 1 < (centers G S).card by omega)
    obtain ⟨dv,vs⟩ := (mem_filter.mp vc).2
    obtain ⟨dw,ws⟩ := (mem_filter.mp wc).2
    let A := incident G v
    let B := incident G w
    have un : A ∪ B ⊆ S := union_subset vs ws
    have av : A.card=3 := (incident_card G v).trans dv
    have bv : B.card=3 := (incident_card G w).trans dw
    have small : (A ∩ B).card ≤ 1 := by
      apply card_le_one.mpr
      intro e he f hf
      obtain ⟨ev,ew⟩ := mem_inter.mp he
      obtain ⟨fv,fw⟩ := mem_inter.mp hf
      exact Subtype.ext (Sym2.eq_of_ne_mem vw ((mem_incident ..).mp ev) ((mem_incident ..).mp ew)
        ((mem_incident ..).mp fv) ((mem_incident ..).mp fw))
    have add := card_union_add_card_inter A B
    have bound := card_le_card un
    have eq : A ∪ B = S := eq_of_subset_of_card_le un (by omega)
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
    obtain ⟨ed,ef⟩ := mem_inter.mp he
    obtain ⟨d,hd⟩ := (edgeEquiv T).surjective e
    have co : v = inside T d ∨ v = outside T d := by
      apply Sym2.mem_iff.mp
      exact (hd.symm ▸ (mem_incident G v e).mp ed : v ∈ ((edgeEquiv T) d).val)
    have co' : w = inside T d ∨ w = outside T d := by
      apply Sym2.mem_iff.mp
      exact (hd.symm ▸ (mem_incident G w e).mp ef : w ∈ ((edgeEquiv T) d).val)
    rcases co with h|h <;> rcases co' with g|g
    · exact (vw (h.trans g.symm)).elim
    · refine mem_image.mpr ⟨inside T d, mem_filter.mpr ⟨mem_univ _,h ▸ dv⟩,?_⟩
      rw [parentStar_inside,←h,←g]; exact eq
    · refine mem_image.mpr ⟨inside T d, mem_filter.mpr ⟨mem_univ _,g ▸ dw⟩,?_⟩
      rw [parentStar_inside,←g,←h,union_comm]; exact eq
    · exact (vw (h.trans g.symm)).elim
  exact (card_le_card sub).trans card_image_le

end AssocDual
namespace PolygonShell.Fifth
theorem double_forks_le {n : ℕ} (hn : 3 ≤ n) (T : Tri n) : connectedClass T 5 6 ≤ tripleClass T 3 := by
  rw [AssocDual.class_eq, AssocDual.native_stars hn]
  exact AssocDual.double_forks_bound hn T
end PolygonShell.Fifth

#print axioms PolygonShell.Fifth.double_forks_le
