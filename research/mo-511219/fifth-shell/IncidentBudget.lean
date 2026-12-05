import ForwardWalls
import ConflictPairs

/-! Charge a conflicting pair to a diagonal pointing clockwise around its shared vertex.
The last incident diagonal at each occupied vertex receives no charge. -/
open Finset OMA.S_mo_511219 EarDistance AssocCuts
open scoped Classical
namespace AssocFar

private abbrev Flag (n : ℕ) := Diag n × Bool

private def flags {n : ℕ} (T : Tri n) : Finset (Flag n) := T.val ×ˢ univ

private def vertex {n : ℕ} (p : Flag n) := atVertex p.1 p.2

private def rank {n : ℕ} (p : Flag n) := angularKey (vertex p) (across p.1 p.2)

private noncomputable def nextEdge {n : ℕ} (T : Tri n) (p : Flag n) :=
  forward p.1 (replacement T p.1) p.2

private noncomputable def used {n : ℕ} (T : Tri n) : Finset (Flag n) :=
  (flags T).filter (fun p => nextEdge T p ∈ T.val)

def occupiedVertices {n : ℕ} (T : Tri n) := (flags T).image vertex

private theorem occupied_mem {n : ℕ} {T : Tri n} (e : Diag n) (h : e∈T.val) (s : Bool) :
    atVertex e s∈occupiedVertices T := by
  change vertex (e,s) ∈ (flags T).image vertex
  exact mem_image_of_mem vertex (show (e,s)∈flags T from mem_product.mpr ⟨h,mem_univ s⟩)

private theorem charge_bound {n : ℕ} (T : Tri n) : (conflictPairs T).card ≤ (used T).card := by
  classical
  let pair (p : Flag n) : Finset (Diag n) := {p.1,nextEdge T p}
  have covered : conflictPairs T ⊆ (used T).image pair := by
    intro E hg
    obtain ⟨ep,a,ae,b,be,cross⟩ := mem_filter.mp hg
    obtain ⟨et,sz⟩:=mem_powersetCard.mp ep
    have ne : a≠b := by intro eq;rw [eq] at cross;simp [Crosses] at cross
    have ah:=et ae
    have bh:=et be
    have form : ({a,b}:Finset _) = E := eq_of_subset_of_card_le
      (insert_subset ae (singleton_subset_iff.mpr be)) (by rw [card_pair ne,sz])
    have ab := (conflict_iff_wall ah bh ne).mp cross
    have ba := (conflict_iff_wall bh ah ne.symm).mp cross.symm
    have ax := ((exclusive T a ah a ah).mpr rfl).symm
    have bx := ((exclusive T b bh b bh).mpr rfl).symm
    have submit (i j : Diag n) (ih : i∈T.val) (jh : j∈T.val) (ij : ({i,j}:Finset _) = E)
        (s : Bool) (eq : j = forward i (replacement T i) s) : E∈(used T).image pair := by
      refine mem_image.mpr ⟨(i,s),mem_filter.mpr ⟨mem_product.mpr ⟨ih,mem_univ _⟩,?_⟩,?_⟩
      · change forward i (replacement T i) s ∈ T.val
        exact eq ▸ jh
      · change {i,forward i (replacement T i) s} = E
        rwa [←eq]
    rcases forward_covers ax bx ab ba with f|f|f|f
    · exact submit _ _ ah bh form false f
    · exact submit _ _ ah bh form true f
    · exact submit _ _ bh ah ((Finset.pair_comm ..).trans form) false f
    · exact submit _ _ bh ah ((Finset.pair_comm ..).trans form) true f
  exact (card_le_card covered).trans card_image_le

private theorem max_flags_unused {n : ℕ} (T : Tri n) :
    (occupiedVertices T).card ≤ ((flags T)\(used T)).card := by
  classical
  have cover : occupiedVertices T ⊆ ((flags T\used T).image vertex) := by
    intro v hv
    let V := (flags T).filter (fun p => vertex p=v)
    have nonempty : V.Nonempty := by
      obtain ⟨p,hp,vp⟩:=mem_image.mp hv
      exact ⟨p,mem_filter.mpr ⟨hp,vp⟩⟩
    obtain ⟨p,hp,top⟩:=exists_max_image V rank nonempty
    obtain ⟨pf,pv⟩:=mem_filter.mp hp
    refine mem_image.mpr ⟨p,mem_sdiff.mpr ⟨pf,?_⟩,pv⟩
    intro busy
    have nt := (mem_filter.mp busy).2
    have et := (mem_product.mp pf).1
    have hit := ((exclusive T p.1 et p.1 et).mpr rfl).symm
    obtain ⟨s,vert,rise⟩:=forward_increases hit p.2
    have avail : (nextEdge T p,s)∈V :=
      mem_filter.mpr ⟨mem_product.mpr ⟨nt,mem_univ _⟩,vert.trans pv⟩
    have lim:=top _ avail
    change angularKey (atVertex (nextEdge T p) s) (across (nextEdge T p) s) ≤ rank p at lim
    change atVertex (nextEdge T p) s = vertex p at vert
    rw [vert] at lim
    exact rise.not_ge lim
  exact (card_le_card cover).trans card_image_le

theorem conflict_incidence_bound {n : ℕ} (T : Tri n) :
    (conflictPairs T).card+(occupiedVertices T).card ≤ 2*T.val.card := by
  have charge:=charge_bound T
  have free:=max_flags_unused T
  have split := card_sdiff_add_card_eq_card (filter_subset (fun p => nextEdge T p∈T.val) (flags T))
  change ((flags T)\used T).card + (used T).card = (flags T).card at split
  have size : (flags T).card=2*T.val.card := by simp [flags,Nat.mul_comm]
  omega

theorem occupied_pair_capacity {n : ℕ} (T : Tri n) : T.val.card ≤ (occupiedVertices T).card.choose 2 := by
  classical
  let ends (e : Diag n) : Finset (Fin n) := {e.1,e.2}
  have inc {e : Diag n} (he : e∈T.val) : e.1<e.2 := by
    have span:=(T.prop.1 _ he).1
    change e.1.val+2≤e.2.val at span
    omega
  have inj : Set.InjOn ends (T.val:Set _) := by
    intro e he b hb eq
    have e1 : e.1∈ends b := eq ▸ mem_insert_self e.1 {e.2}
    have e2 : e.2∈ends b := eq ▸ mem_insert_of_mem (mem_singleton_self e.2)
    have he':=inc he
    have hb':=inc hb
    simp only [ends,mem_insert,mem_singleton,Fin.ext_iff] at e1 e2
    apply Prod.ext <;> apply Fin.ext <;> omega
  have sub : T.val.image ends⊆(occupiedVertices T).powersetCard 2 := by
    intro E hE
    obtain ⟨e,he,rfl⟩:=mem_image.mp hE
    apply mem_powersetCard.mpr
    exact ⟨insert_subset (occupied_mem e he false) (singleton_subset_iff.mpr (occupied_mem e he true)),
      card_pair (inc he).ne⟩
  have bound:=card_le_card sub
  rw [card_image_of_injOn inj,card_powersetCard] at bound
  exact bound

theorem eight_conflicts_le_eleven {n : ℕ} (T : Tri n) (eight : T.val.card=8) :
    (conflictPairs T).card≤11 := by
  have used:=conflict_incidence_bound T
  have room:=occupied_pair_capacity T
  have present : 5≤(occupiedVertices T).card := by
    by_contra! small
    have cap := Nat.choose_le_choose 2 (show (occupiedVertices T).card ≤ 4 by omega)
    change _ ≤ 6 at cap
    omega
  omega

theorem eight_conflicts_le_twelve {n : ℕ} (T : Tri n) (eight : T.val.card=8) :
    (conflictPairs T).card≤12 :=
  (eight_conflicts_le_eleven T eight).trans (by decide)

theorem eleven_conflicts_le_twelve (T : Tri 11) : (conflictPairs T).card≤12 :=
  eight_conflicts_le_twelve T (AssocEnum.size_tri (by decide) T)

end AssocFar
#print axioms AssocFar.conflict_incidence_bound
#print axioms AssocFar.eight_conflicts_le_eleven
#print axioms AssocFar.eight_conflicts_le_twelve
#print axioms AssocFar.eleven_conflicts_le_twelve
