import PolymerGeometry

open Classical Finset OMA.S_mo_511219 AssocFar AssocCuts PolygonShell
namespace PolygonPolymer

def componentOf {n} (T : Tri n) (S : Finset (Diag n)) (x : Diag n) (C : Finset (Diag n)) : Prop :=
  C⊆S ∧ x∈C ∧ linked T C ∧ separated T C (S\C)

private theorem smaller_side {n} {T : Tri n} {S C L R : Finset (Diag n)}
    (out : separated T C (S\C)) (split : L∪R=C) (off : separated T L R) :
    separated T L (S\L) := by
  intro a ha b hb
  obtain ⟨bs,bl⟩:=mem_sdiff.mp hb
  have ac : a∈C := split ▸ mem_union_left R ha
  by_cases bc : b∈C
  · have br : b∈R := (mem_union.mp (split.symm ▸ bc)).resolve_left bl
    exact off _ ha _ br
  · exact out _ ac _ (mem_sdiff.mpr ⟨bs,bc⟩)

theorem component_exists {n} (T : Tri n) (S : Finset (Diag n)) {x} (hx : x∈S) :
    ∃C,componentOf T S x C := by
  classical
  let F:=S.powerset.filter (fun C=>x∈C ∧ separated T C (S\C))
  have spec (C) : C∈F ↔ C⊆S ∧ x∈C ∧ separated T C (S\C) := by simp [F]
  have full : S∈F := (spec _).mpr ⟨Subset.rfl,hx,fun _ _ _ h=>by simp at h⟩
  obtain ⟨C,hc,minimal⟩:=F.exists_min_image card ⟨S,full⟩
  obtain ⟨cs,xc,out⟩:=(spec _).mp hc
  refine ⟨C,cs,xc,⟨⟨x,xc⟩,?_⟩,out⟩
  intro L R eq dis ln rn
  by_contra! clear
  have off : separated T L R := clear
  have sizes:=card_union_of_disjoint dis
  rw [eq] at sizes
  have lpos:=card_pos.mpr ln
  have rpos:=card_pos.mpr rn
  rcases mem_union.mp (eq.symm ▸ xc) with xl|xr
  · have valid := (spec L).mpr ⟨subset_union_left.trans (eq.symm ▸ cs),xl,smaller_side out eq off⟩
    have le:=minimal L valid
    omega
  · have off' : separated T R L := fun a ha b hb c=>off b hb a ha c.symm
    have valid := (spec R).mpr ⟨subset_union_right.trans (eq.symm ▸ cs),xr,
      smaller_side out ((union_comm R L).trans eq) off'⟩
    have le:=minimal R valid
    omega

theorem component_contains {n} {T : Tri n} {S C K : Finset (Diag n)} {x}
    (c : componentOf T S x C) (sub : K⊆S) (xk : x∈K) (con : linked T K) : K⊆C := by
  classical
  intro b bk
  by_contra bn
  let L:=K∩C
  let R:=K\C
  have eq : L∪R=K := by ext v;simp [L,R];tauto
  have dis : Disjoint L R := disjoint_left.mpr (fun _ h h'=> (mem_sdiff.mp h').2 (mem_inter.mp h).2)
  obtain ⟨p,hp,q,hq,cross⟩:=con.2 L R eq dis ⟨x,mem_inter.mpr ⟨xk,c.2.1⟩⟩ ⟨b,mem_sdiff.mpr ⟨bk,bn⟩⟩
  exact c.2.2.2 p (mem_inter.mp hp).2 q (mem_sdiff.mpr ⟨sub (mem_sdiff.mp hq).1,(mem_sdiff.mp hq).2⟩) cross

theorem component_unique {n} {T : Tri n} {S C D : Finset (Diag n)} {x}
    (c : componentOf T S x C) (d : componentOf T S x D) : C=D :=
  Subset.antisymm (component_contains d c.1 c.2.1 c.2.2.1) (component_contains c d.1 d.2.1 d.2.2.1)

noncomputable def closedN {n} (T : Tri n) (C : Finset (Diag n)) : Finset (Diag n) := by
  classical
  exact C ∪ T.val.filter (fun y => ∃c∈C, Crosses (replacement T c) (replacement T y))

theorem remainder_subset {n} {T : Tri n} {S U C : Finset (Diag n)} {x}
    (c : componentOf T S x C) (sub : S⊆U) : S\C⊆U\closedN T C := by
  intro y hy
  obtain ⟨ys,yc⟩:=mem_sdiff.mp hy
  refine mem_sdiff.mpr ⟨sub ys,?_⟩
  intro yn
  rcases mem_union.mp yn with hit|near
  · exact yc hit
  · obtain ⟨a,ac,z⟩:=(mem_filter.mp near).2
    exact c.2.2.2 _ ac _ hy z

theorem component_union {n} {T : Tri n} {C B U : Finset (Diag n)} {x}
    (sub : U⊆T.val) (xc : x∈C) (con : linked T C) (rem : B⊆U\closedN T C) :
    componentOf T (C∪B) x C ∧ (C∪B)\C=B := by
  classical
  have off : ∀b∈B,b∉closedN T C := fun b hb=>(mem_sdiff.mp (rem hb)).2
  have dis : Disjoint C B:= disjoint_left.mpr (fun a ac ab=>off a ab (mem_union_left _ ac))
  have eq : (C∪B)\C=B := by
    ext b
    constructor
    · intro h
      exact (mem_union.mp (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2
    · intro hb
      exact mem_sdiff.mpr ⟨mem_union_right _ hb,fun hc=>disjoint_left.mp dis hc hb⟩
  refine ⟨⟨subset_union_left,xc,con,?_⟩,eq⟩
  rw [eq]
  intro a ha b hb cross
  exact off b hb (mem_union_right _ (mem_filter.mpr ⟨sub (mem_sdiff.mp (rem hb)).1,a,ha,cross⟩))

end PolygonPolymer
#print axioms PolygonPolymer.component_exists
#print axioms PolygonPolymer.component_unique
