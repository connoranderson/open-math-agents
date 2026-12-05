import DualFlanks

/-! The geometric dual graph and its canonical edge labeling by the old diagonals. -/
open Classical Finset OMA.S_mo_511219 EarDistance AssocCuts AssocFar
namespace AssocDual
variable {n : ℕ}

def graph (T : Tri n) : SimpleGraph (Face T) where
  Adj F G := F≠G ∧ ∃e : T.val,e.val∈sides F ∧ e.val∈sides G
  symm := ⟨fun _ _ h=>⟨h.1.symm,by obtain ⟨e,ef,eg⟩:=h.2;exact ⟨e,eg,ef⟩⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

theorem inside_ne {T : Tri n} (e : T.val) : inside T e≠outside T e :=
  fun eq=>(flanks T e).wider.ne (congrArg width eq)

theorem linked {T : Tri n} (e : T.val) : (graph T).Adj (inside T e) (outside T e) :=
  ⟨inside_ne e,e,(incident_iff e _).mpr (Or.inl rfl),(flanks T e).outer_side⟩

noncomputable def chordEdge (T : Tri n) (e : T.val) : (graph T).edgeSet :=
  ⟨s(inside T e,outside T e),(graph T).mem_edgeSet.mpr (linked e)⟩

theorem chord_mem {T : Tri n} (F : Face T) (e : T.val) :
    F∈(chordEdge T e).val ↔ e.val∈sides F := Sym2.mem_iff.trans (incident_iff e F).symm

theorem edge_bijective (T : Tri n) : Function.Bijective (chordEdge T) := by
  constructor
  · intro e f eq
    have h : s(inside T e,outside T e)=s(inside T f,outside T f):=congrArg Subtype.val eq
    rcases Sym2.eq_iff.mp h with q|q
    · exact Subtype.ext ((flanks T e).inner_base.symm.trans ((congrArg base q.1).trans (flanks T f).inner_base))
    · have l : inside T e=outside T f:=q.1
      have r : outside T e=inside T f:=q.2
      have w := (flanks T e).wider
      change width (inside T e)<width (outside T e) at w
      rw [l,r] at w
      exact (w.not_gt (flanks T f).wider).elim
  · rintro ⟨s,h⟩
    induction s using Sym2.ind with
    | h F G =>
      obtain ⟨ne,e,ef,eg⟩:=((graph T).mem_edgeSet.mp h)
      exact ⟨e,Subtype.ext ((Sym2.mem_and_mem_iff ne).mp ⟨(chord_mem _ _).mpr ef,(chord_mem _ _).mpr eg⟩)⟩

noncomputable def edgeEquiv (T : Tri n) : ↥T.val ≃ (graph T).edgeSet :=
  Equiv.ofBijective _ (edge_bijective T)

theorem edges_meet_iff {T : Tri n} {e f : T.val} (ne : e≠f) :
    {e.val,f.val}∈conflictPairs T ↔ ∃F : Face T,F∈(edgeEquiv T e).val ∧ F∈(edgeEquiv T f).val := by
  rw [pair_conflict_iff e.prop f.prop (fun eq=>ne (Subtype.ext eq)),conflict_iff_shared ne]
  change _ ↔ ∃F : Face T,F∈(chordEdge T e).val ∧ F∈(chordEdge T f).val
  simp only [chord_mem]

theorem subcubic (T : Tri n) (F : Face T) : (graph T).degree F≤3 := by
  classical
  let edge (x : (graph T).incidenceSet F) : (graph T).edgeSet := ⟨x.val,x.prop.1⟩
  let diag (x : (graph T).incidenceSet F) := (edgeEquiv T).symm (edge x)
  have get (x : (graph T).incidenceSet F) : (diag x).val∈sides F := by
    apply (chord_mem _ _).mp
    change F∈((edgeEquiv T) ((edgeEquiv T).symm (edge x))).val
    rw [Equiv.apply_symm_apply]
    exact x.prop.2
  let pick (x : (graph T).incidenceSet F) : ↥(sides F):=⟨(diag x).val,get x⟩
  have inj : Function.Injective pick := by
    intro x y eq
    have h : diag x=diag y:=Subtype.ext (congrArg (fun v : ↥(sides F)=>v.val) eq)
    have d:edge x=edge y:=(edgeEquiv T).symm.injective h
    exact Subtype.ext (congrArg (fun v : (graph T).edgeSet=>v.val) d)
  rw [←(graph T).card_incidenceSet_eq_degree]
  exact (Fintype.card_le_of_injective pick inj).trans (by rw [Fintype.card_coe];unfold sides;exact card_le_three)

#print axioms edgeEquiv
#print axioms edges_meet_iff
#print axioms subcubic
end AssocDual
