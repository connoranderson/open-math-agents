import DualFaces

/-! The two different incident triangles of an internal chord and all their sides. -/
open Finset OMA.S_mo_511219 EarDistance AssocCuts AssocFar
namespace AssocDual
variable {n : ℕ} {T : Tri n}

theorem outer_unique {e : Diag n} (F G : Face T) (ef : e∈sides F) (eg : e∈sides G)
    (bf : base F≠e) (bg : base G≠e) : F=G := by
  obtain ⟨⟨a,b,c⟩,ab,bc,l,r,big⟩:=F
  obtain ⟨⟨x,y,z⟩,xy,yz,l',r',big'⟩:=G
  have n₁:=present_clear big l'
  have n₂:=present_clear big r'
  have n₃:=present_clear big big'
  have n₄:=present_clear l big'
  have n₅:=present_clear r big'
  apply Subtype.ext
  change (a,b,c)=(x,y,z)
  dsimp only at ab bc xy yz n₁ n₂ n₃ n₄ n₅
  have hF : e=(a,b) ∨ e=(b,c) := by
    simp only [sides,mem_insert,mem_singleton] at ef
    exact ef.elim Or.inl (fun h=>Or.inr (h.resolve_right (Ne.symm bf)))
  have hG : e=(x,y) ∨ e=(y,z) := by
    simp only [sides,mem_insert,mem_singleton] at eg
    exact eg.elim Or.inl (fun h=>Or.inr (h.resolve_right (Ne.symm bg)))
  rcases hF with rfl|rfl <;> rcases hG with g|g <;>
    simp only [Crosses,Fin.lt_def,Prod.mk.injEq,Fin.ext_iff] at * <;> omega

structure Flanks (T : Tri n) (e : Diag n) where
  inner : Face T
  outer : Face T
  inner_base : base inner=e
  outer_side : e∈sides outer
  outer_base : base outer≠e
  wider : width inner<width outer
  quadr : sides inner∪sides outer=insert e (quadWalls e (replacement T e))

private theorem make_left {a b c d : Fin n} (ab : a<b) (bc : b<c) (cd : c<d)
    (he : (a,c)∈T.val) (hf : replacement T (a,c)=(b,d)) : Nonempty (Flanks T (a,c)) := by
  have w : quadWalls (a,c) (replacement T (a,c))={(a,b),(b,c),(c,d),(a,d)} := by
    rw [hf,quad_formula,if_pos ab]
  have wall {s : Diag n} (h : s∈({(a,b),(b,c),(c,d),(a,d)} : Finset _)) := quad_present he (w ▸ h)
  let I : Face T:=⟨(a,b,c),ab,bc,wall (by simp),wall (by simp),fun _=>he⟩
  let O : Face T:=⟨(a,c,d),ab.trans bc,cd,fun _=>he,wall (by simp),wall (by simp)⟩
  refine ⟨⟨I,O,rfl,by simp [O,sides],?_,?_,?_⟩⟩
  · exact fun eq=>cd.ne (congrArg Prod.snd eq).symm
  · change c.val-a.val<d.val-a.val
    change a.val<b.val at ab
    change b.val<c.val at bc
    change c.val<d.val at cd
    omega
  · rw [w];ext;simp [sides,I,O];tauto

private theorem make_right {a b c d : Fin n} (ab : a<b) (bc : b<c) (cd : c<d)
    (he : (b,d)∈T.val) (hf : replacement T (b,d)=(a,c)) : Nonempty (Flanks T (b,d)) := by
  have w : quadWalls (b,d) (replacement T (b,d))={(a,b),(b,c),(c,d),(a,d)} := by
    rw [hf,quad_formula,if_neg ab.not_gt]
  have wall {s : Diag n} (h : s∈({(a,b),(b,c),(c,d),(a,d)} : Finset _)) := quad_present he (w ▸ h)
  let I : Face T:=⟨(b,c,d),bc,cd,wall (by simp),wall (by simp),fun _=>he⟩
  let O : Face T:=⟨(a,b,d),ab,bc.trans cd,wall (by simp),fun _=>he,wall (by simp)⟩
  refine ⟨⟨I,O,rfl,by simp [O,sides],?_,?_,?_⟩⟩
  · exact fun eq=>ab.ne (congrArg Prod.fst eq)
  · change d.val-b.val<d.val-a.val
    change a.val<b.val at ab
    change b.val<c.val at bc
    change c.val<d.val at cd
    omega
  · rw [w];ext;simp [sides,I,O];tauto

theorem flanks_exist {e : Diag n} (he : e∈T.val) : Nonempty (Flanks T e) := by
  obtain ⟨a,b⟩:=e
  generalize hf : replacement T (a,b)=f
  have h:=((exclusive T (a,b) he (a,b) he).2 rfl).symm
  rw [hf] at h
  obtain ⟨c,d⟩:=f
  rcases h with ⟨p,q,r⟩|⟨p,q,r⟩
  · exact make_left p q r he hf
  · exact make_right p q r he hf

noncomputable def flanks (T : Tri n) (e : T.val) := Classical.choice (flanks_exist e.prop)
noncomputable abbrev inside (T : Tri n) (e : T.val) := (flanks T e).inner
noncomputable abbrev outside (T : Tri n) (e : T.val) := (flanks T e).outer

theorem incident_iff (e : T.val) (F : Face T) :
    e.val∈sides F ↔ F=inside T e ∨ F=outside T e := by
  let p:=flanks T e
  constructor
  · intro h
    by_cases inn : base F=e.val
    · exact Or.inl (base_injective T (inn.trans p.inner_base.symm))
    · exact Or.inr (outer_unique F p.outer h p.outer_side inn p.outer_base)
  · rintro (rfl|rfl)
    · exact p.inner_base ▸ base_side p.inner
    · exact p.outer_side

theorem conflict_iff_shared {e f : T.val} (ne : e≠f) :
    Crosses (replacement T e.val) (replacement T f.val) ↔
    ∃ F : Face T,e.val∈sides F ∧ f.val∈sides F := by
  have ef : e.val≠f.val:=fun h=>ne (Subtype.ext h)
  rw [conflict_iff_wall e.prop f.prop ef]
  let p:=flanks T e
  have union : f.val∈sides p.inner ∪ sides p.outer ↔ f.val∈quadWalls e.val (replacement T e.val) := by
    rw [p.quadr,mem_insert];exact or_iff_right ef.symm
  constructor
  · intro h
    rcases mem_union.mp (union.mpr h) with inn|out
    · exact ⟨_,(incident_iff e _).mpr (Or.inl rfl),inn⟩
    · exact ⟨_,p.outer_side,out⟩
  · rintro ⟨F,he,hf⟩
    rcases (incident_iff e F).mp he with rfl|rfl
    · exact union.mp (mem_union_left _ hf)
    · exact union.mp (mem_union_right _ hf)

#print axioms conflict_iff_shared
end AssocDual
