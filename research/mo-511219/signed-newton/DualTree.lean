import DualGraph

/-! Root the dual tree at the triangle touching the outer side (0,n−1).
Every other triangle has one unique enclosing parent across its outer side. -/
open Classical Finset OMA.S_mo_511219 EarDistance AssocCuts AssocFar
namespace AssocDual
variable {n : ℕ}

structure Root (T : Tri n) where
  face : Face T
  left_zero : face.1.1.val=0
  right_last : face.1.2.2.val+1=n

theorem root_exists (hn : 3≤n) (T : Tri n) : Nonempty (Root T) := by
  let : NeZero n:=⟨by omega⟩
  obtain ⟨t,ht⟩:=AssocEnum.tip_exists hn T
  let z : Fin n := ⟨n-1,by omega⟩
  have last : z.val+1=n:=by dsimp [z];omega
  have a : (0 : Fin n)<t:=by have:=ht.1;change 0<t.val;omega
  have b : t<z:=by have:=ht.2.1;change t.val<z.val;omega
  have al : present T (0,t):=by
    intro legal
    rcases ht.2.2.1 with eq|mem
    · have :=legal.1
      change 0+2≤t.val at this
      omega
    · exact mem
  have ar : present T (t,z):=by
    intro legal
    rcases AssocEnum.tip_right ht last with eq|mem
    · have :=legal.1
      change t.val+2≤z.val at this
      omega
    · exact mem
  exact ⟨⟨⟨(0,t,z),a,b,al,ar,fun legal=>(legal.2 ⟨rfl,last⟩).elim⟩,rfl,last⟩⟩

namespace Root
variable {T : Tri n} (R : Root T)

theorem not_internal : base R.face∉T.val := fun mem=>
  (T.prop.1 _ mem).2 ⟨R.left_zero,R.right_last⟩

theorem internal {F : Face T} (hn : F≠R.face) : base F∈T.val := by
  apply F.prop.2.2.2.2
  constructor
  · have a:=F.prop.1
    have b:=F.prop.2.1
    change F.1.1.val+2≤F.1.2.2.val
    change F.1.1.val<F.1.2.1.val at a
    change F.1.2.1.val<F.1.2.2.val at b
    omega
  · rintro ⟨l,r⟩
    apply hn
    apply base_injective T
    exact Prod.ext (Fin.ext (l.trans R.left_zero.symm)) (Fin.ext (by
      change F.1.2.2.val+1=n at r
      have:=R.right_last
      change F.1.2.2.val=R.face.1.2.2.val
      omega))

theorem root_connected (F : Face T) : (graph T).Reachable R.face F := by
  generalize h : n-width F=k
  induction k using Nat.strong_induction_on generalizing F with
  | h k ih =>
    by_cases eq : F=R.face
    · rw [eq]
    · let e : T.val:=⟨base F,R.internal eq⟩
      have inn : inside T e=F:=base_injective T (flanks T e).inner_base
      have w:=(flanks T e).wider
      change width (inside T e)<width (outside T e) at w
      rw [inn] at w
      have bounded (G : Face T) : width G<n := by
        have:=G.1.2.2.isLt
        unfold width;omega
      have smaller : n-width (outside T e)<k:=by have:=bounded (outside T e);omega
      have reach:=ih _ smaller (outside T e) rfl
      exact reach.trans ((inn ▸ (linked e)).symm.reachable)

noncomputable def faceOf : Option ↥T.val → Face T
  | none =>R.face
  | some e=>inside T e

theorem face_bijective : Function.Bijective R.faceOf := by
  constructor
  · rintro (_|a) (_|b) eq
    · rfl
    · have h : base R.face=b.val:=(congrArg base eq).trans (flanks T b).inner_base
      exact (R.not_internal (h ▸ b.prop)).elim
    · have h : base R.face=a.val:=(congrArg base eq.symm).trans (flanks T a).inner_base
      exact (R.not_internal (h ▸ a.prop)).elim
    · congr 1
      exact Subtype.ext ((flanks T a).inner_base.symm.trans ((congrArg base eq).trans (flanks T b).inner_base))
  · intro F
    by_cases eq : F=R.face
    · exact ⟨none,eq.symm⟩
    · let e : T.val:=⟨base F,R.internal eq⟩
      exact ⟨some e,base_injective T (flanks T e).inner_base⟩
end Root

theorem isTree (hn : 3≤n) (T : Tri n) : (graph T).IsTree := by
  let R:=Classical.choice (root_exists hn T)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · have : Nonempty (Face T):=⟨R.face⟩
    exact ⟨fun F G=>(R.root_connected F).symm.trans (R.root_connected G)⟩
  · have fc:=Nat.card_congr (Equiv.ofBijective _ R.face_bijective)
    rw [←Nat.card_congr (edgeEquiv T),←fc]
    simp only [Nat.card_eq_fintype_card,Fintype.card_option]

#print axioms isTree
end AssocDual
