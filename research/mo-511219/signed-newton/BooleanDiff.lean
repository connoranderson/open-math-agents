import Mathlib

/-! Möbius coefficients on the Boolean lattice of subsets. -/
open Finset
namespace BooleanDiff
variable {α : Type*} [DecidableEq α]

def diff (q : Finset α→ℤ) (S : Finset α) : ℤ :=
  ∑R∈S.powerset,(-1:ℤ)^(S.card-R.card)*q R

omit [DecidableEq α] in
theorem congr_on {q v : Finset α→ℤ} {S : Finset α} (eq : ∀R⊆S,q R=v R) : diff q S=diff v S := by
  apply sum_congr rfl
  intro R h
  rw [eq R (mem_powerset.mp h)]

omit [DecidableEq α] in
@[simp] theorem empty (q : Finset α→ℤ) : diff q ∅=q ∅ := by simp [diff]

theorem insert_diff (q : Finset α→ℤ) (S : Finset α) (a : α) (fresh : a∉S) :
    diff q (insert a S)=diff (fun X=>q (insert a X)) S-diff q S := by
  rw [diff,card_insert_of_notMem fresh,sum_powerset_insert fresh]
  have neg : ∑R∈S.powerset,(-1:ℤ)^(S.card+1-R.card)*q R= -diff q S := by
    rw [diff,←sum_neg_distrib]
    apply sum_congr rfl
    intro R hr
    have sz:=card_le_card (mem_powerset.mp hr)
    rw [show S.card+1-R.card=(S.card-R.card)+1 by omega,pow_succ]
    ring
  rw [neg]
  have pos : (∑R∈S.powerset,(-1:ℤ)^(S.card+1-(insert a R).card)*q (insert a R))=
      diff (fun X=>q (insert a X)) S := by
    apply sum_congr rfl
    intro R hr
    rw [card_insert_of_notMem (fun h=>fresh (mem_powerset.mp hr h)),Nat.add_sub_add_right]
  rw [pos]
  ring

theorem inversion (q : Finset α→ℤ) (S : Finset α) : (∑R∈S.powerset,diff q R)=q S := by
  induction S using Finset.induction_on generalizing q with
  | empty => simp
  | @insert a S fresh ih =>
    rw [sum_powerset_insert fresh,ih]
    have eq : (∑R∈S.powerset,diff q (insert a R))=
        ∑R∈S.powerset,(diff (fun X=>q (insert a X)) R-diff q R) := by
      apply sum_congr rfl
      intro R hr
      exact insert_diff q R a (fun h=>fresh (mem_powerset.mp hr h))
    rw [eq,sum_sub_distrib,ih,ih]
    ring

private theorem union_sum (L R : Finset α) (dis : Disjoint L R) (f : Finset α→ℤ) :
    (∑A∈(L∪R).powerset,f A)=(∑A∈L.powerset,∑B∈R.powerset,f (A∪B)) := by
  classical
  rw [←Finset.sum_product']
  symm
  apply Finset.sum_bij' (fun s _=>s.1∪s.2) (fun s _=>(s∩L,s∩R))
  · intro x h
    obtain ⟨a,b⟩:=mem_product.mp h
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp a) (mem_powerset.mp b))
  · intro y _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨as,bs⟩:=mem_product.mp h
    have al:=mem_powerset.mp as
    have br:=mem_powerset.mp bs
    apply Prod.ext <;> ext x <;> simp only [mem_inter,mem_union]
    · exact ⟨fun h=>h.1.elim id (fun xb=>(disjoint_left.mp dis h.2 (br xb)).elim),fun xa=>⟨.inl xa,al xa⟩⟩
    · exact ⟨fun h=>h.1.elim (fun xa=>(disjoint_left.mp dis (al xa) h.2).elim) id,fun xb=>⟨.inr xb,br xb⟩⟩
  · intro s hs
    ext x
    simp only [mem_union,mem_inter]
    exact ⟨fun h=>h.elim And.left And.left,fun h=>(mem_union.mp (mem_powerset.mp hs h)).imp (And.intro h) (And.intro h)⟩
  · intro _ _;rfl

theorem product {L R : Finset α} (dis : Disjoint L R) (q u v : Finset α→ℤ)
    (law : ∀A⊆L,∀B⊆R,q (A∪B)=u A*v B) : diff q (L∪R)=diff u L*diff v R := by
  classical
  unfold diff
  rw [union_sum _ _ dis,Finset.sum_mul]
  apply sum_congr rfl
  intro A ha
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro B hb
  have a:=mem_powerset.mp ha
  have b:=mem_powerset.mp hb
  have ca:=card_le_card a
  have cb:=card_le_card b
  rw [card_union_of_disjoint dis,card_union_of_disjoint (dis.mono a b),
    show L.card+R.card-(A.card+B.card)=(L.card-A.card)+(R.card-B.card) by omega,pow_add,law A a B b]
  ring

omit [DecidableEq α] in
theorem add (q v : Finset α→ℤ) (S : Finset α) : diff (fun X=>q X+v X) S=diff q S+diff v S := by
  simp only [diff,mul_add,sum_add_distrib]

omit [DecidableEq α] in
theorem powerset_map {β : Type*} [DecidableEq β] (f : α ↪ β) (S : Finset α) :
    (S.map f).powerset=S.powerset.map (mapEmbedding f).toEmbedding := by
  classical
  ext P
  simp only [mem_powerset,mem_map]
  constructor
  · intro h
    obtain ⟨Q,s,rfl⟩:=subset_map_iff.mp h
    exact ⟨Q,s,rfl⟩
  · rintro ⟨Q,s,rfl⟩
    exact map_subset_map.mpr s

omit [DecidableEq α] in
theorem diff_map {β : Type*} [DecidableEq β] (f : α ↪ β) (q : Finset β→ℤ) (S : Finset α) :
    diff q (S.map f)=diff (fun A=>q (A.map f)) S := by
  classical
  simp only [diff,powerset_map,sum_map,card_map]
  apply sum_congr rfl
  intro A _
  change (-1:ℤ)^(S.card-(A.map f).card)*q (A.map f)=_
  rw [card_map]

theorem product_pair {L R : Finset α} (dis : Disjoint L R) (q u v g h : Finset α→ℤ)
    (law : ∀A⊆L,∀B⊆R,q (A∪B)=u A*v B+g A*h B) :
    diff q (L∪R)=diff u L*diff v R+diff g L*diff h R := by
  let combine (x y : Finset α→ℤ) (S : Finset α):=x (S∩L)*y (S∩R)
  have law' (x y : Finset α→ℤ) (A : Finset α) (a : A⊆L) (B : Finset α) (b : B⊆R) :
      combine x y (A∪B)=x A*y B := by
    have da : Disjoint A R:=dis.mono_left a
    have db : Disjoint B L:=dis.symm.mono_left b
    simp only [combine,union_inter_distrib_right,inter_eq_left.mpr a,inter_eq_left.mpr b,
      disjoint_iff_inter_eq_empty.mp da,disjoint_iff_inter_eq_empty.mp db,union_empty,empty_union]
  have eq : diff q (L∪R)=diff (fun P=>combine u v P+combine g h P) (L∪R) := by
    apply congr_on
    intro S sub
    have all : (S∩L)∪(S∩R)=S := by
      ext x;simp only [mem_union,mem_inter]
      exact ⟨fun h=>h.elim And.left And.left,fun h=>(mem_union.mp (sub h)).imp (And.intro h) (And.intro h)⟩
    have eq:=law (S∩L) inter_subset_right (S∩R) inter_subset_right
    rw [all] at eq
    exact eq
  rw [eq,add,product dis _ _ _ (law' u v),product dis _ _ _ (law' g h)]

end BooleanDiff
#print axioms BooleanDiff.inversion
#print axioms BooleanDiff.product
