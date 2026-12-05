import JointTriples
import MatchingSum
import ConflictGround

open Classical Finset OMA.S_mo_511219 EarDistance AssocMarked AssocCuts AssocFar
namespace PolygonShell
noncomputable def tripleClass {n : ℕ} (T : Tri n) (j : ℕ) :=
  ((T.val.powersetCard 3).filter (fun S=>h T S=j)).card

noncomputable def fourPaths {n : ℕ} (T : Tri n) :=
  ((T.val.powersetCard 4).filter (fun S=>linked T S ∧ h T S=3)).card

noncomputable def totalE {n : ℕ} (T : Tri n) : ℤ :=
  ∑S∈T.val.powersetCard 3,tripleCorrection T S

noncomputable def flag (p : Prop) : ℤ := if p then 1 else 0

theorem sum_class {n : ℕ} (T : Tri n) (j : ℕ) :
    ∑S∈T.val.powersetCard 3,flag (h T S=j)=(tripleClass T j:ℤ) := by
  calc
    _ = ∑S∈T.val.powersetCard 3,if h T S=j then (1:ℤ) else 0 := by
      apply sum_congr rfl;intro S _;by_cases p : h T S=j <;> simp [flag,p]
    _ = _ := by rw [←sum_filter];simp [tripleClass]

theorem triple_bounds {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val) (sz : S.card=3) :
    -flag (h T S=3) ≤ tripleCorrection T S ∧
    tripleCorrection T S ≤ 2*flag (h T S=2)-flag (h T S=3) ∧
    (residual T S 4:ℤ) ≤ flag (h T S=2)+flag (h T S=3) ∧
    ((h T S).choose 2:ℤ)=flag (h T S=2)+3*flag (h T S=3) ∧
    (if 2≤h T S then tripleCorrection T S else 0)=tripleCorrection T S := by
  have rows:=joint_triples hn T S sub sz
  rcases rows with e|e|e|e|e <;> simp only [Prod.mk.injEq] at e <;>
    norm_num [e.1,e.2.1,e.2.2,flag,tripleCorrection,Nat.choose]

theorem exact_delayed {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val) (sz : S.card=3) :
    (residual T S 4:ℤ)=2*flag (h T S=2)-tripleCorrection T S ∧
    flag (h T S=2)-flag (h T S=3)≤tripleCorrection T S := by
  have rows:=joint_triples hn T S sub sz
  rcases rows with e|e|e|e|e <;> simp only [Prod.mk.injEq] at e <;>
    norm_num [e.1,e.2.1,e.2.2,flag,tripleCorrection]

theorem sum_delayed_eq {n : ℕ} (hn : 3≤n) (T : Tri n) :
    (∑S∈T.val.powersetCard 3,(residual T S 4:ℤ))=2*(tripleClass T 2:ℤ)-totalE T := by
  rw [←sum_class,mul_sum,totalE,←sum_sub_distrib]
  exact sum_congr rfl (fun S hs=>(exact_delayed hn T S (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2).1)

theorem sum_E_lower {n : ℕ} (hn : 3≤n) (T : Tri n) :
    (tripleClass T 2:ℤ)-tripleClass T 3≤totalE T := by
  rw [←sum_class,←sum_class,←sum_sub_distrib]
  exact sum_le_sum (fun S hs=>(exact_delayed hn T S (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2).2)

theorem sum_E_bounds {n : ℕ} (hn : 3≤n) (T : Tri n) :
    -(tripleClass T 3:ℤ) ≤ totalE T ∧ totalE T ≤ 2*(tripleClass T 2:ℤ)-tripleClass T 3 := by
  constructor
  · rw [←sum_class,←sum_neg_distrib]
    exact sum_le_sum (fun S hs=>(triple_bounds hn T S (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2).1)
  · rw [←sum_class,←sum_class,mul_sum,←sum_sub_distrib]
    exact sum_le_sum (fun S hs=>(triple_bounds hn T S (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2).2.1)

theorem sum_c_bound {n : ℕ} (hn : 3≤n) (T : Tri n) :
    (∑S∈T.val.powersetCard 3,(residual T S 4:ℤ)) ≤ (tripleClass T 2:ℤ)+tripleClass T 3 := by
  rw [←sum_class,←sum_class,←sum_add_distrib]
  exact sum_le_sum (fun S hs=>(triple_bounds hn T S (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2).2.2.1)

theorem sum_match_eq {n : ℕ} (hn : 3≤n) (T : Tri n) :
    (∑ S∈T.val.powersetCard 4,(matching T S:ℤ)) =
    (conflictPairs T).card.choose 2-(tripleClass T 2:ℤ)-3*tripleClass T 3 := by
  have edges : conflictPairs T⊆T.val.powersetCard 2:=conflicts_two T
  have base:=Incidence.partition_pairs edges
  change (∑S∈T.val.powersetCard 3,matching T S)+(∑S∈T.val.powersetCard 4,matching T S)=_ at base
  have baseZ:=congrArg (fun z:ℕ=>(z:ℤ)) base
  push_cast at baseZ
  have t3 : (∑S∈T.val.powersetCard 3,(matching T S:ℤ))=(tripleClass T 2:ℤ)+3*tripleClass T 3 := by
    rw [←sum_class,←sum_class,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro S hs
    obtain ⟨sub,sz⟩:=mem_powersetCard.mp hs
    have m : matching T S=(h T S).choose 2 := Incidence.three_pairUnion edges S sz
    rw [m]
    exact (triple_bounds hn T S sub sz).2.2.2.1
  linarith

theorem shell_three_exact {n : ℕ} (hn : 3≤n) (T : Tri n) (d2 : 2≤T.val.card) :
    (s n T 3:ℤ)=T.val.card.choose 3+((T.val.card:ℤ)-2)*(conflictPairs T).card+totalE T := by
  have edges : conflictPairs T⊆T.val.powersetCard 2:=conflicts_two T
  have count:=shell_decomposed (by omega : 2≤n) T 3 (by decide)
  change s n T 3=∑S∈T.val.powersetCard 3,residual T S 3 at count
  rw [count,Nat.cast_sum]
  have sumH:=RankThree.sum_triples edges
  change (∑S∈T.val.powersetCard 3,h T S)=(conflictPairs T).card*(T.val.card-2) at sumH
  have sumZ:=congrArg (fun z:ℕ=>(z:ℤ)) sumH
  push_cast [Nat.cast_sub d2] at sumZ
  have decomp : (∑S∈T.val.powersetCard 3,(residual T S 3:ℤ))=
      ∑S∈T.val.powersetCard 3,((1:ℤ)+(h T S:ℤ)+tripleCorrection T S) := by
    apply sum_congr rfl;intro S _;unfold tripleCorrection;ring
  rw [decomp,sum_add_distrib,sum_add_distrib]
  simp only [sum_const,nsmul_eq_mul,mul_one,card_powersetCard]
  unfold totalE
  rw [sumZ]
  ring

end PolygonShell
#print axioms PolygonShell.shell_three_exact
#print axioms PolygonShell.sum_match_eq
