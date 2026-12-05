import FifthExactAssembly
import OctagonProfiles
import PolymerTraces

open Classical Finset OMA.S_mo_511219 AssocFar AssocCuts PolygonPolymer
namespace PolygonShell.FifthBell
open PolygonShell.Fifth

private theorem reorder {α : Type*} [DecidableEq α] (X : Finset α) (f : Finset α→Finset α→ℤ) :
    (∑S∈X.powersetCard 5,∑P∈S.powersetCard 2,f P (S\P))=
    ∑R∈X.powersetCard 3,∑P∈(X.powersetCard 2).filter (Disjoint · R),f P R := by
  classical
  rw [sum_sigma',sum_sigma']
  let go (q : Σ_:Finset α,Finset α) : Σ_:Finset α,Finset α := ⟨q.1\q.2,q.2⟩
  let back (q : Σ_:Finset α,Finset α) : Σ_:Finset α,Finset α := ⟨q.1∪q.2,q.2⟩
  refine Finset.sum_bij' (fun q _=>go q) (fun q _=>back q) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S,P⟩ hs
    change ⟨S\P,P⟩∈(X.powersetCard 3).sigma (fun R=>(X.powersetCard 2).filter (Disjoint · R))
    obtain ⟨s,p⟩:=mem_sigma.mp hs
    dsimp only at s p
    obtain ⟨sx,sc⟩:=mem_powersetCard.mp s
    obtain ⟨ps,pc⟩:=mem_powersetCard.mp p
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset.trans sx,by rw [card_sdiff_of_subset ps,sc,pc]⟩,
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ps.trans sx,pc⟩,disjoint_sdiff_self_right⟩⟩
  · rintro ⟨R,P⟩ hs
    change ⟨R∪P,P⟩∈(X.powersetCard 5).sigma (fun S=>S.powersetCard 2)
    obtain ⟨r,p⟩:=mem_sigma.mp hs
    dsimp only at r p
    obtain ⟨rx,rc⟩:=mem_powersetCard.mp r
    obtain ⟨p,d⟩:=mem_filter.mp p
    obtain ⟨px,pc⟩:=mem_powersetCard.mp p
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨union_subset rx px,by rw [card_union_of_disjoint d.symm,rc,pc]⟩,
      mem_powersetCard.mpr ⟨subset_union_right,pc⟩⟩
  · rintro ⟨S,P⟩ hs
    have ps:=(mem_powersetCard.mp (mem_sigma.mp hs).2).1
    change (⟨(S\P)∪P,P⟩:Σ_:Finset α,Finset α)=⟨S,P⟩
    rw [sdiff_union_of_subset ps]
  · rintro ⟨R,P⟩ hs
    have dp:=(mem_filter.mp (mem_sigma.mp hs).2).2
    change (⟨(R∪P)\P,P⟩:Σ_:Finset α,Finset α)=⟨R,P⟩
    have eq : (R∪P)\P=R := by simp [union_sdiff_distrib,sdiff_eq_left.mpr dp.symm]
    rw [eq]
  · intro _ _;rfl

theorem mixed_disjoint {n} (hn : 3≤n) (T : Tri n) : (∑S∈T.val.powersetCard 5,mixed T S)=∑R∈T.val.powersetCard 3,
      tripleCorrection T R*(((conflictPairs T).card:ℤ)-touched T R) := by
    rw [show (∑S∈T.val.powersetCard 5,mixed T S)=_ from reorder T.val (fun P R=>minWeight T P*minWeight T R)]
    apply sum_congr rfl
    intro R hr
    obtain ⟨rx,rc⟩:=mem_powersetCard.mp hr
    rw [minWeight_three hn T R rx rc,←sum_mul,mul_comm]
    congr 1
    let G:=(T.val.powersetCard 2).filter (Disjoint · R)
    have eq : (G.filter (·∈conflictPairs T))=(conflictPairs T).filter (Disjoint · R) := by
      ext P;simp only [G,mem_filter]
      exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨conflicts_two T h.1,h.2⟩,h.1⟩⟩
    have c:=card_filter_add_card_filter_not (s:=conflictPairs T) (p:=fun P=>Disjoint P R)
    change _=((conflictPairs T).card:ℤ)-touched T R
    calc
      _ = ∑P∈G,if P∈conflictPairs T then (1:ℤ) else 0 := by
        apply sum_congr rfl;intro P hp
        obtain ⟨p,sz⟩:=mem_powersetCard.mp (mem_filter.mp hp).1
        rw [minWeight_two hn T P p sz]
        by_cases hit : P∈conflictPairs T <;> simp [hit,flag]
      _ = _ := by
        rw [←sum_filter,eq,sum_const,nsmul_eq_mul,mul_one]
        have cc : ((conflictPairs T).filter (Disjoint · R)).card+touched T R=(conflictPairs T).card := by
          have same : touched T R=((conflictPairs T).filter (fun P=>¬Disjoint P R)).card := by
            apply congrArg Finset.card;ext P;simp only [mem_filter]
          rw [same];simpa only using c
        exact (eq_sub_iff_add_eq).mpr (by exact_mod_cast cc)

theorem mixed_lower {n} (hn : 3≤n) (T : Tri n) :
    -24*(tripleClass T 2:ℤ) ≤ (∑S∈T.val.powersetCard 5,mixed T S)-((conflictPairs T).card:ℤ)*totalE T := by
  rw [mixed_disjoint hn T,totalE,mul_sum,←sum_sub_distrib,←sum_class,mul_sum]
  apply sum_le_sum
  intro A ha
  obtain ⟨sub,sz⟩:=mem_powersetCard.mp ha
  have hit:=touched_bounds T sub
  rw [sz] at hit
  have j:=joint_triples hn T A sub sz
  unfold tripleRows at j
  rcases j with e|e|e|e|e
  all_goals simp only [Prod.mk.injEq] at e
  all_goals simp only [tripleCorrection,e.1,e.2.1,flag] at *
  all_goals norm_num at * <;> omega

theorem connected_five_count {n} (T : Tri n) :
    ((T.val.powersetCard 5).filter (linked T)).card≤65536*T.val.card := by
  classical
  let C (x:Diag n):=(anchored T T.val x).filter (fun A=>A.card=5)
  have inc : (T.val.powersetCard 5).filter (linked T) ⊆ T.val.biUnion C := by
    intro A ha
    obtain ⟨p,con⟩:=mem_filter.mp ha
    obtain ⟨sub,sz⟩:=mem_powersetCard.mp p
    obtain ⟨x,hx⟩:=con.1
    exact mem_biUnion.mpr ⟨x,sub hx,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr sub,hx,con⟩,sz⟩⟩
  apply (card_le_card inc).trans ((card_biUnion_le ..).trans ?_)
  calc
    _ ≤ ∑_∈T.val,65536:=sum_le_sum (fun x _=>by simpa only [C,show 16^(5-1)=65536 by decide] using anchored_card T T.val Subset.rfl x 5)
    _ = _ := by simp [mul_comm]

theorem sum_quintic_lower {n} (hn : 3≤n) (T : Tri n) :
    -131072*(T.val.card:ℤ) ≤ ∑S∈T.val.powersetCard 5,quintic T S := by
  classical
  have localBound (S:Finset (Diag n)) (hs:S∈T.val.powersetCard 5) :
      (if linked T S then (-2:ℤ) else 0)≤quintic T S := by
    obtain ⟨sub,sz⟩:=mem_powersetCard.mp hs
    rcases face_dichotomy n hn T S sub (card_pos.mp (by omega)) with ⟨m,U,f,dim,lab,model⟩|cut
    · obtain rfl : m=8:=by omega
      have con : linked T S:=lab ▸ model.map_linked (Subset.rfl) (AssocDual.linked_all (by decide) U)
      rw [if_pos con,←lab,quintic_map model Subset.rfl]
      obtain ⟨i,rfl⟩:=Octagon.catalog.vertex_bijective.2 U
      have eq:=congrArg (fun p:Octagon.Profile=>p.2.2.2.2) (Octagon.profile_eq i)
      change quintic _ _= _ at eq
      rw [eq]
      have known:∀j:Fin 11,(-2:ℤ)≤Octagon.classes[j.val]!.2.2.2.2:=by decide
      exact known _
    · rw [quintic_split hn T S sub sz cut];split <;> decide
  have all:=sum_le_sum localBound
  rw [←sum_filter,sum_const,nsmul_eq_mul] at all
  have cnt:((((T.val.powersetCard 5).filter (fun A=>linked T A)).card:ℤ))≤65536*(T.val.card:ℤ):=by
    exact_mod_cast connected_five_count T
  exact le_trans (by linarith only [cnt] : -131072*(T.val.card:ℤ) ≤
    (((T.val.powersetCard 5).filter (fun A=>linked T A)).card:ℤ)*(-2)) all

end PolygonShell.FifthBell
#print axioms PolygonShell.FifthBell.mixed_lower
#print axioms PolygonShell.FifthBell.sum_quintic_lower
