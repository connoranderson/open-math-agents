import Erdos827Bound.Palette43
import Erdos827Bound.DeficitEnds
import Erdos827Bound.PaletteLoss

/-! A common palette gives a loss of at least 1232 from the sum of the
individual 59-point fan maxima. -/
open Finset LinkWedges Erdos827Bound
namespace FanStability
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

private theorem p23 : LossParameters 22 40 22 46 0 11 11 47 517 := by
  constructor
  · intro d hd;interval_cases d <;> decide
  · intro d hd;interval_cases d <;> decide
  · intro d hd dp;interval_cases d <;> decide
  · intro h hh u d ds;interval_cases h <;> norm_num at * <;> omega
  · intro d hd;omega
  · decide

private theorem p38 : LossParameters 37 47 37 35 21 21 22 41 702 := by
  constructor
  · intro d hd;interval_cases d <;> decide
  · intro d hd;interval_cases d <;> decide
  · intro d hd dp;interval_cases d <;> decide
  · intro h hh u d ds;interval_cases h <;> norm_num at * <;> omega
  · intro d hd;omega
  · decide

private theorem p43 : LossParameters 42 50 42 30 26 26 27 31 777 := by
  constructor
  · intro d hd;interval_cases d <;> decide
  · intro d hd;interval_cases d <;> decide
  · intro d hd dp;interval_cases d <;> decide
  · intro h hh u d ds;interval_cases h <;> norm_num at * <;> omega
  · intro d hd;omega
  · decide

private theorem from_palette {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) (sz : X.card=59)
    (A : Finset κ) (sub : A⊆colors c X) (a28 : A.card=28) (r : κ) (hr : r∈colors c X) (nr : r∉A)
    {q H maxD C B T U W Q : ℕ} (pars : LossParameters q H maxD C B T U W Q)
    (ctrl : ∀a∈X,(∀k∈A,58-(star c X a k).card ≤ maxD) ∧ (star c X a r).card≤H ∧
      ∀k∈colors c X,k∉A → k≠r → (star c X a k).card≤q) :
    2*(∑a∈X,fanSum c X a)+C*56+B*(X.filter (fun a => fanSum c X a≤46662)).card ≤ 5509420 := by
  classical
  have loc (a : α) (ha : a∈X) :
      2*fanSum c X a+C*(A.filter (fun k => (star c X a k).card<58)).card+
        (if fanSum c X a ≤ 46662 then B else 0) ≤ 93380 := by
    obtain ⟨one,two,three⟩:=ctrl a ha
    apply loss_at_vertex _ A sub a28 r hr nr (fun k=>(star c X a k).card) _ _ pars one two three (fanSum_le cap sz ha)
    · rw [star_mass c ha,sz];rfl
    · intro k _
      have h := fan_count_le cap ha k
      rwa [sz] at h
  have sum := sum_le_sum (s:=X) loc
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,sz] at sum
  have cost : (∑x∈X,if fanSum c X x ≤ 46662 then B else 0) = (X.filter (fun a => fanSum c X a ≤ 46662)).card*B := by
    rw [sum_ite];simp
  rw [cost] at sum
  have swap := Nat.mul_le_mul_left C (palette_incidence cap sz A a28)
  rw [Nat.mul_comm B]
  omega

theorem aggregate_deficit {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) (sz : X.card=59) :
    (∑a∈X,fanSum c X a)+1232 ≤ 2754710 := by
  classical
  let D := X.filter (fun a => fanSum c X a ≤ 46662)
  have enlarge (b : ℕ) (db : D.card≤b) (bx : b≤59) :
      ∃ B⊆X,B.card=b ∧ ∀g∈X,g∉B → Nonempty (LinkProfile c X g) := by
    obtain ⟨B,hD,hX,hB⟩ := exists_subsuperset_card_eq (s:=D) (t:=X) (filter_subset _ _) db (by omega : b≤X.card)
    refine ⟨B,hX,hB,fun g hg gb=>profile_exists cap sz hg ?_⟩
    by_contra! low
    exact gb (hD (mem_filter.mpr ⟨hg,by omega⟩))
  by_cases b23 : D.card≤23
  · obtain ⟨B,bX,hB,norm⟩ := enlarge 23 b23 (by decide)
    obtain ⟨A,ak,a28,r,hr,nr,ctrl⟩ := palette_control cap sz bX hB norm
    have h := from_palette cap sz A ak a28 r hr nr p23 (fun a ha => by
      obtain ⟨keep,half,other⟩ := ctrl a ha
      exact ⟨fun k hk => by have t := keep k hk;omega,half,other⟩)
    change 2*(∑a∈X,fanSum c X a)+46*56+0*D.card≤5509420 at h
    omega
  by_cases b38 : D.card≤38
  · obtain ⟨B,bX,hB,norm⟩ := enlarge 38 b38 (by decide)
    obtain ⟨A,ak,a28,r,hr,nr,ctrl⟩ := control38 cap sz bX hB norm
    have h := from_palette cap sz A ak a28 r hr nr p38 (fun a ha => by
      obtain ⟨keep,_,half,other⟩ := ctrl a ha
      exact ⟨fun k hk => by have t := keep k hk;omega,half,other⟩)
    change 2*(∑a∈X,fanSum c X a)+35*56+21*D.card≤5509420 at h
    omega
  by_cases b43 : D.card≤43
  · obtain ⟨B,bX,hB,norm⟩ := enlarge 43 b43 (by decide)
    obtain ⟨A,ak,a28,r,hr,nr,ctrl⟩ := control43 cap sz bX hB norm
    have h := from_palette cap sz A ak a28 r hr nr p43 (fun a ha => by
      obtain ⟨keep,_,half,other⟩ := ctrl a ha
      exact ⟨fun k hk => by have t := keep k hk;omega,half,other⟩)
    change 2*(∑a∈X,fanSum c X a)+30*56+26*D.card≤5509420 at h
    omega
  have loc (a : α) (ha : a∈X) : fanSum c X a+28*(if fanSum c X a ≤ 46662 then 1 else 0) ≤ 46690 := by
    split_ifs with low
    · omega
    · simpa using fanSum_le cap sz ha
  have h := sum_le_sum (s:=X) loc
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,sz,sum_boole] at h
  change (∑a∈X,fanSum c X a)+28*D.card ≤ 59*46690 at h
  omega

private noncomputable def atApex (c : Finset α → κ) (X : Finset α) (a : α) := by
  classical
  exact (samePairs c X 4 ∪ samePairs c X 5).filter (fun p => ∀ T∈p,a∈T)

private theorem atApex_count {c : Finset α → κ} {X : Finset α} (a : α) : #(atApex c X a) ≤ fanSum c X a := by
  classical
  let K := (X.powersetCard 3).image c
  let F (k : κ) := (star c X a k).powersetCard 2
  have incl : atApex c X a ⊆ K.biUnion F := by
    intro p hp
    obtain ⟨hP,hA⟩ := mem_filter.mp hp
    obtain ⟨k,hk⟩ : ∃ k, p∈samePairs c X k := by
      rcases mem_union.mp hP with h|h
      · exact ⟨4,h⟩
      · exact ⟨5,h⟩
    obtain ⟨ht,h2,hm,_⟩ := mem_samePairs.mp hk
    obtain ⟨T,hT⟩ := card_pos.mp (by omega : 0 < #p)
    exact mem_biUnion.mpr ⟨c T,mem_image_of_mem _ (mem_powersetCard.mpr (ht T hT)),
      mem_powersetCard.mpr ⟨fun U hU => mem_filter.mpr ⟨mem_powersetCard.mpr (ht U hU),
        hA U hU,hm U hU T hT⟩,h2⟩⟩
  have halt := (card_le_card incl).trans card_biUnion_le
  simp only [F,card_powersetCard] at halt
  exact halt


theorem aggregate_fan_budget {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) (sz : X.card=59) :
    2*(samePairs c X 4).card+(samePairs c X 5).card ≤ 2753478 := by
  have h := aggregate_deficit cap sz
  have upper := sum_le_sum (s:=X) (fun a _ => atApex_count (c:=c) (X:=X) a)
  have incidence := fan_identity c X
  change (∑a∈X,(atApex c X a).card)=_ at incidence
  omega
end FanStability
