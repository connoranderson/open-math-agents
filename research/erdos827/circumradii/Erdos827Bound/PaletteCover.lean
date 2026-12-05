import Erdos827Bound.CommonPalette
/-! Common saturated colors have at most 1140 triangles each by divisibility. -/
open Finset LinkWedges
namespace FanStability
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]
def triangles (c : Finset α → κ) (X : Finset α) (r : κ) := (X.powersetCard 3).filter (fun T => c T=r)

private theorem sum_chords {X : Finset α} (c : Finset α → κ) (r : κ) :
    (∑P∈X.powersetCard 2,(edgesOn c X P r).card)=3*(triangles c X r).card := by
  classical
  let T := triangles c X r
  have e (P : Finset α) : edgesOn c X P r = T.filter (P⊆·) := by
    ext t;simp [T,triangles,edgesOn,and_assoc,and_left_comm,and_comm]
  simp_rw [e]
  have swap : (∑P∈X.powersetCard 2,(T.filter (P⊆·)).card)=∑t∈T,((X.powersetCard 2).filter (·⊆t)).card := by
    simp_rw [card_eq_sum_ones,sum_filter];exact sum_comm
  rw [swap]
  have three (t : Finset α) (ht : t∈T) : ((X.powersetCard 2).filter (·⊆t)).card=3 := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
    have e : (X.powersetCard 2).filter (·⊆t)=t.powersetCard 2 := by
      ext P;simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans sub,h.2⟩,h.1⟩⟩
    rw [e,card_powersetCard,sz];rfl
  rw [sum_const_nat three,Nat.mul_comm]

theorem triangle_cap {X : Finset α} {c : Finset α → κ} (cap : Erdos827Bound.PairCap c X)
    (sz : X.card=59) (r : κ) : (triangles c X r).card ≤ 1140 := by
  have h := sum_le_sum (s:=X.powersetCard 2) (fun P hp => edge_cap cap (mem_powersetCard.mp hp).1
    (mem_powersetCard.mp hp).2 r)
  rw [sum_chords,sum_const_nat (m:=2) (fun _ _ => rfl),card_powersetCard,sz] at h
  change 3*(triangles c X r).card ≤ 3422 at h
  omega

theorem six_defective {X : Finset α} {c : Finset α → κ} (cap : Erdos827Bound.PairCap c X)
    (sz : X.card=59) : 6 ≤ (X.filter (fun a => fanSum c X a ≤ 46662)).card := by
  classical
  let D := X.filter (fun a => fanSum c X a ≤ 46662)
  change 6 ≤ D.card
  by_contra! few
  obtain ⟨B,db,bX,b5⟩ := exists_subsuperset_card_eq (s:=D) (t:=X) (filter_subset _ _) (by omega : D.card ≤ 5)
    (by omega : 5 ≤ X.card)
  have good {a : α} (ha : a∈X) (ab : a∉B) : Nonempty (LinkProfile c X a) :=
    profile_exists cap sz ha (by by_contra! low;exact ab (db (mem_filter.mpr ⟨ha,by omega⟩)))
  have large : (X\B).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset bX,sz,b5];decide)
  obtain ⟨z,hz⟩ := large
  obtain ⟨zX,zB⟩ := mem_sdiff.mp hz
  obtain ⟨base⟩ := good zX zB
  let r := base.half
  let A := fullColors c X z
  have halfCap {P : Finset α} (hp : P∈X.powersetCard 2) (outside : ¬P⊆B) :
      (edgesOn c X P r).card=1 := by
    obtain ⟨a,ap,ab⟩ := Finset.not_subset.mp outside
    obtain ⟨px,p2⟩ := mem_powersetCard.mp hp
    obtain ⟨p⟩ := good (px ap) ab
    have same := (profile_agree cap sz zX (px ap) base p).1
    have pc : (P.erase a).card=1 := by rw [card_erase_of_mem ap,p2]
    obtain ⟨b,be⟩ := card_eq_one.mp pc
    have bP : b∈P.erase a := be ▸ mem_singleton_self b
    have e : P={a,b} := by rw [← be,insert_erase ap]
    change (edgesOn c X P base.half).card=1
    rw [e,same]
    exact (p.chords b (px (mem_erase.mp bP).2) (mem_erase.mp bP).1).1
  have bchords : ((X.powersetCard 2).filter (·⊆B)).card=10 := by
    have e : (X.powersetCard 2).filter (·⊆B) = B.powersetCard 2 := by
      ext P;simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans bX,h.2⟩,h.1⟩⟩
    rw [e,card_powersetCard,b5];rfl
  have halfBound : (triangles c X r).card ≤ 573 := by
    have h := sum_le_sum (s:=X.powersetCard 2) (fun P hp =>
      show (edgesOn c X P r).card ≤ 1+(if P⊆B then 1 else 0) by
        by_cases sub : P⊆B
        · simpa [sub] using edge_cap cap (mem_powersetCard.mp hp).1 (mem_powersetCard.mp hp).2 r
        · simp [sub,halfCap hp sub])
    rw [sum_chords,sum_add_distrib] at h
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one,sum_boole,bchords,card_powersetCard,sz] at h
    change 3*(triangles c X r).card ≤ 1711+10 at h
    omega
  have cover : X.powersetCard 3 ⊆ A.biUnion (triangles c X) ∪ triangles c X r ∪ B.powersetCard 3 := by
    intro T ht
    apply mem_union.mpr
    by_cases sub : T⊆B
    · exact .inr (mem_powersetCard.mpr ⟨sub,(mem_powersetCard.mp ht).2⟩)
    left
    obtain ⟨a,atT,ab⟩ := Finset.not_subset.mp sub
    have ax := (mem_powersetCard.mp ht).1 atT
    obtain ⟨p⟩ := good ax ab
    obtain ⟨half,common⟩ := profile_agree cap sz zX ax base p
    by_cases eq : c T=r
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,eq⟩)
    have cr : c T∈colors c X := mem_image_of_mem _ ht
    have s := p.others _ cr (fun e => eq (e.trans half.symm))
    have mem : T∈star c X a (c T) := mem_filter.mpr ⟨ht,atT,rfl⟩
    have pos := card_pos.mpr ⟨_,mem⟩
    have full : c T∈A := by
      change c T∈fullColors c X z
      rw [common]
      exact mem_filter.mpr ⟨cr,s.resolve_left (by omega)⟩
    exact mem_union_left _ (mem_biUnion.mpr ⟨c T,full,mem_filter.mpr ⟨ht,rfl⟩⟩)
  have fullCount : (A.biUnion (triangles c X)).card ≤ 31920 := by
    refine card_biUnion_le.trans ?_
    have h := sum_le_sum (s:=A) (fun k _ => triangle_cap cap sz k)
    rw [sum_const_nat (m:=1140) (fun _ _ => rfl)] at h
    have cardA : A.card=28 := base.fullSize
    rwa [cardA] at h
  have total := (card_le_card cover).trans (card_union_le _ _)
  have combo := card_union_le (A.biUnion (triangles c X)) (triangles c X r)
  rw [card_powersetCard,sz,card_powersetCard,b5] at total
  change 32509 ≤ _+10 at total
  omega

end FanStability
