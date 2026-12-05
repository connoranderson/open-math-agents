import Mathlib

/-! The two link bounds below are adapted from Mason Chambers's
Erdos827FiveLe64/Combinatorial.lean (Apache 2.0, November 2026).
https://github.com/chambersmason/erdos827-n5-le-64 -/

open Finset

namespace Erdos827Bound
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

/-- Given a triple `T`, at most 3 triples of the same colour meet `T` in exactly two points. -/
theorem card_edge_sharing_le {X : Finset α} {c : Finset α → κ}
    (cap : ∀ P ⊆ X, #P = 2 → ∀ k, #{z ∈ X \ P | c (insert z P) = k} ≤ 2)
    {T : Finset α} (hT : T ⊆ X) (hT3 : #T = 3) :
    #{T' ∈ X.powersetCard 3 | #(T ∩ T') = 2 ∧ c T' = c T} ≤ 3 := by
  let f : α → Finset (Finset α) := fun x =>
    (({z ∈ X \ T.erase x | c (insert z (T.erase x)) = c T}).erase x).image
      (fun z => insert z (T.erase x))
  have hsub : {T' ∈ X.powersetCard 3 | #(T ∩ T') = 2 ∧ c T' = c T} ⊆ T.biUnion f := by
    intro T' hT'
    rw [mem_filter, mem_powersetCard] at hT'
    obtain ⟨⟨hT'X, hT'3⟩, hI, hc⟩ := hT'
    have h1 : #(T \ T') = 1 := by
      have := card_sdiff_add_card_inter T T'
      omega
    have h2 : #(T' \ T) = 1 := by
      have := card_sdiff_add_card_inter T' T
      rw [inter_comm] at this
      omega
    obtain ⟨x, hx⟩ := card_eq_one.mp h1
    obtain ⟨z, hz⟩ := card_eq_one.mp h2
    have hxm : x ∈ T ∧ x ∉ T' := by
      rw [← mem_sdiff, hx]; exact mem_singleton_self x
    have hzm : z ∈ T' ∧ z ∉ T := by
      rw [← mem_sdiff, hz]; exact mem_singleton_self z
    have hE : T.erase x = T ∩ T' := by
      rw [← sdiff_singleton_eq_erase, ← hx, sdiff_sdiff_self_left]
    have hT'eq : insert z (T.erase x) = T' := by
      rw [hE, insert_eq, ← hz, inter_comm, sdiff_union_inter]
    rw [mem_biUnion]
    refine ⟨x, hxm.1, mem_image.mpr ⟨z, ?_, hT'eq⟩⟩
    rw [mem_erase, mem_filter, mem_sdiff, hT'eq]
    refine ⟨?_, ⟨hT'X hzm.1, fun hz' => hzm.2 (mem_of_mem_erase hz')⟩, hc⟩
    rintro rfl
    exact hzm.2 hxm.1
  have hf1 : ∀ x ∈ T, #(f x) ≤ 1 := by
    intro x hx
    have hP : T.erase x ⊆ X := (erase_subset x T).trans hT
    have hP2 : #(T.erase x) = 2 := by rw [card_erase_of_mem hx, hT3]
    have hcap := cap (T.erase x) hP hP2 (c T)
    have hxmem : x ∈ {z ∈ X \ T.erase x | c (insert z (T.erase x)) = c T} := by
      rw [mem_filter, mem_sdiff, insert_erase hx]
      exact ⟨⟨hT hx, notMem_erase x T⟩, rfl⟩
    calc #(f x)
        ≤ #(({z ∈ X \ T.erase x | c (insert z (T.erase x)) = c T}).erase x) := card_image_le
      _ = #{z ∈ X \ T.erase x | c (insert z (T.erase x)) = c T} - 1 := card_erase_of_mem hxmem
      _ ≤ 1 := by omega
  calc #{T' ∈ X.powersetCard 3 | #(T ∩ T') = 2 ∧ c T' = c T}
      ≤ #(T.biUnion f) := card_le_card hsub
    _ ≤ #T * 1 := card_biUnion_le_card_mul T f 1 hf1
    _ = 3 := by rw [hT3]

/-- Given a triple `T`, at most `3 * (#X - 3)` triples of the same colour meet `T` in exactly
one point. -/
theorem card_vertex_sharing_le {X : Finset α} {c : Finset α → κ}
    (cap : ∀ P ⊆ X, #P = 2 → ∀ k, #{z ∈ X \ P | c (insert z P) = k} ≤ 2)
    {T : Finset α} (hT : T ⊆ X) (hT3 : #T = 3) :
    #{T' ∈ X.powersetCard 3 | #(T ∩ T') = 1 ∧ c T' = c T} ≤ 3 * (#X - 3) := by
  let G : α → Finset (Finset α) := fun a =>
    {P' ∈ (X \ T).powersetCard 2 | c (insert a P') = c T}
  have hsub : {T' ∈ X.powersetCard 3 | #(T ∩ T') = 1 ∧ c T' = c T} ⊆
      T.biUnion (fun a => (G a).image (insert a)) := by
    intro T' hT'
    rw [mem_filter, mem_powersetCard] at hT'
    obtain ⟨⟨hT'X, hT'3⟩, hI, hc⟩ := hT'
    obtain ⟨a, ha⟩ := card_eq_one.mp hI
    have ham : a ∈ T ∧ a ∈ T' := by
      rw [← mem_inter, ha]; exact mem_singleton_self a
    rw [mem_biUnion]
    refine ⟨a, ham.1, mem_image.mpr ⟨T'.erase a, ?_, insert_erase ham.2⟩⟩
    rw [mem_filter, mem_powersetCard, insert_erase ham.2, card_erase_of_mem ham.2, hT'3]
    refine ⟨⟨fun y hy => ?_, rfl⟩, hc⟩
    rw [mem_erase] at hy
    refine mem_sdiff.mpr ⟨hT'X hy.2, fun hyT => hy.1 ?_⟩
    have hyI : y ∈ T ∩ T' := mem_inter.mpr ⟨hyT, hy.2⟩
    rw [ha] at hyI
    exact mem_singleton.mp hyI
  have hG1 : ∀ a ∈ T, #((G a).image (insert a)) ≤ #X - 3 := by
    intro a ha
    have hXT : #(X \ T) = #X - 3 := by rw [card_sdiff_of_subset hT, hT3]
    have key : #(G a) * 2 ≤ #(X \ T) * 2 := by
      refine card_mul_le_card_mul (fun (P' : Finset α) (p : α) => p ∈ P') ?_ ?_
      · intro P' hP'
        rw [mem_filter, mem_powersetCard] at hP'
        have hEq : (X \ T).bipartiteAbove (fun (P' : Finset α) (p : α) => p ∈ P') P' = P' := by
          ext p
          rw [bipartiteAbove, mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hP'.1.1 h, h⟩⟩
        rw [hEq, hP'.1.2]
      · intro p hp
        rw [mem_sdiff] at hp
        have hap : a ≠ p := fun h => hp.2 (h ▸ ha)
        have hQ : ({a, p} : Finset α) ⊆ X := by
          intro y hy
          rw [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hT ha
          · exact hp.1
        have hcap := cap {a, p} hQ (card_pair hap) (c T)
        refine le_trans (card_le_card ?_) (le_trans
          (card_image_le (f := fun q => ({p, q} : Finset α))) hcap)
        intro P' hP'
        rw [bipartiteBelow, mem_filter, mem_filter, mem_powersetCard] at hP'
        obtain ⟨⟨⟨hP'sub, hP'2⟩, hP'c⟩, hpP'⟩ := hP'
        have h1 : #(P'.erase p) = 1 := by rw [card_erase_of_mem hpP', hP'2]
        obtain ⟨q, hq⟩ := card_eq_one.mp h1
        have hqm : q ≠ p ∧ q ∈ P' := by
          rw [← mem_erase, hq]; exact mem_singleton_self q
        have hP'eq : ({p, q} : Finset α) = P' := by
          rw [← hq]; exact insert_erase hpP'
        have hqXT := mem_sdiff.mp (hP'sub hqm.2)
        refine mem_image.mpr ⟨q, ?_, hP'eq⟩
        rw [mem_filter, mem_sdiff, mem_insert, mem_singleton]
        refine ⟨⟨hqXT.1, ?_⟩, ?_⟩
        · rintro (rfl | h)
          · exact hqXT.2 ha
          · exact hqm.1 h
        · rw [← hP'c, ← hP'eq, insert_comm, pair_comm q p]
    calc #((G a).image (insert a)) ≤ #(G a) := card_image_le
      _ ≤ #X - 3 := by omega
  calc #{T' ∈ X.powersetCard 3 | #(T ∩ T') = 1 ∧ c T' = c T}
      ≤ #(T.biUnion (fun a => (G a).image (insert a))) := card_le_card hsub
    _ ≤ #T * (#X - 3) := card_biUnion_le_card_mul T _ _ hG1
    _ = 3 * (#X - 3) := by rw [hT3]

end Erdos827Bound
