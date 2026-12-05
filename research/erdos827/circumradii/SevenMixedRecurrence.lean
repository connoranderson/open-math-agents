import SevenMixedPool
/-! Definitions for the seven-parameter comparison. -/

open Finset
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]

/-- Two lower estimates on the same weighted family, by independent deletions. -/
theorem floor_step {q lo : Fin 4 → ℕ} {half b : ℕ}
    (small : 5≤∑i,q i)
    (pred : ∀j,0 < q j → Floor α (dec q j) (lo j))
    (hhalf : 0 < q 0 → Floor α (demote q) half)
    (combine : ∀r : ℕ, (∑i,q i*lo i)≤((∑i,q i)-5)*r →
      (∑i,q i * (if i=0 then 2*half else lo i))≤((∑i,q i)+q 0-5)*r → b≤r) :
    Floor α q b := by
  intro G S c five cover cards
  let D := cell S c 0
  let R := score G S D
  have size := sum_cell_cards S c
  simp_rw [cards] at size
  have lo_delete (x : α) (hx : x∈S) : lo (c x) ≤ score G (S.erase x) D := by
    have pos : 0<q (c x) := by rw [←cards]; exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    have decCards (i : Fin 4) := erase_card S c hx i
    simp_rw [cards] at decCards
    have h := pred _ pos G (S.erase x) c five (cover_subset cover (erase_subset _ _)) decCards
    rwa [cell_erase,score_erase_self] at h
  have lo_half (x : α) (hx : x∈S) (cx : c x=0) : half ≤ score G S (D.erase x) := by
    have pos : 0<q 0 := by rw [←cards]; exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,cx⟩⟩
    have demCards (i : Fin 4) := update_card S c hx cx i
    simp_rw [cards] at demCards
    have h := hhalf pos G S (Function.update c x 1) five (cover_update cover cx) demCards
    rwa [cell_update_zero cx] at h
  apply combine R
  · calc
      _ = ∑ x∈S,lo (c x) := by simpa only [cards] using sum_cells S c lo
      _ ≤ ∑ x∈S,score G (S.erase x) D := sum_le_sum lo_delete
      _ = _ := by rw [score_delete G five,size]
  · let v := fun i : Fin 4 => if i=0 then 2*half else lo i
    have posX (x : α) (hx : x∈S) : v (c x) ≤ (if c x=0 then R else 0)+score G (S.erase x) D := by
      by_cases cx : c x=0
      · simpa [v,cx,R,← score_unmark G S D (mem_filter.mpr ⟨hx,cx⟩ : x∈D)] using
          Nat.mul_le_mul_left 2 (lo_half x hx cx)
      · simpa [v,cx] using lo_delete x hx
    calc
      _ = ∑ x∈S,v (c x) := by simpa only [cards] using sum_cells S c v
      _ ≤ ∑ x∈S, ((if c x=0 then R else 0)+score G (S.erase x) D) := sum_le_sum posX
      _ = q 0*R + (S.card-5)*R := by
        rw [sum_add_distrib,score_delete G five,sum_ite]
        simp [←cards,D,cell,R]
      _ = _ := by rw [←Nat.add_mul,←size]; congr 1; omega

end SharpHyperbola.Mixed
