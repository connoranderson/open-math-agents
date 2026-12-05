import Geom

open OMA.S_mo_511219
open scoped Classical
namespace EarDistance

theorem filter_step {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    {d : α} {B : Finset α} (hd : d∉B) :
    ((insert d B).filter p).card=(B.filter p).card+if p d then 1 else 0 := by
  rw [Finset.filter_insert]
  split_ifs with h
  · exact Finset.card_insert_of_notMem (fun hm => hd (Finset.mem_filter.mp hm).1)
  · simp

theorem flip_bound {n : ℕ} [NeZero n] {U V : Tri n}
    (B : Finset (Fin n × Fin n)) (d e : Fin n × Fin n)
    (hu : U.val=insert d B) (hv : V.val=insert e B) (hd : d∉B) (he : e∉B)
    (cross : Crosses d e)
    (side : ∀ j : Fin n, IsDiag n (0,j) → (0,j)∉U.val → (0,j)∉V.val →
      d.1.val=0 → e.1≠j ∧ e.2≠j) :
    raw V ≤ raw U+1 ∧ ∀ j : Fin n, IsDiag n (0,j) → score j V ≤ score j U+1 := by
  have ur : raw U = (B.filter (fun z => z.1.val≠0)).card + if d.1.val≠0 then 1 else 0 := by
    unfold raw
    rw [hu,filter_step _ hd]
  have vr : raw V = (B.filter (fun z => z.1.val≠0)).card + if e.1.val≠0 then 1 else 0 := by
    unfold raw
    rw [hv,filter_step _ he]
  have raw1 : raw V ≤ raw U+1 := by split_ifs at ur vr <;> omega
  refine ⟨raw1,?_⟩
  intro j hj
  by_cases hit : (0,j)∈U.val
  · simp only [score,if_pos hit]
    split_ifs <;> omega
  · by_cases entered : (0,j)∈V.val
    · have hb : (0,j)∉B := by intro h; exact hit (hu ▸ Finset.mem_insert_of_mem h)
      have eq : e=(0,j) := by have g := hv ▸ entered; simpa [hb,eq_comm] using g
      have left : d.1.val≠0 := by
        rw [eq] at cross
        simp only [Crosses,Fin.lt_def,Fin.val_zero] at cross
        omega
      have drop : raw V+1=raw U := by simp [left,eq] at ur vr; omega
      simp [score,hit,entered]
      omega
    · have ud : deg j U = (B.filter (fun z => z.1=j ∨ z.2=j)).card +
          if d.1=j ∨ d.2=j then 1 else 0 := by unfold deg; rw [hu,filter_step _ hd]
      have vd : deg j V = (B.filter (fun z => z.1=j ∨ z.2=j)).card +
          if e.1=j ∨ e.2=j then 1 else 0 := by unfold deg; rw [hv,filter_step _ he]
      have deg1 : deg j V≤deg j U+1 := by split_ifs at ud vd <;> omega
      have joint : raw U<raw V → deg j V≤deg j U := by
        intro inc
        by_cases h : d.1.val=0
        · obtain ⟨e1,e2⟩ := side j hj hit entered h
          simp only [e1,e2,or_self,if_false,add_zero] at vd
          split_ifs at ud <;> omega
        · rw [if_pos h] at ur
          split_ifs at vr <;> omega
      simp only [score,if_neg hit,if_neg entered]
      by_cases inc : raw U<raw V
      · have := joint inc
        omega
      · omega

end EarDistance
