import SwapFree
import Pivot
import Descent
import Ear

open OMA.S_mo_511219
open scoped Classical
namespace EarDistance

theorem tally_swap {n : ℕ} {U V : Tri n} {d f : Fin n × Fin n} (hd : d∈U.val)
    (miss : f∉U.val) (result : V.val=insert f (U.val.erase d)) :
    V.val.card=U.val.card ∧ raw V + (if d.1.val≠0 then 1 else 0) =
      raw U + (if f.1.val≠0 then 1 else 0) := by
  have e : f∉U.val.erase d := fun h => miss (Finset.mem_of_mem_erase h)
  constructor
  · rw [result,Finset.card_insert_of_notMem e,Finset.card_erase_of_mem hd]
    have := Finset.card_pos.mpr ⟨d,hd⟩
    omega
  · have a := filter_step (fun z : Fin n × Fin n => z.1.val≠0) (Finset.notMem_erase d U.val)
    rw [Finset.insert_erase hd] at a
    have b := filter_step (fun z : Fin n × Fin n => z.1.val≠0) e
    rw [←result] at b
    change _ = _ at a
    unfold raw
    omega

theorem do_spoke {n : ℕ} [NeZero n] (U : Tri n) {d : Fin n × Fin n}
    (hd : d∈U.val) (l : d.1.val≠0)
    (w : ∀ z∈U.val, z.1.val≠0 → z.2.val-z.1.val ≤ d.2.val-d.1.val) :
    ∃ V : Tri n, (assoc n).Adj U V ∧ raw V<raw U ∧ V.val.card=U.val.card ∧
      ∀ z∈U.val, z≠d → z∈V.val := by
  obtain ⟨p,vp,conf⟩ := exposed U hd l w
  obtain ⟨V,adj,res⟩ := exact_swap U hd vp conf
  have miss : (0,p)∉U.val := fun h => U.prop.2.1 _ h _ hd ((conf d hd).mpr rfl)
  obtain ⟨size,rawEq⟩ := tally_swap hd miss res
  simp only [if_pos l,Fin.val_zero,ne_self_iff_false,if_false,add_zero] at rawEq
  refine ⟨V,adj,by omega,size,?_⟩
  intro z hz ne
  rw [res]
  exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,hz⟩)

theorem greedy {n : ℕ} [NeZero n] (U : Tri n) (h : 0<raw U) :
    ∃ V : Tri n, (assoc n).Adj U V ∧ raw V<raw U ∧ V.val.card=U.val.card := by
  let R := U.val.filter (fun d => d.1.val≠0)
  have nonempty : R.Nonempty := Finset.card_pos.mp h
  obtain ⟨d,hd,w⟩ := Finset.exists_max_image R (fun z => z.2.val-z.1.val) nonempty
  obtain ⟨du,ld⟩ := Finset.mem_filter.mp hd
  obtain ⟨V,hv,hr,hc,_⟩ := do_spoke U du ld (fun z hz l => w z (Finset.mem_filter.mpr ⟨hz,l⟩))
  exact ⟨V,hv,hr,hc⟩

theorem uniform {n : ℕ} [NeZero n] (U : Tri n) : U.val.card=(fan n).card := by
  induction h : raw U using Nat.strong_induction_on generalizing U with
  | h r ih =>
    by_cases z : raw U=0
    · rw [only_spokes U z]
    · obtain ⟨V,_,small,hc⟩ := greedy U (by omega)
      exact hc.symm.trans (ih (raw V) (by omega) V rfl)

theorem equal_of_included {n : ℕ} (U V : Tri n) (sub : U.val ⊆ V.val) : U=V := by
  apply Subtype.ext
  apply Finset.Subset.antisymm sub
  intro d hd
  by_contra miss
  obtain ⟨e,he,hc⟩ := U.prop.2.2 d (V.prop.1 d hd) miss
  exact V.prop.2.1 d hd e (sub he) hc

theorem keep_ear {n : ℕ} [NeZero n] {j l r : Fin n} (hl : l.val+1=j.val)
    (hr : j.val+1=r.val) (_hj : IsDiag n (0,j)) (T : Tri n)
    (target : T.val=insert (l,r) ((fan n).erase (0,j)))
    (U : Tri n) (ne : U≠T) (ear : (l,r)∈U.val) :
    ∃ V, (assoc n).Adj U V ∧ (l,r)∈V.val ∧ raw V<raw U := by
  let R := (U.val.filter (fun z => z.1.val≠0)).erase (l,r)
  have ex : R.Nonempty := by
    by_contra none
    apply ne
    apply equal_of_included U T
    intro z hz
    rw [target]
    by_cases e : z=(l,r)
    · exact e ▸ Finset.mem_insert_self ..
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_erase.mpr
      have zero : z.1.val=0 := by
        by_contra nz
        exact none ⟨z,Finset.mem_erase.mpr ⟨e,Finset.mem_filter.mpr ⟨hz,nz⟩⟩⟩
      refine ⟨?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,U.prop.1 z hz,zero⟩⟩
      intro eq
      have cross := (crosses_short j l r hl hr (U.prop.1 z hz)).mpr (Or.inr (by rw [eq]))
      exact U.prop.2.1 (l,r) ear z hz cross
  obtain ⟨d,hd,w⟩ := Finset.exists_max_image R (fun z => z.2.val-z.1.val) ex
  obtain ⟨ed,hd'⟩ := Finset.mem_erase.mp hd
  obtain ⟨du,ld⟩ := Finset.mem_filter.mp hd'
  have global (z) (hz : z∈U.val) (nz : z.1.val≠0) : z.2.val-z.1.val ≤ d.2.val-d.1.val := by
    by_cases e : z=(l,r)
    · subst z
      have len := (U.prop.1 d du).1
      change r.val-l.val ≤ d.2.val-d.1.val
      omega
    · exact w z (Finset.mem_erase.mpr ⟨e,Finset.mem_filter.mpr ⟨hz,nz⟩⟩)
  obtain ⟨V,hv,hr,_,keep⟩ := do_spoke U du ld global
  exact ⟨V,hv,keep _ ear ed.symm,hr⟩

theorem add_ear {n : ℕ} [NeZero n] {j l r : Fin n} (hl : l.val+1=j.val)
    (hr : j.val+1=r.val) (hj : IsDiag n (0,j)) (U : Tri n)
    (miss : (0,j)∉U.val) (one : deg j U=1) :
    ∃ V, (assoc n).Adj U V ∧ (l,r)∈V.val ∧ raw V≤raw U := by
  obtain ⟨d,equal⟩ := Finset.card_eq_one.mp one
  have dmem : d∈U.val.filter (fun z => z.1=j ∨ z.2=j) := equal ▸ Finset.mem_singleton_self _
  obtain ⟨du,hit⟩ := Finset.mem_filter.mp dmem
  have nz : d.1.val≠0 := by
    intro z
    have hz : d.1=0 := Fin.ext z
    have jnz : j.val≠0 := by have := hj.1; simp only [Fin.val_zero] at this; omega
    rcases hit with h | h
    · exact jnz (h ▸ z)
    · exact miss ((Prod.ext hz h : d=(0,j)) ▸ du)
  have len := not_leftzero hl hj
  have val : IsDiag n (l,r) := by change l.val+2 ≤ r.val ∧ ¬(l.val=0 ∧ r.val+1=n); omega
  have conf (z) (hz : z∈U.val) : Crosses (l,r) z ↔ z=d := by
    rw [crosses_short j l r hl hr (U.prop.1 z hz)]
    constructor
    · intro hit
      have hz' : z∈U.val.filter (fun q => q.1=j ∨ q.2=j) := Finset.mem_filter.mpr ⟨hz,hit⟩
      exact Finset.mem_singleton.mp (equal ▸ hz')
    · rintro rfl
      exact hit
  obtain ⟨V,hv,res⟩ := exact_swap U du val conf
  have om : (l,r)∉U.val := fun h => U.prop.2.1 _ h _ du ((conf d du).mpr rfl)
  have t := (tally_swap du om res).2
  simp only [if_pos nz,if_pos len] at t
  exact ⟨V,hv,res ▸ Finset.mem_insert_self ..,by omega⟩

end EarDistance
