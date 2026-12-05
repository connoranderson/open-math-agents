import Exchange

open OMA.S_mo_511219
open scoped Classical
namespace EarDistance

theorem cross_sym {n : ℕ} {x y : Fin n × Fin n} (h : Crosses x y) : Crosses y x :=
  h.symm

theorem side_cut {n : ℕ} [NeZero n] {d e g : Fin n × Fin n} {j : Fin n}
    (hd : d.1.val=0) (hit : e.1=j ∨ e.2=j) (h : Crosses d e)
    (hg : Crosses (0,j) g) : Crosses d g ∨ Crosses e g := by
  rcases d with ⟨a,b⟩
  rcases e with ⟨c,f⟩
  rcases g with ⟨u,v⟩
  simp only [Crosses, Fin.lt_def, Fin.val_zero, Fin.ext_iff] at *
  omega

theorem lip_of_size {n : ℕ} [NeZero n] (U V : Tri n) (ad : (assoc n).Adj U V)
    (eqc : U.val.card=V.val.card) :
    raw V ≤ raw U+1 ∧ ∀ j : Fin n, IsDiag n (0,j) → score j V ≤ score j U+1 := by
  let B := U.val ∩ V.val
  have h := Finset.card_sdiff_comm eqc
  obtain ⟨ne,one | one⟩ := (SimpleGraph.fromRel_adj _ _ _).mp ad <;>
    change _ = 1 at one
  all_goals
    have oneU : (U.val \ V.val).card=1 := by omega
    have oneV : (V.val \ U.val).card=1 := by omega
    obtain ⟨d,hd⟩ := Finset.card_eq_one.mp oneU
    obtain ⟨e,he⟩ := Finset.card_eq_one.mp oneV
    have dmem : d ∈ U.val \ V.val := hd ▸ Finset.mem_singleton_self d
    have emem : e ∈ V.val \ U.val := he ▸ Finset.mem_singleton_self e
    obtain ⟨du,dv⟩ := Finset.mem_sdiff.mp dmem
    obtain ⟨ev,eu⟩ := Finset.mem_sdiff.mp emem
    have hu : U.val=insert d B := by
      change U.val=insert d (U.val ∩ V.val)
      rw [←Finset.singleton_union, ←hd, Finset.sdiff_union_inter]
    have hv : V.val=insert e B := by
      change V.val=insert e (U.val ∩ V.val)
      rw [Finset.inter_comm,←Finset.singleton_union, ←he, Finset.sdiff_union_inter]
    have cross : Crosses d e := by
      obtain ⟨z,hz,hcross⟩ := U.prop.2.2 e (V.prop.1 e ev) eu
      rcases Finset.mem_insert.mp (hu ▸ hz) with rfl | bz
      · exact cross_sym hcross
      · exact False.elim (V.prop.2.1 e ev z (Finset.mem_inter.mp bz).2 hcross)
    apply flip_bound B d e hu hv (fun z => dv (Finset.mem_inter.mp z).2)
      (fun z => eu (Finset.mem_inter.mp z).1) cross
    intro j hj miss _ old
    have no : ¬ (e.1=j ∨ e.2=j) := by
      intro hit
      obtain ⟨g,gu,cg⟩ := U.prop.2.2 (0,j) hj miss
      rcases Finset.mem_insert.mp (hu ▸ gu) with eq | bg
      · subst g
        simp only [Crosses,Fin.lt_def,Fin.val_zero, old] at cg
        omega
      · rcases side_cut old hit cross cg with a | b
        · exact U.prop.2.1 d du g gu a
        · exact V.prop.2.1 e ev g (Finset.mem_inter.mp bg).2 b
    exact ⟨fun h => no (.inl h),fun h => no (.inr h)⟩

end EarDistance
