import Quad

open OMA.S_mo_511219
open scoped Classical
namespace EarDistance

theorem exact_swap {n : ℕ} (U : Tri n)
    {d f : Fin n × Fin n} (hd : d∈U.val) (vf : IsDiag n f)
    (conflict : ∀ z∈U.val, Crosses f z ↔ z=d) :
    ∃ V : Tri n, (assoc n).Adj U V ∧ V.val=insert f (U.val.erase d) := by
  classical
  let A := insert f (U.val.erase d)
  have fin : f∉U.val := fun hf => U.prop.2.1 f hf d hd ((conflict d hd).mpr rfl)
  have ne : d≠f := fun e => fin (e ▸ hd)
  have va : ∀ z∈A, IsDiag n z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact vf
    · exact U.prop.1 _ (Finset.mem_of_mem_erase h)
  have nc : ∀ z∈A, ∀ w∈A, ¬Crosses z w := by
    intro z hz w hw
    rcases Finset.mem_insert.mp hz with e | bz <;> rcases Finset.mem_insert.mp hw with e' | bw
    · subst z; subst w; simp [Crosses]
    · subst z; exact fun hc => (Finset.mem_erase.mp bw).1 ((conflict w (Finset.mem_of_mem_erase bw)).mp hc)
    · subst w; exact fun hc => (Finset.mem_erase.mp bz).1 ((conflict z (Finset.mem_of_mem_erase bz)).mp (cross_sym hc))
    · exact U.prop.2.1 _ (Finset.mem_of_mem_erase bz) _ (Finset.mem_of_mem_erase bw)
  have full : ∀ g, IsDiag n g → g∉A → ∃ h∈A, Crosses g h := by
    intro g vg miss
    have gf : g≠f := by intro eq; exact miss (eq ▸ Finset.mem_insert_self ..)
    have oldcross := (conflict d hd).mpr rfl
    by_cases gd : g=d
    · subst g
      exact ⟨f,Finset.mem_insert_self ..,cross_sym oldcross⟩
    have gu : g∉U.val := fun h => miss (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨gd,h⟩))
    obtain ⟨o,ou,co⟩ := U.prop.2.2 g vg gu
    by_cases od : o=d
    · subst o
      obtain ⟨h,ch,nd,nhd,covers⟩ := barrier (cross_sym oldcross) co gf
      have hin : h∈U.val := by
        by_contra out
        obtain ⟨z,hz,hcross⟩ := U.prop.2.2 h (valid_of_cross (cross_sym ch)) out
        rcases covers z hcross with old | fresh
        · exact U.prop.2.1 d hd z hz old
        · exact nhd ((conflict z hz).mp fresh ▸ hcross)
      exact ⟨h,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨nd,hin⟩),ch⟩
    · exact ⟨o,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨od,ou⟩),co⟩
  let V : Tri n := ⟨A,va,nc,full⟩
  have hv : V.val=A := rfl
  refine ⟨V,?_,hv⟩
  have fd : U.val \ V.val={d} := by
    ext z
    by_cases e : z=d
    · subst z
      simp [hv,A,hd,ne]
    · simp [hv,A,e]
      tauto
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨?_,Or.inl ?_⟩
  · intro eq
    have fmem : f∈V.val := by simp [hv,A]
    exact fin (eq ▸ fmem)
  · rw [fd]
    simp

end EarDistance
