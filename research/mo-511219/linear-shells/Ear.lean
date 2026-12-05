import OMAReductions.R_mo_511219_R1

open OMA.S_mo_511219
namespace EarDistance

theorem crosses_short {n : ℕ} (j l r : Fin n) (hl : l.val+1=j.val) (hr : j.val+1=r.val)
    {d : Fin n × Fin n} (hd : IsDiag n d) :
    Crosses (l,r) d ↔ d.1=j ∨ d.2=j := by
  rcases d with ⟨a,b⟩
  simp only [Crosses, IsDiag, Fin.lt_def, Fin.ext_iff] at hd ⊢
  omega

theorem no_incident {n : ℕ} [NeZero n] (j l r : Fin n) (hl : l.val+1=j.val)
    (hr : j.val+1=r.val) (hj : IsDiag n (0,j)) (U : Tri n) :
    (l,r) ∈ U.val ↔ (U.val.filter (fun d => d.1=j ∨ d.2=j)).card=0 := by
  classical
  have short : IsDiag n (l,r) := by
    have := hj.1
    change l.val+2 ≤ r.val ∧ ¬(l.val=0 ∧ r.val+1=n)
    simp only [Fin.val_zero] at this
    omega
  rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  constructor
  · intro ear d hd hit
    exact U.prop.2.1 _ ear d hd ((crosses_short j l r hl hr (U.prop.1 d hd)).mpr hit)
  · intro h
    by_contra miss
    obtain ⟨d,hd,hd'⟩ := U.prop.2.2 (l,r) short miss
    exact h hd ((crosses_short j l r hl hr (U.prop.1 d hd)).mp hd')

end EarDistance
