import Shape

open OMA.S_mo_511219
open scoped Classical
namespace EarDistance

theorem exposed {n : ℕ} [NeZero n] (U : Tri n) {d : Fin n × Fin n}
    (mem : d∈U.val) (left : d.1.val≠0)
    (wide : ∀ z∈U.val, z.1.val≠0 → z.2.val-z.1.val ≤ d.2.val-d.1.val) :
    ∃ p : Fin n, IsDiag n (0,p) ∧ ∀ z∈U.val, Crosses (0,p) z ↔ z=d := by
  have len := (U.prop.1 d mem).1
  let smaller := U.val.filter (fun z => z.1=d.1 ∧ z.2.val<d.2.val)
  have pick : ∃ p : Fin n, d.1.val<p.val ∧ p.val<d.2.val ∧
      (p.val=d.1.val+1 ∨ (d.1,p)∈U.val) ∧
      ∀ z∈smaller, z.2.val ≤ p.val := by
    by_cases ex : smaller.Nonempty
    · obtain ⟨z,hz,top⟩ := Finset.exists_max_image smaller (fun z => z.2.val) ex
      obtain ⟨inU,hl,hr⟩ := Finset.mem_filter.mp hz
      have l := (U.prop.1 z inU).1
      have fst : z.1.val=d.1.val := congrArg Fin.val hl
      refine ⟨z.2,by omega,hr,.inr ?_,top⟩
      simpa only [←hl,Prod.mk.eta] using inU
    · let p : Fin n := ⟨d.1.val+1,by have := d.2.isLt; omega⟩
      refine ⟨p,by dsimp [p]; omega,by dsimp [p]; omega,.inl rfl,?_⟩
      intro z hz
      exact False.elim (ex ⟨z,hz⟩)
  obtain ⟨p,lo,hi,edge,top⟩ := pick
  have vp : IsDiag n (0,p) := by
    change 0+2 ≤ p.val ∧ ¬(0=0 ∧ p.val+1=n)
    have := d.2.isLt
    omega
  refine ⟨p,vp,?_⟩
  intro z hz
  constructor
  · intro cross
    have c : 0<z.1.val ∧ z.1.val<p.val ∧ p.val<z.2.val := by
      simp only [Crosses,Fin.lt_def,Fin.val_zero] at cross
      omega
    have w := wide z hz (by omega)
    have nc := U.prop.2.1 d mem z hz
    simp only [Crosses,Fin.lt_def] at nc
    have eq1 : z.1.val=d.1.val := by
      by_cases h : z.1.val ≤ d.1.val
      · omega
      · rcases edge with near | onEdge
        · omega
        · have e := U.prop.2.1 (d.1,p) onEdge z hz
          simp only [Crosses,Fin.lt_def] at e
          omega
    have eq2 : z.2.val=d.2.val := by
      by_cases less : z.2.val<d.2.val
      · have t := top z (Finset.mem_filter.mpr ⟨hz,Fin.ext eq1,less⟩)
        omega
      · omega
    exact Prod.ext (Fin.ext eq1) (Fin.ext eq2)
  · rintro rfl
    simp only [Crosses,Fin.lt_def,Fin.val_zero]
    omega

end EarDistance
