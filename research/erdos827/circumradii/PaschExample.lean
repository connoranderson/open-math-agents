import PaschRoots

/-! Six separated squared parameters with four equal-radius triples on the Pasch configuration. -/
open RectangularCircumradii
namespace HyperbolaPasch
private def lo : Fin 6 → ℚ := ![1/3,1/4,12,15,1/5,54/5]
private def hi : Fin 6 → ℚ := ![1/3,1/4,13,16,1/5,109/10]
private theorem positive_lo : ∀ i, 0 < lo i := by decide +kernel
private theorem disjoint_ranges : ∀ i j, i≠j → hi i<lo j ∨ hi j<lo i := by decide +kernel
private theorem four_ranges : ∀ a b c d,
    hi a*hi b*hi c*hi d<1 ∨ 1<lo a*lo b*lo c*lo d := by
  set_option maxRecDepth 30000 in
  set_option maxHeartbeats 0 in decide +kernel

theorem six_parameters : ∃ x : Fin 6 → ℝ,
    (∀ i, 0 < x i) ∧ Function.Injective x ∧
    (∀ a b c d, x a*x b*x c*x d≠1) ∧
    F (x 0) (x 1) (x 4)=F (x 0) (x 2) (x 5) ∧
    F (x 0) (x 1) (x 4)=F (x 1) (x 3) (x 5) ∧
    F (x 0) (x 1) (x 4)=F (x 2) (x 3) (x 4) := by
  obtain ⟨u,v,t,lu,hu,lv,hv,lt,ht,eu,ev,ec⟩ := pasch_intervals
  let x : Fin 6 → ℝ := ![1/3,1/4,u,v,1/5,t]
  have bounds (i : Fin 6) : (lo i:ℝ)≤x i ∧ x i≤(hi i:ℝ) := by
    fin_cases i <;> norm_num [lo,hi,x,left,right] at * <;> constructor <;> linarith
  have pos (i : Fin 6) : 0<x i := (show 0<(lo i:ℝ) by exact_mod_cast positive_lo i).trans_le (bounds i).1
  have inj : Function.Injective x := by
    intro i j eq
    by_contra ne
    rcases disjoint_ranges i j ne with h|h
    · have z : (hi i:ℝ)<lo j := by exact_mod_cast h
      linarith [(bounds i).2,(bounds j).1]
    · have z : (hi j:ℝ)<lo i := by exact_mod_cast h
      linarith [(bounds j).2,(bounds i).1]
  have none (a b c d : Fin 6) : x a*x b*x c*x d ≠ 1 := by
    have pa := pos a
    have pb := pos b
    have pc := pos c
    have pd := pos d
    have lb (i : Fin 6) : 0 < (lo i:ℝ) := by exact_mod_cast positive_lo i
    have pla := lb a
    have plb := lb b
    have plc := lb c
    have pld := lb d
    have ub (i : Fin 6) : 0 < (hi i:ℝ) := (pos i).trans_le (bounds i).2
    have pua := ub a
    have pub := ub b
    have puc := ub c
    have pud := ub d
    rcases four_ranges a b c d with h|h
    · apply ne_of_lt
      have z : (hi a:ℝ)*hi b*hi c*hi d<1 := by exact_mod_cast h
      apply lt_of_le_of_lt _ z
      gcongr <;> first | exact (bounds _).2 | positivity
    · apply ne_of_gt
      have z : 1<(lo a:ℝ)*lo b*lo c*lo d := by exact_mod_cast h
      apply lt_of_lt_of_le z
      gcongr <;> first | exact (bounds _).1 | positivity
  have base : F (1/3) (1/4) (1/5)=364/5 := by norm_num [F,h]
  exact ⟨x,pos,inj,none,base.trans eu.symm,base.trans ev.symm,base.trans ec.symm⟩
end HyperbolaPasch
