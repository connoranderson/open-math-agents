import HullCharge
import LinkComponentSlack

/-! Short dense radius components forced in a possible 57-site counterexample. -/

namespace HullFiftySeven

theorem large_degree_cost (d : Fin 55) (h : 9 ≤ d.val) : 435 ≤ penalty d.val := by
  revert d
  decide +kernel

/-- Overlong components and strict edge loss each pay at least one incidence. -/
theorem exceptional_cost (d : Fin 55) (loss : ℕ) (h : 9 ≤ d.val ∨ 0 < loss) :
    435 ≤ penalty d.val + 435 * (loss:ℤ) := by
  have := penalty_nonnegative d
  rcases h with h|h
  · have := large_degree_cost d h
    omega
  · omega

theorem saturated_count {D q : ℤ} (hD : D ≤ 43092)
    (budget : 870 * 4187106 + 435 * (87780-q) ≤ 3 * (11094*D+25500*29260)) :
    19285+76*(43092-D) ≤ q := by omega

theorem path_class_fraction {m paths edges : ℤ} (hm : m + paths = 56)
    (noncycle : 1 ≤ paths) (h : edges+paths ≤ 10) : 55*edges ≤ 9*m := by omega

/-- The 3-cycle and 4-cycle losses and all path components are removed from
the pool of potentially tight short-component incidences. -/
theorem medium_cycles_required {D q path triangle quad medium surplus : ℤ}
    (hD : D ≤ 43092) (qs : 19285+76*(43092-D) ≤ q)
    (split : q ≤ path+triangle+quad+medium) (hp : path ≤ 14364)
    (ex : surplus ≤ 43092-D) (hp3 : 5*triangle ≤ 12*surplus)
    (hp4 : quad ≤ 32*surplus) :
    4921+41*(43092-D) ≤ medium := by omega

theorem one_cycle_fraction {m paths kept : ℤ} (hm : m+paths=56)
    (nonneg : 0 ≤ paths) (h : kept+paths ≤ 10) : 56*kept ≤ 10*m := by omega

theorem additional_cycles_required {D q kept triangle quad extra surplus : ℤ}
    (hD : D ≤ 43092) (qs : 19285+76*(43092-D) ≤ q)
    (split : q ≤ kept+triangle+quad+extra) (hk : kept ≤ 15675)
    (ex : surplus ≤ 43092-D) (h3 : 5*triangle ≤ 12*surplus)
    (h4 : quad ≤ 32*surplus) :
    3610+41*(43092-D) ≤ extra := by omega

end HullFiftySeven

#print axioms HullFiftySeven.exceptional_cost
#print axioms HullFiftySeven.saturated_count
#print axioms HullFiftySeven.path_class_fraction
#print axioms HullFiftySeven.medium_cycles_required

#print axioms HullFiftySeven.additional_cycles_required
