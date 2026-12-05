import SharpGeneralPosition
import SevenNonunitYield
import Erdos827Bound.FanResidues

/-! Direct numerical consequences of the sharp seven-magnitude theorem. -/
open Finset EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine ConicGrowth

namespace SharpHyperbola.OneSide

theorem nonunit_twenty_five (S : Finset Plane)
    (size : 25≤S.card) (curve : ∀ p∈S,p 0*p 1=1) (safe : Safe S) :
    1904≤(distinctFives S).card :=
  nonunit_25 Signed.SevenMix.magnitude_seven S size curve safe

theorem one_branch_twenty_five (T : Finset ℝ) (sz : 25≤T.card)
    (nz : ∀t∈T,t≠0) (gp : NoFourConcyclic (T.image point : Set Plane))
    (side : (∀ t∈T,0≤t) ∨ (∀ t∈T,t<0)) : 3102≤(distinctFives (T.image point)).card :=
  on_branch_25 Signed.SevenMix.magnitude_seven T sz nz gp side

end SharpHyperbola.OneSide

namespace ErdosThirtySeven

theorem repeated_quartets_37 {X : Finset Plane}
    (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) (minimum : heavyCount X=57) :
    2647*deficiency X+1698*repeatedQuartets X≤33408 ∧ repeatedQuartets X≤19 :=
  extremal_repetition_thirteen SharpHyperbola.least_general_position_threshold.1 sz gp bad minimum

theorem long_light_links_37 {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) (minimum : heavyCount X=57) :
    954 ≤ ∑a∈X,(longLight X a).card ∧ ∃a∈X,26 ≤ (longLight X a).card :=
  extremal_long_thirteen SharpHyperbola.least_general_position_threshold.1 sz gp bad minimum

theorem regular_light_links_37 {X : Finset Plane}
    (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane))
    (bad : ¬∃Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y) (minimum : heavyCount X=57) :
    irregularCount X≤75 ∧ 916≤∑a∈X,(regularLong X a).card ∧ ∃a∈X,25≤(regularLong X a).card :=
  extremal_regular_long SharpHyperbola.least_general_position_threshold.1 sz gp bad minimum

end ErdosThirtySeven
