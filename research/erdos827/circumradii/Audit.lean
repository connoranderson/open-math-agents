import QuartetRigidity
import QuartetSimilarities
import FourComplete
import SevenMixedQ15
import SevenMixedQ25
import SevenMixedQ27
import SevenMixedQ34
import SevenMixedAt59
import SevenMixedAt60
import SevenConsequences
import SevenMixed13
import TwelveObstruction
import Erdos827Bound.EvenConic
import Erdos827Bound.HeavyDeficiency
import Erdos827Bound.AggregateYield
import SharpThreshold
import Erdos827Bound.GPEightYield
import NineConsequences
import Erdos827Bound.ElevenDouble
import Erdos827Bound.HeavySaturation
import Erdos827Bound.LargeConicYield
import ThirteenResult
import EightResult
import Erdos827Bound.ConicYieldDensity
import Erdos827Bound.Frontier37
import Erdos827Bound.HeavyTail
import ConicCap16
import ConicCap14
import OneHeavy37
import RainbowAmplification
import Erdos827Bound.Multiple
import SixtyFull
import TenObstruction
import ConicTwentyFive
import HyperbolaPencil

/-! Kernel axiom audit for the geometric constructions and counting bound. -/
#print axioms HyperbolaTen.configuration_bad
#print axioms HyperbolaTen.eleven_le_n_five
#print axioms Erdos827Bound.n_five_le_sixty_two
#print axioms RectangularCircumradii.seven_good
#print axioms RectangularCircumradii.twenty_five_on_hyperbola
#print axioms CircumradiusCycles.cycleApex_count
#print axioms ErdosSixty.rainbow_sixty
#print axioms ErdosSixty.n_five_le_sixty
#print axioms JohnsonNine.exists_downward
#print axioms JohnsonNine.finite_shifted
#print axioms JohnsonNine.expansion
#print axioms ErdosFiftyNine.rainbow_fifty_nine
#print axioms ErdosFiftyNine.n_five_le_fifty_nine
#print axioms ErdosFiftyNine.at_least_two_rainbows
#print axioms ErdosFiftyNine.at_least_three_rainbows
#print axioms RectangularCircumradii.High.seven_good
#print axioms RectangularCircumradii.twenty_one_on_hyperbola
#print axioms ConicNineteen.nineteen_on_hyperbola
#print axioms CircumradiusCycles.cycleApex_count14
#print axioms ErdosThirtySeven.low_excess
#print axioms ErdosThirtySeven.rainbow_of_one_heavy
#print axioms ManyOnConic.fifteen_at_59
#print axioms ManyOnConic.seventeen_at_60
#print axioms ManyOnConic.rainbow_density
#print axioms ErdosThirtySeven.frontier_of_no_rainbow
#print axioms ErdosThirtySeven.heavy_of_no_rainbow
#print axioms ErdosThirtySeven.tail_of_no_rainbow
#print axioms RectangularCircumradii.Signed.Eight.magnitude_eight
#print axioms RectangularCircumradii.Signed.Eight.hyperbola_fifteen
#print axioms ConicYield.ninetysix_at_59
#print axioms ConicYield.rainbow_density
#print axioms ConicYield.one_hundred_five_at_60
#print axioms RectangularCircumradii.Signed.Nine.magnitude_nine
#print axioms NineCircumradii.seventeen_on_hyperbola
#print axioms NineCircumradii.at_59
#print axioms NineCircumradii.at_60
#print axioms ConicExtent.at_37
#print axioms ConicExtent.at_59
#print axioms ConicExtent.eighteen_hundred_sixty_eight_at_60
#print axioms RectangularCircumradii.Signed.Eight.hyperbola_thirteen_eight
#print axioms SharpHyperbola.least_point_threshold
#print axioms SharpHyperbola.least_magnitude_threshold
#print axioms RectangularCircumradii.CounterEight.sixteen_witness
#print axioms RectangularCircumradii.Signed.GPEight.rainbow_of_eight_magnitudes
#print axioms RectangularCircumradii.Signed.GPEight.eight_dichotomy
#print axioms GPMagnitude.at_25_on_conic
#print axioms GPMagnitude.at_59
#print axioms GPMagnitude.at_60
#print axioms GPMagnitude.at_37
#print axioms GPMagnitude.heavy_apices_at_37
#print axioms HyperbolaPasch.twelve_point_obstruction
#print axioms HyperbolaPasch.thirteen_le_n_five
#print axioms GPMagnitude.at_34_on_conic
#print axioms GPMagnitude.at_60_direct
#print axioms ErdosThirtySeven.heavy_saturation_tradeoff
#print axioms ErdosThirtySeven.extremal_fifty_seven
#print axioms FanStability.at_59_aggregate
#print axioms RectangularCircumradii.Signed.SevenMix.magnitude_seven
#print axioms RectangularCircumradii.Signed.SevenMix.hyperbola_thirteen
#print axioms SharpHyperbola.least_general_position_threshold
#print axioms SharpHyperbola.least_nonunit_magnitude_threshold
#print axioms SharpHyperbola.OneSide.nonunit_twenty_five
#print axioms SharpHyperbola.OneSide.one_branch_twenty_five
#print axioms ErdosThirtySeven.repeated_quartets_37
#print axioms ErdosThirtySeven.long_light_links_37
#print axioms ErdosThirtySeven.regular_light_links_37
#print axioms SharpHyperbola.Mixed.thirteen
#print axioms SharpHyperbola.Mixed.quadratic13
#print axioms SharpHyperbola.Mixed.quadratic15
#print axioms SharpHyperbola.Mixed.quadratic25
#print axioms SharpHyperbola.Mixed.quadratic26
#print axioms SharpHyperbola.Mixed.quadratic27
#print axioms SharpHyperbola.Mixed.quadratic33
#print axioms SharpHyperbola.Mixed.quadratic34
#print axioms SharpHyperbola.Mixed.at59
#print axioms SharpHyperbola.Mixed.at60
#print axioms SevenDirections.Certified.excluded
#print axioms SevenDirections.n_four_exact
#print axioms SevenDirections.weak_n_four_exact

#print axioms HyperbolaQuartets.minimum_normalized
#print axioms HyperbolaQuartets.minimum_quadratic

#print axioms HyperbolaQuartets.optimizer_iff
#print axioms HyperbolaQuartets.second_minimum
#print axioms HyperbolaQuartets.seven_second
