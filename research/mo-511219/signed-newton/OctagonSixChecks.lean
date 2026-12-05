import OctagonSixBlock0
import OctagonSixBlock1
import OctagonSixBlock2
import OctagonSixBlock3
import OctagonSixBlock4
import OctagonSixBlock5
import OctagonSixBlock6
import OctagonSixBlock7
import OctagonSixBlock8
import OctagonSixBlock9
import OctagonSixBlock10
namespace PolygonShell.OctagonSix
theorem checked (i : Fin 132) : cert i := by
  apply Octagon.cover cert _ i
  intro b;fin_cases b
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4
  · exact checked_5
  · exact checked_6
  · exact checked_7
  · exact checked_8
  · exact checked_9
  · exact checked_10
end PolygonShell.OctagonSix
