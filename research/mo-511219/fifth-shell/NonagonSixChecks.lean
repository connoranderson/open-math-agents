import NonagonSixCheck0
import NonagonSixCheck1
import NonagonSixCheck2
import NonagonSixCheck3
import NonagonSixCheck4
import NonagonSixCheck5
import NonagonSixCheck6
import NonagonSixCheck7
import NonagonSixCheck8
import NonagonSixCheck9
import NonagonSixCheck10
import NonagonSixCheck11
import NonagonSixCheck12
import NonagonSixCheck13
import NonagonSixCheck14
import NonagonSixCheck15
import NonagonSixCheck16
import NonagonSixCheck17
import NonagonSixCheck18
import NonagonSixCheck19
import NonagonSixCheck20
import NonagonSixCheck21
import NonagonSixCheck22
import NonagonSixCheck23
import NonagonSixCheck24
import NonagonSixCheck25
import NonagonSixCheck26
namespace PolygonShell.NonagonSix
set_option maxRecDepth 50000
theorem mask_all (r : Fin 27) : ∀j:Fin 429,maskOK r j := by
  fin_cases r
  · exact mask_0
  · exact mask_1
  · exact mask_2
  · exact mask_3
  · exact mask_4
  · exact mask_5
  · exact mask_6
  · exact mask_7
  · exact mask_8
  · exact mask_9
  · exact mask_10
  · exact mask_11
  · exact mask_12
  · exact mask_13
  · exact mask_14
  · exact mask_15
  · exact mask_16
  · exact mask_17
  · exact mask_18
  · exact mask_19
  · exact mask_20
  · exact mask_21
  · exact mask_22
  · exact mask_23
  · exact mask_24
  · exact mask_25
  · exact mask_26
theorem count_all (r : Fin 27) : ∀m:Fin 64,countOK r m := by
  fin_cases r
  · exact count_0
  · exact count_1
  · exact count_2
  · exact count_3
  · exact count_4
  · exact count_5
  · exact count_6
  · exact count_7
  · exact count_8
  · exact count_9
  · exact count_10
  · exact count_11
  · exact count_12
  · exact count_13
  · exact count_14
  · exact count_15
  · exact count_16
  · exact count_17
  · exact count_18
  · exact count_19
  · exact count_20
  · exact count_21
  · exact count_22
  · exact count_23
  · exact count_24
  · exact count_25
  · exact count_26
theorem class_all (r : Fin 27) : classOK r := by
  fin_cases r
  · exact class_0
  · exact class_1
  · exact class_2
  · exact class_3
  · exact class_4
  · exact class_5
  · exact class_6
  · exact class_7
  · exact class_8
  · exact class_9
  · exact class_10
  · exact class_11
  · exact class_12
  · exact class_13
  · exact class_14
  · exact class_15
  · exact class_16
  · exact class_17
  · exact class_18
  · exact class_19
  · exact class_20
  · exact class_21
  · exact class_22
  · exact class_23
  · exact class_24
  · exact class_25
  · exact class_26
end PolygonShell.NonagonSix
