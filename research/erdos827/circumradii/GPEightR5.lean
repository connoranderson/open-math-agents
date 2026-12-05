import GPEightR4

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.GPEight

open RectangularCircumradii.Signed.Nine (nonunit_five good_seven_boundary shared_equal)
open RectangularCircumradii.Signed.Eight (strict_cross lt_prod neg_eq_left neg_eq_right neg_trans neg_total)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c107456 (m : Model) : m.v 47 = m.v 231 → ¬ m.v 166 ≤ m.v 159 → ¬ m.v 159 = m.v 166 → m.v 30 ≤ m.v 23 → 1 < m.q 166 → 1 < m.q 229 → False := by
  intro p2013 n3562 n3566 p3298 p161 p300
  have p102 : m.v 93 ≤ m.v 13 := Classical.byContradiction (fun tmp => c107348 m tmp)
  have p529 : m.v 38 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107086 m tmp)
  have p255 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107314 m tmp)
  have p3610 : m.v 165 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107116 m tmp)
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  have p3622 : m.v 166 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107206 m tmp)
  have p976 : m.v 175 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107197 m tmp)
  have p978 : m.v 174 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107198 m tmp)
  have n541 : ¬ m.v 55 ≤ m.v 47 := (fun tmp => c107077 m tmp)
  have p544 : m.v 46 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107143 m tmp)
  have n3147 : ¬ m.v 167 = m.v 247 := (fun tmp => c107261 m tmp)
  have n3184 : ¬ m.v 166 = m.v 247 := (fun tmp => c107262 m tmp)
  have n3172 : ¬ m.v 158 = m.v 311 := (fun tmp => c107271 m tmp)
  have n3135 : ¬ m.v 159 = m.v 311 := (fun tmp => c107267 m tmp)
  have n517 : ¬ m.q 311 = 1 := (fun tmp => c107037 m tmp)
  have n3258 : ¬ m.v 174 = m.v 247 := (fun tmp => c107264 m tmp)
  have n3246 : ¬ m.v 158 = m.v 375 := (fun tmp => c107272 m tmp)
  have n3221 : ¬ m.v 175 = m.v 247 := (fun tmp => c107263 m tmp)
  have n3209 : ¬ m.v 159 = m.v 375 := (fun tmp => c107268 m tmp)
  have n908 : ¬ m.q 1271 = 1 := (fun tmp => c107236 m tmp)
  have n3627 : ¬ m.v 166 = m.v 175 := (fun tmp => c107190 m tmp)
  have n3615 : ¬ m.v 165 = m.v 183 := (fun tmp => c107115 m tmp)
  have n3443 : ¬ m.v 166 = m.v 303 := (fun tmp => c107207 m tmp)
  have n3431 : ¬ m.v 165 = m.v 311 := (fun tmp => c107180 m tmp)
  have n3406 : ¬ m.v 174 = m.v 303 := (fun tmp => c107210 m tmp)
  have n3394 : ¬ m.v 165 = m.v 375 := (fun tmp => c107181 m tmp)
  have n3369 : ¬ m.v 174 = m.v 311 := (fun tmp => c107211 m tmp)
  have n3357 : ¬ m.v 166 = m.v 375 := (fun tmp => c107204 m tmp)
  have n3320 : ¬ m.v 167 = m.v 375 := (fun tmp => c107177 m tmp)
  have n3332 : ¬ m.v 175 = m.v 311 := (fun tmp => c107175 m tmp)
  have n952 : ¬ m.q 1335 = 1 := (fun tmp => c107097 m tmp)
  have n967 : ¬ m.q 1399 = 1 := (fun tmp => c107153 m tmp)
  have n937 : ¬ m.q 1327 = 1 := (fun tmp => c107047 m tmp)
  have p395 : 1 < m.q 741 := Classical.byContradiction (fun tmp => c822 m p300 tmp)
  have p689 : 1 < m.q 1253 := Classical.byContradiction (fun tmp => c1462 m p395 tmp)
  have p704 : 1 < m.q 1254 := Classical.byContradiction (fun tmp => c1786 m p689 tmp)
  have p734 : 1 < m.q 1262 := Classical.byContradiction (fun tmp => c1816 m p704 tmp)
  have p779 : 1 < m.q 1326 := Classical.byContradiction (fun tmp => c1878 m p734 tmp)
  have n930 : ¬ m.v 174 ≤ m.v 166 := (fun tmp => c1987 m p779 tmp)
  have p931 : m.v 166 ≤ m.v 174 := Classical.byContradiction (fun tmp => neg_total tmp n930)
  have n881 : ¬ m.v 238 ≤ m.v 174 := (fun tmp => c1881 m p734 tmp)
  have p882 : m.v 174 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_total tmp n881)
  have p3104 : m.v 166 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_trans p931 p882 tmp)
  have n3451 : ¬ m.v 238 ≤ m.v 159 := (fun tmp => neg_trans p3104 tmp n3562)
  have n3455 : ¬ m.v 159 = m.v 238 := (fun tmp => neg_eq_right tmp n3451)
  have n853 : ¬ m.v 230 ≤ m.v 166 := (fun tmp => c1819 m p704 tmp)
  have p854 : m.v 166 ≤ m.v 230 := Classical.byContradiction (fun tmp => neg_total tmp n853)
  have n3414 : ¬ m.v 230 ≤ m.v 159 := (fun tmp => neg_trans p854 tmp n3562)
  have n3418 : ¬ m.v 159 = m.v 230 := (fun tmp => neg_eq_right tmp n3414)
  have n3599 : ¬ m.v 174 ≤ m.v 159 := (fun tmp => neg_trans p931 tmp n3562)
  have n3603 : ¬ m.v 159 = m.v 174 := (fun tmp => neg_eq_right tmp n3599)
  have p3561 : m.v 159 ≤ m.v 166 := Classical.byContradiction (fun tmp => neg_total tmp n3562)
  have p316 : 1 < m.q 230 := Classical.byContradiction (fun tmp => c824 m p300 tmp)
  have p332 : 1 < m.q 231 := Classical.byContradiction (fun tmp => c858 m p316 tmp)
  have n432 : ¬ m.v 39 ≤ m.v 31 := (fun tmp => c903 m p332 tmp)
  have p433 : m.v 31 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total tmp n432)
  have p177 : 1 < m.q 167 := Classical.byContradiction (fun tmp => c658 m p161 tmp)
  have n333 : ¬ m.v 167 ≤ m.v 39 := (fun tmp => c693 m p177 tmp)
  have p334 : m.v 39 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total tmp n333)
  have p1626 : m.v 31 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_trans p433 p334 tmp)
  have p193 : 1 < m.q 174 := Classical.byContradiction (fun tmp => c656 m p161 tmp)
  have n349 : ¬ m.v 174 ≤ m.v 46 := (fun tmp => c727 m p193 tmp)
  have p350 : m.v 46 ≤ m.v 174 := Classical.byContradiction (fun tmp => neg_total tmp n349)
  have p1922 : m.v 46 ≤ m.v 183 := Classical.byContradiction (fun tmp => neg_trans p350 p978 tmp)
  have p208 : 1 < m.q 175 := Classical.byContradiction (fun tmp => c726 m p193 tmp)
  have n365 : ¬ m.v 175 ≤ m.v 47 := (fun tmp => c761 m p208 tmp)
  have n1886 : ¬ m.v 183 ≤ m.v 47 := (fun tmp => neg_trans p976 tmp n365)
  have p224 : 1 < m.q 183 := Classical.byContradiction (fun tmp => c760 m p208 tmp)
  have n381 : ¬ m.v 183 ≤ m.v 55 := (fun tmp => c793 m p224 tmp)
  have n1627 : ¬ m.v 167 ≤ m.v 31 := (fun tmp => neg_trans tmp p433 n333)
  have p923 : 1 < m.q 1838 := Classical.byContradiction (fun tmp => c1972 m p779 tmp)
  have n983 : ¬ m.v 302 ≤ m.v 238 := (fun tmp => c2099 m p923 tmp)
  have p984 : m.v 238 ≤ m.v 302 := Classical.byContradiction (fun tmp => neg_total tmp n983)
  have n3292 : ¬ m.v 239 ≤ m.v 174 := (fun tmp => c105383 m tmp n881)
  have n3295 : ¬ m.v 174 = m.v 239 := (fun tmp => neg_eq_right tmp n3292)
  have n989 : ¬ m.v 238 ≤ m.v 230 := (fun tmp => c2111 m p923 tmp)
  have n985 : ¬ m.v 302 ≤ m.v 230 := (fun tmp => c2103 m p923 tmp)
  have n859 : ¬ m.v 166 ≤ m.v 158 := (fun tmp => c1831 m p704 tmp)
  have n3586 : ¬ m.v 175 ≤ m.v 158 := (fun tmp => neg_trans p3622 tmp n859)
  have n3590 : ¬ m.v 158 = m.v 175 := (fun tmp => neg_eq_right tmp n3586)
  have n855 : ¬ m.v 230 ≤ m.v 158 := (fun tmp => c1823 m p704 tmp)
  have n3438 : ¬ m.v 239 ≤ m.v 158 := (fun tmp => c104955 m tmp n855)
  have n3442 : ¬ m.v 158 = m.v 239 := (fun tmp => neg_eq_right tmp n3438)
  have n3401 : ¬ m.v 231 ≤ m.v 158 := (fun tmp => c104922 m tmp n855)
  have n3405 : ¬ m.v 158 = m.v 231 := (fun tmp => neg_eq_right tmp n3401)
  have n3290 : ¬ m.v 231 ≤ m.v 166 := (fun tmp => c104925 m tmp n853)
  have n3294 : ¬ m.v 166 = m.v 231 := (fun tmp => neg_eq_right tmp n3290)
  have n922 : ¬ m.q 1326 = 1 := (fun tmp => c1969 m p779 tmp)
  have n417 : ¬ m.v 38 ≤ m.v 30 := (fun tmp => c871 m p316 tmp)
  have p418 : m.v 30 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_total tmp n417)
  have p3544 : m.v 30 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p418 p531 tmp)
  have n3553 : ¬ m.v 158 = m.v 167 := (fun tmp => c8746 m tmp p3544)
  have n428 : ¬ m.v 231 ≤ m.v 31 := (fun tmp => c895 m p332 tmp)
  have n2022 : ¬ m.v 311 ≤ m.v 31 := (fun tmp => c105279 m tmp n428)
  have n2025 : ¬ m.v 31 = m.v 311 := (fun tmp => neg_eq_right tmp n2022)
  have n426 : ¬ m.v 231 ≤ m.v 39 := (fun tmp => c891 m p332 tmp)
  have n2034 : ¬ m.v 247 ≤ m.v 39 := (fun tmp => c105214 m tmp n426)
  have n2037 : ¬ m.v 39 = m.v 247 := (fun tmp => neg_eq_right tmp n2034)
  have n847 : ¬ m.v 165 ≤ m.v 156 := (fun tmp => c1803 m p689 tmp)
  have n3537 : ¬ m.v 183 ≤ m.v 156 := (fun tmp => neg_trans p3610 tmp n847)
  have n3541 : ¬ m.v 156 = m.v 183 := (fun tmp => neg_eq_right tmp n3537)
  have n845 : ¬ m.v 165 ≤ m.v 157 := (fun tmp => c1799 m p689 tmp)
  have n3574 : ¬ m.v 183 ≤ m.v 157 := (fun tmp => neg_trans p3610 tmp n845)
  have n3578 : ¬ m.v 157 = m.v 183 := (fun tmp => neg_eq_right tmp n3574)
  have n880 : ¬ m.q 1262 = 1 := (fun tmp => c1875 m p734 tmp)
  have n400 : ¬ m.v 229 ≤ m.v 28 := (fun tmp => c833 m p300 tmp)
  have n843 : ¬ m.v 229 ≤ m.v 156 := (fun tmp => c104682 m tmp n400)
  have n3278 : ¬ m.v 311 ≤ m.v 156 := (fun tmp => c104833 m tmp n843)
  have n3282 : ¬ m.v 156 = m.v 311 := (fun tmp => neg_eq_right tmp n3278)
  have n3389 : ¬ m.v 247 ≤ m.v 156 := (fun tmp => c104773 m tmp n843)
  have n3393 : ¬ m.v 156 = m.v 247 := (fun tmp => neg_eq_right tmp n3389)
  have n871 : ¬ m.v 231 ≤ m.v 156 := (fun tmp => c104707 m tmp n843)
  have n866 : ¬ m.q 1255 = 1 := (fun tmp => c1860 m tmp n871)
  have n398 : ¬ m.v 229 ≤ m.v 29 := (fun tmp => c829 m p300 tmp)
  have n2170 : ¬ m.v 375 ≤ m.v 29 := (fun tmp => c104844 m tmp n398)
  have n3280 : ¬ m.v 375 ≤ m.v 157 := (fun tmp => neg_trans tmp p255 n2170)
  have n3283 : ¬ m.v 157 = m.v 375 := (fun tmp => neg_eq_right tmp n3280)
  have n2316 : ¬ m.v 247 ≤ m.v 29 := (fun tmp => c104757 m tmp n398)
  have n3426 : ¬ m.v 247 ≤ m.v 157 := (fun tmp => neg_trans tmp p255 n2316)
  have n3430 : ¬ m.v 157 = m.v 247 := (fun tmp => neg_eq_right tmp n3426)
  have n462 : ¬ m.v 239 ≤ m.v 29 := (fun tmp => c104726 m tmp n398)
  have n899 : ¬ m.v 239 ≤ m.v 157 := (fun tmp => neg_trans tmp p255 n462)
  have n894 : ¬ m.q 1263 = 1 := (fun tmp => c1924 m tmp n899)
  have n419 : ¬ m.v 38 ≤ m.v 28 := (fun tmp => c875 m p316 tmp)
  have n3533 : ¬ m.v 55 ≤ m.v 28 := (fun tmp => neg_trans p529 tmp n419)
  have n3531 : ¬ m.v 28 = m.v 55 := (fun tmp => neg_eq_right tmp n3533)
  have n3545 : ¬ m.v 39 ≤ m.v 30 := (fun tmp => neg_trans p531 tmp n417)
  have n3543 : ¬ m.v 30 = m.v 39 := (fun tmp => neg_eq_right tmp n3545)
  have n413 : ¬ m.v 230 ≤ m.v 30 := (fun tmp => c863 m p316 tmp)
  have n2059 : ¬ m.v 311 ≤ m.v 30 := (fun tmp => c105028 m tmp n413)
  have n2062 : ¬ m.v 30 = m.v 311 := (fun tmp => neg_eq_right tmp n2059)
  have n478 : ¬ m.v 247 ≤ m.v 30 := (fun tmp => c104969 m tmp n413)
  have n471 : ¬ m.q 247 = 1 := (fun tmp => c1002 m tmp n478)
  have n2291 : ¬ m.v 231 ≤ m.v 30 := (fun tmp => c104904 m tmp n413)
  have n2295 : ¬ m.v 30 = m.v 231 := (fun tmp => neg_eq_right tmp n2291)
  have n411 : ¬ m.v 230 ≤ m.v 38 := (fun tmp => c859 m p316 tmp)
  have n2071 : ¬ m.v 247 ≤ m.v 38 := (fun tmp => c104971 m tmp n411)
  have n2074 : ¬ m.v 38 = m.v 247 := (fun tmp => neg_eq_right tmp n2071)
  have n2180 : ¬ m.v 231 ≤ m.v 38 := (fun tmp => c104907 m tmp n411)
  have n2184 : ¬ m.v 38 = m.v 231 := (fun tmp => neg_eq_right tmp n2180)
  have n700 : ¬ m.v 93 ≤ m.v 92 := (fun tmp => c1485 m p395 tmp)
  have p701 : m.v 92 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_total tmp n700)
  have p2003 : m.v 92 ≤ m.v 13 := Classical.byContradiction (fun tmp => neg_trans p701 p102 tmp)
  have n852 : ¬ m.q 1254 = 1 := (fun tmp => c1813 m p704 tmp)
  have n2168 : ¬ m.v 311 ≤ m.v 28 := (fun tmp => c104816 m tmp n400)
  have n2172 : ¬ m.v 28 = m.v 311 := (fun tmp => neg_eq_right tmp n2168)
  have n2279 : ¬ m.v 247 ≤ m.v 28 := (fun tmp => c104756 m tmp n400)
  have n2283 : ¬ m.v 28 = m.v 247 := (fun tmp => neg_eq_right tmp n2279)
  have n424 : ¬ m.q 231 = 1 := (fun tmp => c885 m p332 tmp)
  have n409 : ¬ m.q 230 = 1 := (fun tmp => c851 m p316 tmp)
  have p2010 : m.v 231 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_eq_right p2013 tmp)
  have n2007 : ¬ m.v 46 ≤ m.v 230 := (fun tmp => c107412 m p2013 tmp p2003)
  have n2046 : ¬ m.v 55 ≤ m.v 231 := (fun tmp => neg_trans tmp p2010 n541)
  have n3156 : ¬ m.v 183 ≤ m.v 231 := (fun tmp => neg_trans tmp p2010 n1886)
  have n2083 : ¬ m.v 55 ≤ m.v 230 := (fun tmp => neg_trans p544 tmp n2007)
  have n3193 : ¬ m.v 183 ≤ m.v 230 := (fun tmp => neg_trans p1922 tmp n2007)
  have n3117 : ¬ m.v 174 ≤ m.v 230 := (fun tmp => neg_trans p350 tmp n2007)
  have n2050 : ¬ m.v 55 = m.v 231 := (fun tmp => neg_eq_left tmp n2046)
  have n3160 : ¬ m.v 183 = m.v 231 := (fun tmp => neg_eq_left tmp n3156)
  have n2087 : ¬ m.v 55 = m.v 230 := (fun tmp => neg_eq_left tmp n2083)
  have n3197 : ¬ m.v 183 = m.v 230 := (fun tmp => neg_eq_left tmp n3193)
  have p3307 : m.v 167 = m.v 230 := Classical.byContradiction (fun tmp => c101104 m n852 n866 n908 n952 n3135 n3147 n3160 n3172 n3184 n3197 n3282 n3294 tmp n3393 n3405 n3418 n3541 n3553 n3566)
  have p3302 : m.v 167 ≤ m.v 230 := Classical.byContradiction (fun tmp => neg_eq_left p3307 tmp)
  have n3299 : ¬ m.outer 1271 := (fun tmp => c8148 m p3307 tmp p3298)
  have n3308 : ¬ m.v 175 = m.v 238 := (fun tmp => c8167 m p3307 tmp)
  have p2303 : m.v 31 ≤ m.v 230 := Classical.byContradiction (fun tmp => neg_trans p1626 p3302 tmp)
  have n2304 : ¬ m.v 230 ≤ m.v 31 := (fun tmp => neg_trans p3302 tmp n1627)
  have n2193 : ¬ m.v 230 ≤ m.v 39 := (fun tmp => neg_trans p3302 tmp n333)
  have n3453 : ¬ m.v 302 ≤ m.v 167 := (fun tmp => neg_trans tmp p3302 n985)
  have n3636 : ¬ m.v 174 ≤ m.v 167 := (fun tmp => neg_trans tmp p3302 n3117)
  have n3305 : ¬ m.v 238 ≤ m.v 175 := (fun tmp => c8153 m p3307 n3299 tmp)
  have n2341 : ¬ m.v 238 ≤ m.v 31 := (fun tmp => neg_trans tmp p2303 n989)
  have n3594 : ¬ m.v 46 ≤ m.v 31 := (fun tmp => neg_trans tmp p2303 n2007)
  have n2308 : ¬ m.v 31 = m.v 230 := (fun tmp => neg_eq_right tmp n2304)
  have n2197 : ¬ m.v 39 = m.v 230 := (fun tmp => neg_eq_right tmp n2193)
  have n3456 : ¬ m.v 167 = m.v 302 := (fun tmp => neg_eq_right tmp n3453)
  have n3640 : ¬ m.v 167 = m.v 174 := (fun tmp => neg_eq_right tmp n3636)
  have n3416 : ¬ m.v 302 ≤ m.v 175 := (fun tmp => neg_trans p984 tmp n3305)
  have n2345 : ¬ m.v 31 = m.v 238 := (fun tmp => neg_eq_right tmp n2341)
  have n3592 : ¬ m.v 31 = m.v 46 := (fun tmp => neg_eq_right tmp n3594)
  have p3555 : m.v 31 = m.v 38 := Classical.byContradiction (fun tmp => c101096 m n409 n424 n471 n517 n2025 n2037 n2050 n2062 n2074 n2087 n2172 n2184 n2197 n2283 n2295 n2308 n3531 n3543 tmp)
  have n3419 : ¬ m.v 175 = m.v 302 := (fun tmp => neg_eq_right tmp n3416)
  have p2158 : m.v 238 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107419 m tmp n3592 n2345 p300)
  have n3558 : ¬ m.outer 1847 := (fun tmp => c8764 m p3555 tmp p3561)
  have n3267 : ¬ m.v 183 ≤ m.v 238 := (fun tmp => neg_trans tmp p2158 n381)
  have n3564 : ¬ m.v 302 ≤ m.v 239 := (fun tmp => c8767 m p3555 n3558 tmp)
  have n3271 : ¬ m.v 183 = m.v 238 := (fun tmp => neg_eq_left tmp n3267)
  have p3234 : m.v 183 = m.v 239 := Classical.byContradiction (fun tmp => c101105 m n880 n894 n908 n967 n3209 n3221 tmp n3246 n3258 n3271 n3283 n3295 n3308 n3430 n3442 n3455 n3578 n3590 n3603)
  have p3230 : m.v 183 ≤ m.v 239 := Classical.byContradiction (fun tmp => neg_eq_left p3234 tmp)
  have n3342 : ¬ m.v 303 ≤ m.v 183 := (fun tmp => c106285 m tmp p3230)
  have n3379 : ¬ m.v 302 ≤ m.v 183 := (fun tmp => neg_trans tmp p3230 n3564)
  have n3345 : ¬ m.v 183 = m.v 303 := (fun tmp => neg_eq_right tmp n3342)
  have n3382 : ¬ m.v 183 = m.v 302 := (fun tmp => neg_eq_right tmp n3379)
  exact c101106 m n922 n937 n952 n967 n3320 n3332 n3345 n3357 n3369 n3382 n3394 n3406 n3419 n3431 n3443 n3456 n3615 n3627 n3640

theorem c107457 (m : Model) : ¬ m.v 47 = m.v 229 → ¬ m.v 166 ≤ m.v 159 → ¬ m.v 159 = m.v 166 → m.v 159 ≤ m.v 31 → 1 < m.q 165 → 1 < m.q 229 → False := by
  intro n2086 n3562 n3566 p285 p146 p300
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  have p257 : m.v 157 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107315 m tmp)
  have p161 : 1 < m.q 166 := Classical.byContradiction (fun tmp => c622 m p146 tmp)
  have p193 : 1 < m.q 174 := Classical.byContradiction (fun tmp => c656 m p161 tmp)
  have p208 : 1 < m.q 175 := Classical.byContradiction (fun tmp => c726 m p193 tmp)
  have p224 : 1 < m.q 183 := Classical.byContradiction (fun tmp => c760 m p208 tmp)
  have n391 : ¬ m.v 23 ≤ m.v 22 := (fun tmp => c813 m p224 tmp)
  have p392 : m.v 22 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total tmp n391)
  have n130 : ¬ 1 < m.q 159 := (fun tmp => c589 m tmp p285)
  have p267 : m.q 158 < 1 := Classical.byContradiction (fun tmp => c555 m tmp n130)
  have n277 : ¬ m.v 22 ≤ m.v 30 := (fun tmp => c570 m p267 tmp)
  have p276 : m.v 30 ≤ m.v 22 := Classical.byContradiction (fun tmp => neg_total n277 tmp)
  have p3298 : m.v 30 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p276 p392 tmp)
  have n2013 : ¬ m.v 47 = m.v 231 := (fun tmp => c107456 m tmp n3562 n3566 p3298 p161 p300)
  have n2271 : ¬ m.v 31 = m.v 229 := (fun tmp => c107446 m tmp p146 p300)
  have n375 : ¬ m.v 23 ≤ m.v 21 := (fun tmp => c781 m p208 tmp)
  have p376 : m.v 21 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total tmp n375)
  have p2154 : m.v 157 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p257 p376 tmp)
  have n2160 : ¬ m.v 39 = m.v 229 := (fun tmp => c107418 m tmp p2154 p300)
  have p316 : 1 < m.q 230 := Classical.byContradiction (fun tmp => c824 m p300 tmp)
  have n417 : ¬ m.v 38 ≤ m.v 30 := (fun tmp => c871 m p316 tmp)
  have n3545 : ¬ m.v 39 ≤ m.v 30 := (fun tmp => neg_trans p531 tmp n417)
  have p348 : 1 < m.q 238 := Classical.byContradiction (fun tmp => c856 m p316 tmp)
  have n452 : ¬ m.v 30 ≤ m.v 29 := (fun tmp => c945 m p348 tmp)
  have p453 : m.v 29 ≤ m.v 30 := Classical.byContradiction (fun tmp => neg_total tmp n452)
  have n3508 : ¬ m.v 39 ≤ m.v 29 := (fun tmp => neg_trans tmp p453 n3545)
  have n3506 : ¬ m.v 29 = m.v 39 := (fun tmp => neg_eq_right tmp n3508)
  have p332 : 1 < m.q 231 := Classical.byContradiction (fun tmp => c858 m p316 tmp)
  have n436 : ¬ m.v 31 ≤ m.v 28 := (fun tmp => c911 m p332 tmp)
  have p437 : m.v 28 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total tmp n436)
  have p364 : 1 < m.q 239 := Classical.byContradiction (fun tmp => c924 m p348 tmp)
  have n464 : ¬ m.v 47 ≤ m.v 31 := (fun tmp => c971 m p364 tmp)
  have n3496 : ¬ m.v 47 ≤ m.v 28 := (fun tmp => neg_trans tmp p437 n464)
  have n3494 : ¬ m.v 28 = m.v 47 := (fun tmp => neg_eq_right tmp n3496)
  have n428 : ¬ m.v 231 ≤ m.v 31 := (fun tmp => c895 m p332 tmp)
  have n1985 : ¬ m.v 303 ≤ m.v 31 := (fun tmp => c105246 m tmp n428)
  have n1988 : ¬ m.v 31 = m.v 303 := (fun tmp => neg_eq_right tmp n1985)
  have n426 : ¬ m.v 231 ≤ m.v 39 := (fun tmp => c891 m p332 tmp)
  have n1997 : ¬ m.v 239 ≤ m.v 39 := (fun tmp => c105180 m tmp n426)
  have n2000 : ¬ m.v 39 = m.v 239 := (fun tmp => neg_eq_right tmp n1997)
  have n400 : ¬ m.v 229 ≤ m.v 28 := (fun tmp => c833 m p300 tmp)
  have n2131 : ¬ m.v 303 ≤ m.v 28 := (fun tmp => c104786 m tmp n400)
  have n2135 : ¬ m.v 28 = m.v 303 := (fun tmp => neg_eq_right tmp n2131)
  have n2242 : ¬ m.v 239 ≤ m.v 28 := (fun tmp => c104725 m tmp n400)
  have n2246 : ¬ m.v 28 = m.v 239 := (fun tmp => neg_eq_right tmp n2242)
  have n398 : ¬ m.v 229 ≤ m.v 29 := (fun tmp => c829 m p300 tmp)
  have n2057 : ¬ m.v 303 ≤ m.v 29 := (fun tmp => c104787 m tmp n398)
  have n2061 : ¬ m.v 29 = m.v 303 := (fun tmp => neg_eq_right tmp n2057)
  have n462 : ¬ m.v 239 ≤ m.v 29 := (fun tmp => c104726 m tmp n398)
  have n455 : ¬ m.q 239 = 1 := (fun tmp => c970 m tmp n462)
  have n2254 : ¬ m.v 231 ≤ m.v 29 := (fun tmp => c104690 m tmp n398)
  have n2258 : ¬ m.v 29 = m.v 231 := (fun tmp => neg_eq_right tmp n2254)
  have n396 : ¬ m.v 229 ≤ m.v 37 := (fun tmp => c825 m p300 tmp)
  have n508 : ¬ m.v 303 ≤ m.v 37 := (fun tmp => c104789 m tmp n396)
  have n502 : ¬ m.q 303 = 1 := (fun tmp => c1066 m tmp n508)
  have n2069 : ¬ m.v 239 ≤ m.v 37 := (fun tmp => c104729 m tmp n396)
  have n2073 : ¬ m.v 37 = m.v 239 := (fun tmp => neg_eq_right tmp n2069)
  have n2143 : ¬ m.v 231 ≤ m.v 37 := (fun tmp => c104693 m tmp n396)
  have n2147 : ¬ m.v 37 = m.v 231 := (fun tmp => neg_eq_right tmp n2143)
  have n424 : ¬ m.q 231 = 1 := (fun tmp => c885 m p332 tmp)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c819 m p300 tmp)
  have n3519 : ¬ m.v 31 ≤ m.v 37 := (fun tmp => c107455 m tmp n2086 n3562 n3566 p285 p146 p300)
  have p3518 : m.v 31 = m.v 37 := Classical.byContradiction (fun tmp => c101095 m n394 n424 n455 n502 n1988 n2000 n2013 n2061 n2073 n2086 n2135 n2147 n2160 n2246 n2258 n2271 n3494 n3506 tmp)
  exact neg_eq_left p3518 n3519

theorem c107458 (m : Model) : m.v 47 = m.v 229 → m.v 92 ≤ m.v 15 → 1 < m.q 229 → False := by
  intro p2086 p2077 p300
  have p395 : 1 < m.q 741 := Classical.byContradiction (fun tmp => c822 m p300 tmp)
  have p689 : 1 < m.q 1253 := Classical.byContradiction (fun tmp => c1462 m p395 tmp)
  have p704 : 1 < m.q 1254 := Classical.byContradiction (fun tmp => c1786 m p689 tmp)
  have p734 : 1 < m.q 1262 := Classical.byContradiction (fun tmp => c1816 m p704 tmp)
  have p779 : 1 < m.q 1326 := Classical.byContradiction (fun tmp => c1878 m p734 tmp)
  have p923 : 1 < m.q 1838 := Classical.byContradiction (fun tmp => c1972 m p779 tmp)
  have n993 : ¬ m.v 230 ≤ m.v 229 := (fun tmp => c2119 m p923 tmp)
  have n991 : ¬ m.v 238 ≤ m.v 229 := (fun tmp => c2115 m p923 tmp)
  have p316 : 1 < m.q 230 := Classical.byContradiction (fun tmp => c824 m p300 tmp)
  have p348 : 1 < m.q 238 := Classical.byContradiction (fun tmp => c856 m p316 tmp)
  have p364 : 1 < m.q 239 := Classical.byContradiction (fun tmp => c924 m p348 tmp)
  have n464 : ¬ m.v 47 ≤ m.v 31 := (fun tmp => c971 m p364 tmp)
  have p465 : m.v 31 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n464)
  have p2081 : m.v 47 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_eq_left p2086 tmp)
  have p2266 : m.v 31 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_trans p465 p2081 tmp)
  have n2304 : ¬ m.v 230 ≤ m.v 31 := (fun tmp => neg_trans tmp p2266 n993)
  have n2341 : ¬ m.v 238 ≤ m.v 31 := (fun tmp => neg_trans tmp p2266 n991)
  have n2308 : ¬ m.v 31 = m.v 230 := (fun tmp => neg_eq_right tmp n2304)
  have n2345 : ¬ m.v 31 = m.v 238 := (fun tmp => neg_eq_right tmp n2341)
  exact c107398 m p2086 n2345 n2308 p2077 p300

theorem c107459 (m : Model) : ¬ m.v 159 = m.v 166 → m.v 159 ≤ m.v 31 → 1 < m.q 165 → 1 < m.q 229 → False := by
  intro n3566 p285 p146 p300
  have p3610 : m.v 165 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107116 m tmp)
  have p3427 : m.v 165 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107178 m tmp)
  have p544 : m.v 46 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107143 m tmp)
  have p963 : m.v 166 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107169 m tmp)
  have p959 : m.v 166 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107166 m tmp)
  have p965 : m.v 166 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107170 m tmp)
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  have p542 : m.v 47 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107142 m tmp)
  have p395 : 1 < m.q 741 := Classical.byContradiction (fun tmp => c822 m p300 tmp)
  have p410 : 1 < m.q 742 := Classical.byContradiction (fun tmp => c1464 m p395 tmp)
  have p425 : 1 < m.q 743 := Classical.byContradiction (fun tmp => c1498 m p410 tmp)
  have n730 : ¬ m.v 95 ≤ m.v 92 := (fun tmp => c1551 m p425 tmp)
  have p731 : m.v 92 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n730)
  have n130 : ¬ 1 < m.q 159 := (fun tmp => c589 m tmp p285)
  have p128 : m.q 95 < 1 := Classical.byContradiction (fun tmp => c261 m tmp n130)
  have n135 : ¬ m.v 15 ≤ m.v 95 := (fun tmp => c270 m p128 tmp)
  have p134 : m.v 95 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n135 tmp)
  have p2077 : m.v 92 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p731 p134 tmp)
  have n2086 : ¬ m.v 47 = m.v 229 := (fun tmp => c107458 m tmp p2077 p300)
  have n2081 : ¬ m.v 47 ≤ m.v 229 := (fun tmp => c107453 m tmp n2086 p146 p300)
  have n283 : ¬ m.q 159 = 1 := (fun tmp => c107447 m tmp p146 p300)
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c581 m n130 tmp n283)
  have n288 : ¬ m.v 23 ≤ m.v 159 := (fun tmp => c594 m p282 tmp)
  have p316 : 1 < m.q 230 := Classical.byContradiction (fun tmp => c824 m p300 tmp)
  have p332 : 1 < m.q 231 := Classical.byContradiction (fun tmp => c858 m p316 tmp)
  have n432 : ¬ m.v 39 ≤ m.v 31 := (fun tmp => c903 m p332 tmp)
  have n1639 : ¬ m.v 39 ≤ m.v 159 := (fun tmp => neg_trans tmp p285 n432)
  have p689 : 1 < m.q 1253 := Classical.byContradiction (fun tmp => c1462 m p395 tmp)
  have p704 : 1 < m.q 1254 := Classical.byContradiction (fun tmp => c1786 m p689 tmp)
  have p734 : 1 < m.q 1262 := Classical.byContradiction (fun tmp => c1816 m p704 tmp)
  have p779 : 1 < m.q 1326 := Classical.byContradiction (fun tmp => c1878 m p734 tmp)
  have n928 : ¬ m.v 302 ≤ m.v 165 := (fun tmp => c1983 m p779 tmp)
  have p929 : m.v 165 ≤ m.v 302 := Classical.byContradiction (fun tmp => neg_total tmp n928)
  have n303 : ¬ m.v 165 ≤ m.v 21 := (fun tmp => c627 m p146 tmp)
  have p304 : m.v 21 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_total tmp n303)
  have p1797 : m.v 21 ≤ m.v 302 := Classical.byContradiction (fun tmp => neg_trans p304 p929 tmp)
  have n1803 : ¬ m.v 23 = m.v 311 := (fun tmp => c4497 m tmp p1797)
  have n932 : ¬ m.v 174 ≤ m.v 165 := (fun tmp => c1991 m p779 tmp)
  have p933 : m.v 165 ≤ m.v 174 := Classical.byContradiction (fun tmp => neg_total tmp n932)
  have n301 : ¬ m.v 165 ≤ m.v 37 := (fun tmp => c623 m p146 tmp)
  have p302 : m.v 37 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_total tmp n301)
  have p1809 : m.v 37 ≤ m.v 174 := Classical.byContradiction (fun tmp => neg_trans p302 p933 tmp)
  have n1815 : ¬ m.v 39 = m.v 183 := (fun tmp => c4523 m tmp p1809)
  have p161 : 1 < m.q 166 := Classical.byContradiction (fun tmp => c622 m p146 tmp)
  have n323 : ¬ m.v 38 ≤ m.v 22 := (fun tmp => c671 m p161 tmp)
  have n3397 : ¬ m.v 39 ≤ m.v 22 := (fun tmp => neg_trans p531 tmp n323)
  have n3395 : ¬ m.v 22 = m.v 39 := (fun tmp => neg_eq_right tmp n3397)
  have n319 : ¬ m.v 166 ≤ m.v 22 := (fun tmp => c663 m p161 tmp)
  have n2289 : ¬ m.v 167 ≤ m.v 22 := (fun tmp => neg_trans p965 tmp n319)
  have n2294 : ¬ m.v 22 = m.v 167 := (fun tmp => neg_eq_right tmp n2289)
  have n1837 : ¬ m.v 311 ≤ m.v 22 := (fun tmp => neg_trans p959 tmp n319)
  have n1840 : ¬ m.v 22 = m.v 311 := (fun tmp => neg_eq_right tmp n1837)
  have n385 : ¬ m.v 183 ≤ m.v 22 := (fun tmp => neg_trans p963 tmp n319)
  have n378 : ¬ m.q 183 = 1 := (fun tmp => c804 m tmp n385)
  have n317 : ¬ m.v 166 ≤ m.v 38 := (fun tmp => c659 m p161 tmp)
  have n1958 : ¬ m.v 167 ≤ m.v 38 := (fun tmp => neg_trans p965 tmp n317)
  have n1962 : ¬ m.v 38 = m.v 167 := (fun tmp => neg_eq_right tmp n1958)
  have n1849 : ¬ m.v 183 ≤ m.v 38 := (fun tmp => neg_trans p963 tmp n317)
  have n1852 : ¬ m.v 38 = m.v 183 := (fun tmp => neg_eq_right tmp n1849)
  have p348 : 1 < m.q 238 := Classical.byContradiction (fun tmp => c856 m p316 tmp)
  have p441 : 1 < m.q 302 := Classical.byContradiction (fun tmp => c922 m p348 tmp)
  have n497 : ¬ m.v 46 ≤ m.v 37 := (fun tmp => c1039 m p441 tmp)
  have p498 : m.v 37 ≤ m.v 46 := Classical.byContradiction (fun tmp => neg_total tmp n497)
  have p3606 : m.v 37 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_trans p498 p544 tmp)
  have n309 : ¬ m.v 37 ≤ m.v 20 := (fun tmp => c639 m p146 tmp)
  have n3385 : ¬ m.v 55 ≤ m.v 20 := (fun tmp => neg_trans p3606 tmp n309)
  have n3383 : ¬ m.v 20 = m.v 55 := (fun tmp => neg_eq_right tmp n3385)
  have n305 : ¬ m.v 165 ≤ m.v 20 := (fun tmp => c631 m p146 tmp)
  have n1946 : ¬ m.v 311 ≤ m.v 20 := (fun tmp => neg_trans p3427 tmp n305)
  have n1950 : ¬ m.v 20 = m.v 311 := (fun tmp => neg_eq_right tmp n1946)
  have n2277 : ¬ m.v 183 ≤ m.v 20 := (fun tmp => neg_trans p3610 tmp n305)
  have n2282 : ¬ m.v 20 = m.v 183 := (fun tmp => neg_eq_right tmp n2277)
  have p318 : m.v 38 ≤ m.v 166 := Classical.byContradiction (fun tmp => neg_total tmp n317)
  have p177 : 1 < m.q 167 := Classical.byContradiction (fun tmp => c658 m p161 tmp)
  have n330 : ¬ m.q 167 = 1 := (fun tmp => c685 m p177 tmp)
  have n314 : ¬ m.q 166 = 1 := (fun tmp => c649 m p161 tmp)
  have p3562 : m.v 166 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107457 m n2086 tmp n3566 p285 p146 p300)
  have n1787 : ¬ m.v 47 ≤ m.v 167 := (fun tmp => c107451 m n2081 n3566 tmp n130 p146 p300)
  have p1824 : m.v 55 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107450 m p3562 tmp n288 n1639 n1803 n1815 n3395 n2294 n1840 n378 n1962 n1852 n3383 n1950 n2282 p318 n330 n314)
  exact neg_trans p542 p1824 n1787

theorem c107460 (m : Model) : m.v 159 ≤ m.v 31 → 1 < m.q 165 → 1 < m.q 229 → False := by
  intro p285 p146 p300
  have p950 : m.v 165 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107114 m tmp)
  have p944 : m.v 165 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107109 m tmp)
  have p948 : m.v 165 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107113 m tmp)
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  have p942 : m.v 167 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107107 m tmp)
  have n937 : ¬ m.q 1327 = 1 := (fun tmp => c107047 m tmp)
  have n283 : ¬ m.q 159 = 1 := (fun tmp => c107447 m tmp p146 p300)
  have p161 : 1 < m.q 166 := Classical.byContradiction (fun tmp => c622 m p146 tmp)
  have p177 : 1 < m.q 167 := Classical.byContradiction (fun tmp => c658 m p161 tmp)
  have n335 : ¬ m.v 167 ≤ m.v 23 := (fun tmp => c697 m p177 tmp)
  have n1763 : ¬ m.v 303 ≤ m.v 23 := (fun tmp => neg_trans p942 tmp n335)
  have n1766 : ¬ m.v 23 = m.v 303 := (fun tmp => neg_eq_right tmp n1763)
  have n333 : ¬ m.v 167 ≤ m.v 39 := (fun tmp => c693 m p177 tmp)
  have n1775 : ¬ m.v 175 ≤ m.v 39 := (fun tmp => neg_trans p946 tmp n333)
  have n1778 : ¬ m.v 39 = m.v 175 := (fun tmp => neg_eq_right tmp n1775)
  have p316 : 1 < m.q 230 := Classical.byContradiction (fun tmp => c824 m p300 tmp)
  have p348 : 1 < m.q 238 := Classical.byContradiction (fun tmp => c856 m p316 tmp)
  have p441 : 1 < m.q 302 := Classical.byContradiction (fun tmp => c922 m p348 tmp)
  have p457 : 1 < m.q 303 := Classical.byContradiction (fun tmp => c1022 m p441 tmp)
  have n512 : ¬ m.v 47 ≤ m.v 37 := (fun tmp => c1071 m p457 tmp)
  have p513 : m.v 37 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n512)
  have n309 : ¬ m.v 37 ≤ m.v 20 := (fun tmp => c639 m p146 tmp)
  have n3348 : ¬ m.v 47 ≤ m.v 20 := (fun tmp => neg_trans p513 tmp n309)
  have n3346 : ¬ m.v 20 = m.v 47 := (fun tmp => neg_eq_right tmp n3348)
  have n514 : ¬ m.v 39 ≤ m.v 37 := (fun tmp => c1075 m p457 tmp)
  have p515 : m.v 37 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total tmp n514)
  have n307 : ¬ m.v 37 ≤ m.v 21 := (fun tmp => c635 m p146 tmp)
  have n3360 : ¬ m.v 39 ≤ m.v 21 := (fun tmp => neg_trans p515 tmp n307)
  have n3358 : ¬ m.v 21 = m.v 39 := (fun tmp => neg_eq_right tmp n3360)
  have n305 : ¬ m.v 165 ≤ m.v 20 := (fun tmp => c631 m p146 tmp)
  have n2240 : ¬ m.v 175 ≤ m.v 20 := (fun tmp => neg_trans p948 tmp n305)
  have n2245 : ¬ m.v 20 = m.v 175 := (fun tmp => neg_eq_right tmp n2240)
  have n1909 : ¬ m.v 303 ≤ m.v 20 := (fun tmp => neg_trans p944 tmp n305)
  have n1913 : ¬ m.v 20 = m.v 303 := (fun tmp => neg_eq_right tmp n1909)
  have n303 : ¬ m.v 165 ≤ m.v 21 := (fun tmp => c627 m p146 tmp)
  have n2252 : ¬ m.v 167 ≤ m.v 21 := (fun tmp => neg_trans p950 tmp n303)
  have n2257 : ¬ m.v 21 = m.v 167 := (fun tmp => neg_eq_right tmp n2252)
  have n369 : ¬ m.v 175 ≤ m.v 21 := (fun tmp => neg_trans p948 tmp n303)
  have n362 : ¬ m.q 175 = 1 := (fun tmp => c772 m tmp n369)
  have n1835 : ¬ m.v 303 ≤ m.v 21 := (fun tmp => neg_trans p944 tmp n303)
  have n1839 : ¬ m.v 21 = m.v 303 := (fun tmp => neg_eq_right tmp n1835)
  have n301 : ¬ m.v 165 ≤ m.v 37 := (fun tmp => c623 m p146 tmp)
  have n1921 : ¬ m.v 167 ≤ m.v 37 := (fun tmp => neg_trans p950 tmp n301)
  have n1925 : ¬ m.v 37 = m.v 167 := (fun tmp => neg_eq_right tmp n1921)
  have n1847 : ¬ m.v 175 ≤ m.v 37 := (fun tmp => neg_trans p948 tmp n301)
  have n1851 : ¬ m.v 37 = m.v 175 := (fun tmp => neg_eq_right tmp n1847)
  have p395 : 1 < m.q 741 := Classical.byContradiction (fun tmp => c822 m p300 tmp)
  have p689 : 1 < m.q 1253 := Classical.byContradiction (fun tmp => c1462 m p395 tmp)
  have p704 : 1 < m.q 1254 := Classical.byContradiction (fun tmp => c1786 m p689 tmp)
  have p734 : 1 < m.q 1262 := Classical.byContradiction (fun tmp => c1816 m p704 tmp)
  have p779 : 1 < m.q 1326 := Classical.byContradiction (fun tmp => c1878 m p734 tmp)
  have n934 : ¬ m.v 166 ≤ m.v 165 := (fun tmp => c1995 m p779 tmp)
  have p935 : m.v 165 ≤ m.v 166 := Classical.byContradiction (fun tmp => neg_total tmp n934)
  have p302 : m.v 37 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_total tmp n301)
  have p1883 : m.v 37 ≤ m.v 166 := Classical.byContradiction (fun tmp => neg_trans p302 p935 tmp)
  have n330 : ¬ m.q 167 = 1 := (fun tmp => c685 m p177 tmp)
  have n298 : ¬ m.q 165 = 1 := (fun tmp => c615 m p146 tmp)
  have p410 : 1 < m.q 742 := Classical.byContradiction (fun tmp => c1464 m p395 tmp)
  have p425 : 1 < m.q 743 := Classical.byContradiction (fun tmp => c1498 m p410 tmp)
  have n730 : ¬ m.v 95 ≤ m.v 92 := (fun tmp => c1551 m p425 tmp)
  have p731 : m.v 92 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n730)
  have n839 : ¬ m.v 229 ≤ m.v 165 := (fun tmp => c1787 m p689 tmp)
  have p840 : m.v 165 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_total tmp n839)
  have n396 : ¬ m.v 229 ≤ m.v 37 := (fun tmp => c825 m p300 tmp)
  have n508 : ¬ m.v 303 ≤ m.v 37 := (fun tmp => c104789 m tmp n396)
  have n502 : ¬ m.q 303 = 1 := (fun tmp => c1066 m tmp n508)
  have p332 : 1 < m.q 231 := Classical.byContradiction (fun tmp => c858 m p316 tmp)
  have n432 : ¬ m.v 39 ≤ m.v 31 := (fun tmp => c903 m p332 tmp)
  have n130 : ¬ 1 < m.q 159 := (fun tmp => c589 m tmp p285)
  have n1639 : ¬ m.v 39 ≤ m.v 159 := (fun tmp => neg_trans tmp p285 n432)
  have p128 : m.q 95 < 1 := Classical.byContradiction (fun tmp => c261 m tmp n130)
  have p282 : m.q 159 < 1 := Classical.byContradiction (fun tmp => c581 m n130 tmp n283)
  have n135 : ¬ m.v 15 ≤ m.v 95 := (fun tmp => c270 m p128 tmp)
  have n288 : ¬ m.v 23 ≤ m.v 159 := (fun tmp => c594 m p282 tmp)
  have p134 : m.v 95 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n135 tmp)
  have p2077 : m.v 92 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p731 p134 tmp)
  have n1791 : ¬ m.v 47 = m.v 167 := (fun tmp => c107452 m tmp p285 p146 p300)
  have n2086 : ¬ m.v 47 = m.v 229 := (fun tmp => c107458 m tmp p2077 p300)
  have n2081 : ¬ m.v 47 ≤ m.v 229 := (fun tmp => c107453 m tmp n2086 p146 p300)
  have n1859 : ¬ m.v 47 ≤ m.v 165 := (fun tmp => neg_trans tmp p840 n2081)
  have n1864 : ¬ m.v 47 = m.v 165 := (fun tmp => neg_eq_left tmp n1859)
  have p3566 : m.v 159 = m.v 166 := Classical.byContradiction (fun tmp => c107459 m tmp p285 p146 p300)
  have p3562 : m.v 166 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_eq_right p3566 tmp)
  have n2301 : ¬ m.v 23 ≤ m.v 166 := (fun tmp => neg_trans tmp p3562 n288)
  have n1970 : ¬ m.v 39 ≤ m.v 166 := (fun tmp => neg_trans tmp p3562 n1639)
  have n2264 : ¬ m.v 23 ≤ m.v 165 := (fun tmp => neg_trans tmp p935 n2301)
  have n3371 : ¬ m.v 23 ≤ m.v 37 := (fun tmp => neg_trans tmp p1883 n2301)
  have n1933 : ¬ m.v 39 ≤ m.v 165 := (fun tmp => neg_trans tmp p935 n1970)
  have n2270 : ¬ m.v 23 = m.v 165 := (fun tmp => neg_eq_left tmp n2264)
  have n3370 : ¬ m.v 23 = m.v 37 := (fun tmp => neg_eq_left tmp n3371)
  have n1938 : ¬ m.v 39 = m.v 165 := (fun tmp => neg_eq_left tmp n1933)
  exact c9005 m n298 n330 n362 n502 n937 n1766 n1778 n1791 n1839 n1851 n1864 n1913 n1925 n1938 n2245 n2257 n2270 n3346 n3358 n3370

theorem c107461 (m : Model) : 1 < m.q 165 → 1 < m.q 229 → False := by
  intro p146 p300
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  have p257 : m.v 157 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107315 m tmp)
  have p316 : 1 < m.q 230 := Classical.byContradiction (fun tmp => c824 m p300 tmp)
  have n417 : ¬ m.v 38 ≤ m.v 30 := (fun tmp => c871 m p316 tmp)
  have n3545 : ¬ m.v 39 ≤ m.v 30 := (fun tmp => neg_trans p531 tmp n417)
  have p348 : 1 < m.q 238 := Classical.byContradiction (fun tmp => c856 m p316 tmp)
  have n452 : ¬ m.v 30 ≤ m.v 29 := (fun tmp => c945 m p348 tmp)
  have p453 : m.v 29 ≤ m.v 30 := Classical.byContradiction (fun tmp => neg_total tmp n452)
  have n3508 : ¬ m.v 39 ≤ m.v 29 := (fun tmp => neg_trans tmp p453 n3545)
  have n3506 : ¬ m.v 29 = m.v 39 := (fun tmp => neg_eq_right tmp n3508)
  have p332 : 1 < m.q 231 := Classical.byContradiction (fun tmp => c858 m p316 tmp)
  have n436 : ¬ m.v 31 ≤ m.v 28 := (fun tmp => c911 m p332 tmp)
  have p437 : m.v 28 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total tmp n436)
  have p364 : 1 < m.q 239 := Classical.byContradiction (fun tmp => c924 m p348 tmp)
  have n464 : ¬ m.v 47 ≤ m.v 31 := (fun tmp => c971 m p364 tmp)
  have n3496 : ¬ m.v 47 ≤ m.v 28 := (fun tmp => neg_trans tmp p437 n464)
  have n3494 : ¬ m.v 28 = m.v 47 := (fun tmp => neg_eq_right tmp n3496)
  have p395 : 1 < m.q 741 := Classical.byContradiction (fun tmp => c822 m p300 tmp)
  have p689 : 1 < m.q 1253 := Classical.byContradiction (fun tmp => c1462 m p395 tmp)
  have p704 : 1 < m.q 1254 := Classical.byContradiction (fun tmp => c1786 m p689 tmp)
  have p719 : 1 < m.q 1255 := Classical.byContradiction (fun tmp => c1818 m p704 tmp)
  have n873 : ¬ m.v 167 ≤ m.v 159 := (fun tmp => c1861 m p719 tmp)
  have p874 : m.v 159 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total tmp n873)
  have n428 : ¬ m.v 231 ≤ m.v 31 := (fun tmp => c895 m p332 tmp)
  have n1985 : ¬ m.v 303 ≤ m.v 31 := (fun tmp => c105246 m tmp n428)
  have n1988 : ¬ m.v 31 = m.v 303 := (fun tmp => neg_eq_right tmp n1985)
  have n426 : ¬ m.v 231 ≤ m.v 39 := (fun tmp => c891 m p332 tmp)
  have n1997 : ¬ m.v 239 ≤ m.v 39 := (fun tmp => c105180 m tmp n426)
  have n2000 : ¬ m.v 39 = m.v 239 := (fun tmp => neg_eq_right tmp n1997)
  have p465 : m.v 31 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n464)
  have n839 : ¬ m.v 229 ≤ m.v 165 := (fun tmp => c1787 m p689 tmp)
  have p840 : m.v 165 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_total tmp n839)
  have n400 : ¬ m.v 229 ≤ m.v 28 := (fun tmp => c833 m p300 tmp)
  have n2131 : ¬ m.v 303 ≤ m.v 28 := (fun tmp => c104786 m tmp n400)
  have n2135 : ¬ m.v 28 = m.v 303 := (fun tmp => neg_eq_right tmp n2131)
  have n2242 : ¬ m.v 239 ≤ m.v 28 := (fun tmp => c104725 m tmp n400)
  have n2246 : ¬ m.v 28 = m.v 239 := (fun tmp => neg_eq_right tmp n2242)
  have n398 : ¬ m.v 229 ≤ m.v 29 := (fun tmp => c829 m p300 tmp)
  have n2057 : ¬ m.v 303 ≤ m.v 29 := (fun tmp => c104787 m tmp n398)
  have n2061 : ¬ m.v 29 = m.v 303 := (fun tmp => neg_eq_right tmp n2057)
  have n462 : ¬ m.v 239 ≤ m.v 29 := (fun tmp => c104726 m tmp n398)
  have n455 : ¬ m.q 239 = 1 := (fun tmp => c970 m tmp n462)
  have n2254 : ¬ m.v 231 ≤ m.v 29 := (fun tmp => c104690 m tmp n398)
  have n2258 : ¬ m.v 29 = m.v 231 := (fun tmp => neg_eq_right tmp n2254)
  have n396 : ¬ m.v 229 ≤ m.v 37 := (fun tmp => c825 m p300 tmp)
  have n508 : ¬ m.v 303 ≤ m.v 37 := (fun tmp => c104789 m tmp n396)
  have n502 : ¬ m.q 303 = 1 := (fun tmp => c1066 m tmp n508)
  have n2069 : ¬ m.v 239 ≤ m.v 37 := (fun tmp => c104729 m tmp n396)
  have n2073 : ¬ m.v 37 = m.v 239 := (fun tmp => neg_eq_right tmp n2069)
  have n2143 : ¬ m.v 231 ≤ m.v 37 := (fun tmp => c104693 m tmp n396)
  have n2147 : ¬ m.v 37 = m.v 231 := (fun tmp => neg_eq_right tmp n2143)
  have n424 : ¬ m.q 231 = 1 := (fun tmp => c885 m p332 tmp)
  have p397 : m.v 37 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_total tmp n396)
  have n394 : ¬ m.q 229 = 1 := (fun tmp => c819 m p300 tmp)
  have p161 : 1 < m.q 166 := Classical.byContradiction (fun tmp => c622 m p146 tmp)
  have p193 : 1 < m.q 174 := Classical.byContradiction (fun tmp => c656 m p161 tmp)
  have p208 : 1 < m.q 175 := Classical.byContradiction (fun tmp => c726 m p193 tmp)
  have n365 : ¬ m.v 175 ≤ m.v 47 := (fun tmp => c761 m p208 tmp)
  have n375 : ¬ m.v 23 ≤ m.v 21 := (fun tmp => c781 m p208 tmp)
  have p376 : m.v 21 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total tmp n375)
  have p2154 : m.v 157 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p257 p376 tmp)
  have n2160 : ¬ m.v 39 = m.v 229 := (fun tmp => c107418 m tmp p2154 p300)
  have p1759 : m.v 229 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107435 m tmp p146 p300)
  have p3089 : m.v 37 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_trans p397 p1759 tmp)
  have p1981 : m.v 165 ≤ m.v 19 := Classical.byContradiction (fun tmp => neg_trans p840 p1759 tmp)
  have n2271 : ¬ m.v 31 = m.v 229 := (fun tmp => c107446 m tmp p146 p300)
  have n283 : ¬ m.q 159 = 1 := (fun tmp => c107447 m tmp p146 p300)
  have n285 : ¬ m.v 159 ≤ m.v 31 := (fun tmp => c107460 m tmp p146 p300)
  have p286 : m.v 31 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total tmp n285)
  have n282 : ¬ m.q 159 < 1 := (fun tmp => c590 m tmp p286)
  have p130 : 1 < m.q 159 := Classical.byContradiction (fun tmp => c581 m tmp n282 n283)
  have n289 : ¬ m.v 159 ≤ m.v 19 := (fun tmp => c597 m p130 tmp)
  have n293 : ¬ m.v 31 ≤ m.v 19 := (fun tmp => c605 m p130 tmp)
  have n2055 : ¬ m.v 167 ≤ m.v 19 := (fun tmp => neg_trans p874 tmp n289)
  have n3376 : ¬ m.v 159 ≤ m.v 229 := (fun tmp => neg_trans tmp p1759 n289)
  have n3524 : ¬ m.v 159 ≤ m.v 165 := (fun tmp => neg_trans tmp p1981 n289)
  have n3237 : ¬ m.v 47 ≤ m.v 19 := (fun tmp => neg_trans p465 tmp n293)
  have n3519 : ¬ m.v 31 ≤ m.v 37 := (fun tmp => neg_trans tmp p3089 n293)
  have n3265 : ¬ m.v 167 ≤ m.v 229 := (fun tmp => neg_trans tmp p1759 n2055)
  have n3381 : ¬ m.v 159 = m.v 229 := (fun tmp => neg_eq_left tmp n3376)
  have n3529 : ¬ m.v 159 = m.v 165 := (fun tmp => neg_eq_left tmp n3524)
  have n2081 : ¬ m.v 47 ≤ m.v 229 := (fun tmp => neg_trans tmp p1759 n3237)
  have n3518 : ¬ m.v 31 = m.v 37 := (fun tmp => neg_eq_left tmp n3519)
  have n3270 : ¬ m.v 167 = m.v 229 := (fun tmp => neg_eq_left tmp n3265)
  have n2010 : ¬ m.v 231 ≤ m.v 47 := (fun tmp => c107392 m tmp n3529 n3381 n3270 n365 p300)
  have n2086 : ¬ m.v 47 = m.v 229 := (fun tmp => neg_eq_left tmp n2081)
  have p2013 : m.v 47 = m.v 231 := Classical.byContradiction (fun tmp => c101095 m n394 n424 n455 n502 n1988 n2000 tmp n2061 n2073 n2086 n2135 n2147 n2160 n2246 n2258 n2271 n3494 n3506 n3518)
  exact neg_eq_right p2013 n2010

theorem c107462 (m : Model) : ¬ m.v 159 ≤ m.v 31 → 1 < m.q 229 → False := by
  intro n285 p300
  have p255 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107314 m tmp)
  have p265 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107323 m tmp)
  have p259 : m.v 157 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107316 m tmp)
  have p263 : m.v 29 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107320 m tmp)
  have n253 : ¬ m.q 157 = 1 := (fun tmp => c107303 m tmp)
  have p395 : 1 < m.q 741 := Classical.byContradiction (fun tmp => c822 m p300 tmp)
  have p689 : 1 < m.q 1253 := Classical.byContradiction (fun tmp => c1462 m p395 tmp)
  have p704 : 1 < m.q 1254 := Classical.byContradiction (fun tmp => c1786 m p689 tmp)
  have p734 : 1 < m.q 1262 := Classical.byContradiction (fun tmp => c1816 m p704 tmp)
  have p749 : 1 < m.q 1263 := Classical.byContradiction (fun tmp => c1880 m p734 tmp)
  have n901 : ¬ m.v 175 ≤ m.v 159 := (fun tmp => c1925 m p749 tmp)
  have p902 : m.v 159 ≤ m.v 175 := Classical.byContradiction (fun tmp => neg_total tmp n901)
  have n897 : ¬ m.v 239 ≤ m.v 159 := (fun tmp => c1917 m p749 tmp)
  have p898 : m.v 159 ≤ m.v 239 := Classical.byContradiction (fun tmp => neg_total tmp n897)
  have p316 : 1 < m.q 230 := Classical.byContradiction (fun tmp => c824 m p300 tmp)
  have p348 : 1 < m.q 238 := Classical.byContradiction (fun tmp => c856 m p316 tmp)
  have p364 : 1 < m.q 239 := Classical.byContradiction (fun tmp => c924 m p348 tmp)
  have n468 : ¬ m.v 31 ≤ m.v 29 := (fun tmp => c979 m p364 tmp)
  have n1931 : ¬ m.v 31 ≤ m.v 157 := (fun tmp => neg_trans tmp p255 n468)
  have n1937 : ¬ m.v 31 = m.v 157 := (fun tmp => neg_eq_left tmp n1931)
  have n466 : ¬ m.v 47 ≤ m.v 29 := (fun tmp => c975 m p364 tmp)
  have n1748 : ¬ m.v 47 ≤ m.v 157 := (fun tmp => neg_trans tmp p255 n466)
  have n1753 : ¬ m.v 47 = m.v 157 := (fun tmp => neg_eq_left tmp n1748)
  have p719 : 1 < m.q 1255 := Classical.byContradiction (fun tmp => c1818 m p704 tmp)
  have n873 : ¬ m.v 167 ≤ m.v 159 := (fun tmp => c1861 m p719 tmp)
  have p874 : m.v 159 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total tmp n873)
  have n869 : ¬ m.v 231 ≤ m.v 159 := (fun tmp => c1853 m p719 tmp)
  have p870 : m.v 159 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_total tmp n869)
  have n867 : ¬ m.v 231 ≤ m.v 167 := (fun tmp => c1849 m p719 tmp)
  have p868 : m.v 167 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_total tmp n867)
  have p332 : 1 < m.q 231 := Classical.byContradiction (fun tmp => c858 m p316 tmp)
  have n436 : ¬ m.v 31 ≤ m.v 28 := (fun tmp => c911 m p332 tmp)
  have n1857 : ¬ m.v 31 ≤ m.v 156 := (fun tmp => c102893 m tmp n436)
  have n1863 : ¬ m.v 31 = m.v 156 := (fun tmp => neg_eq_left tmp n1857)
  have n434 : ¬ m.v 39 ≤ m.v 28 := (fun tmp => c907 m p332 tmp)
  have n1746 : ¬ m.v 39 ≤ m.v 156 := (fun tmp => c103043 m tmp n434)
  have n1752 : ¬ m.v 39 = m.v 156 := (fun tmp => neg_eq_left tmp n1746)
  have p469 : m.v 29 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total tmp n468)
  have n464 : ¬ m.v 47 ≤ m.v 31 := (fun tmp => c971 m p364 tmp)
  have p465 : m.v 31 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n464)
  have p441 : 1 < m.q 302 := Classical.byContradiction (fun tmp => c922 m p348 tmp)
  have p457 : 1 < m.q 303 := Classical.byContradiction (fun tmp => c1022 m p441 tmp)
  have n510 : ¬ m.v 47 ≤ m.v 39 := (fun tmp => c1067 m p457 tmp)
  have n400 : ¬ m.v 229 ≤ m.v 28 := (fun tmp => c833 m p300 tmp)
  have n843 : ¬ m.v 229 ≤ m.v 156 := (fun tmp => c104682 m tmp n400)
  have n871 : ¬ m.v 231 ≤ m.v 156 := (fun tmp => c104707 m tmp n843)
  have n866 : ¬ m.q 1255 = 1 := (fun tmp => c1860 m tmp n871)
  have n398 : ¬ m.v 229 ≤ m.v 29 := (fun tmp => c829 m p300 tmp)
  have n462 : ¬ m.v 239 ≤ m.v 29 := (fun tmp => c104726 m tmp n398)
  have n899 : ¬ m.v 239 ≤ m.v 157 := (fun tmp => neg_trans tmp p255 n462)
  have n894 : ¬ m.q 1263 = 1 := (fun tmp => c1924 m tmp n899)
  have p437 : m.v 28 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total tmp n436)
  have n432 : ¬ m.v 39 ≤ m.v 31 := (fun tmp => c903 m p332 tmp)
  have p433 : m.v 31 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total tmp n432)
  have n455 : ¬ m.q 239 = 1 := (fun tmp => c970 m tmp n462)
  have n424 : ¬ m.q 231 = 1 := (fun tmp => c885 m p332 tmp)
  have n283 : ¬ m.q 159 = 1 := (fun tmp => c592 m tmp n285)
  have p286 : m.v 31 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total tmp n285)
  have n1845 : ¬ m.v 159 ≤ m.v 28 := (fun tmp => neg_trans tmp p437 n285)
  have n1919 : ¬ m.v 159 ≤ m.v 29 := (fun tmp => neg_trans tmp p469 n285)
  have n1627 : ¬ m.v 167 ≤ m.v 31 := (fun tmp => neg_trans p874 tmp n285)
  have n1664 : ¬ m.v 175 ≤ m.v 31 := (fun tmp => neg_trans p902 tmp n285)
  have n282 : ¬ m.q 159 < 1 := (fun tmp => c590 m tmp p286)
  have n1850 : ¬ m.v 28 = m.v 159 := (fun tmp => neg_eq_right tmp n1845)
  have n1734 : ¬ m.v 167 ≤ m.v 28 := (fun tmp => neg_trans p874 tmp n1845)
  have n1924 : ¬ m.v 29 = m.v 159 := (fun tmp => neg_eq_right tmp n1919)
  have n1736 : ¬ m.v 175 ≤ m.v 29 := (fun tmp => neg_trans p902 tmp n1919)
  have n1630 : ¬ m.v 31 = m.v 167 := (fun tmp => neg_eq_right tmp n1627)
  have n1667 : ¬ m.v 31 = m.v 175 := (fun tmp => neg_eq_right tmp n1664)
  have p130 : 1 < m.q 159 := Classical.byContradiction (fun tmp => c581 m tmp n282 n283)
  have p177 : 1 < m.q 167 := Classical.byContradiction (fun tmp => c587 m n282 tmp)
  have n1739 : ¬ m.v 28 = m.v 167 := (fun tmp => neg_eq_right tmp n1734)
  have n1740 : ¬ m.v 29 = m.v 175 := (fun tmp => neg_eq_right tmp n1736)
  have n287 : ¬ m.v 159 ≤ m.v 23 := (fun tmp => c593 m p130 tmp)
  have n289 : ¬ m.v 159 ≤ m.v 19 := (fun tmp => c597 m p130 tmp)
  have n293 : ¬ m.v 31 ≤ m.v 19 := (fun tmp => c605 m p130 tmp)
  have n295 : ¬ m.v 23 ≤ m.v 19 := (fun tmp => c609 m p130 tmp)
  have n330 : ¬ m.q 167 = 1 := (fun tmp => c685 m p177 tmp)
  have p208 : 1 < m.q 175 := Classical.byContradiction (fun tmp => c692 m p177 tmp)
  have n337 : ¬ m.v 167 ≤ m.v 20 := (fun tmp => c701 m p177 tmp)
  have n1615 : ¬ m.v 231 ≤ m.v 23 := (fun tmp => neg_trans p870 tmp n287)
  have n1652 : ¬ m.v 239 ≤ m.v 23 := (fun tmp => neg_trans p898 tmp n287)
  have n2067 : ¬ m.v 159 ≤ m.v 20 := (fun tmp => c104390 m tmp n289)
  have n2141 : ¬ m.v 159 ≤ m.v 21 := (fun tmp => neg_trans tmp p265 n289)
  have n1833 : ¬ m.v 231 ≤ m.v 19 := (fun tmp => neg_trans p870 tmp n289)
  have n2055 : ¬ m.v 167 ≤ m.v 19 := (fun tmp => neg_trans p874 tmp n289)
  have n1907 : ¬ m.v 239 ≤ m.v 19 := (fun tmp => neg_trans p898 tmp n289)
  have n2129 : ¬ m.v 175 ≤ m.v 19 := (fun tmp => neg_trans p902 tmp n289)
  have n3175 : ¬ m.v 31 ≤ m.v 20 := (fun tmp => c102873 m tmp n293)
  have n3249 : ¬ m.v 31 ≤ m.v 21 := (fun tmp => neg_trans tmp p265 n293)
  have n3163 : ¬ m.v 39 ≤ m.v 19 := (fun tmp => neg_trans p433 tmp n293)
  have n3237 : ¬ m.v 47 ≤ m.v 19 := (fun tmp => neg_trans p465 tmp n293)
  have n3186 : ¬ m.v 23 ≤ m.v 28 := (fun tmp => c102512 m tmp n295)
  have n2079 : ¬ m.v 23 ≤ m.v 156 := (fun tmp => c102525 m tmp n295)
  have n2153 : ¬ m.v 23 ≤ m.v 157 := (fun tmp => neg_trans tmp p259 n295)
  have n3260 : ¬ m.v 23 ≤ m.v 29 := (fun tmp => neg_trans tmp p263 n295)
  have n362 : ¬ m.q 175 = 1 := (fun tmp => c753 m p208 tmp)
  have n1722 : ¬ m.v 231 ≤ m.v 20 := (fun tmp => neg_trans p868 tmp n337)
  have n1618 : ¬ m.v 23 = m.v 231 := (fun tmp => neg_eq_right tmp n1615)
  have n1655 : ¬ m.v 23 = m.v 239 := (fun tmp => neg_eq_right tmp n1652)
  have n2072 : ¬ m.v 20 = m.v 159 := (fun tmp => neg_eq_right tmp n2067)
  have n2146 : ¬ m.v 21 = m.v 159 := (fun tmp => neg_eq_right tmp n2141)
  have n1724 : ¬ m.v 239 ≤ m.v 21 := (fun tmp => neg_trans p898 tmp n2141)
  have n1838 : ¬ m.v 19 = m.v 231 := (fun tmp => neg_eq_right tmp n1833)
  have n2060 : ¬ m.v 19 = m.v 167 := (fun tmp => neg_eq_right tmp n2055)
  have n1912 : ¬ m.v 19 = m.v 239 := (fun tmp => neg_eq_right tmp n1907)
  have n2134 : ¬ m.v 19 = m.v 175 := (fun tmp => neg_eq_right tmp n2129)
  have n3173 : ¬ m.v 20 = m.v 31 := (fun tmp => neg_eq_right tmp n3175)
  have n3247 : ¬ m.v 21 = m.v 31 := (fun tmp => neg_eq_right tmp n3249)
  have n3161 : ¬ m.v 19 = m.v 39 := (fun tmp => neg_eq_right tmp n3163)
  have n3235 : ¬ m.v 19 = m.v 47 := (fun tmp => neg_eq_right tmp n3237)
  have n3185 : ¬ m.v 23 = m.v 28 := (fun tmp => neg_eq_left tmp n3186)
  have n2085 : ¬ m.v 23 = m.v 156 := (fun tmp => neg_eq_left tmp n2079)
  have n2159 : ¬ m.v 23 = m.v 157 := (fun tmp => neg_eq_left tmp n2153)
  have n3259 : ¬ m.v 23 = m.v 29 := (fun tmp => neg_eq_left tmp n3260)
  have n1727 : ¬ m.v 20 = m.v 231 := (fun tmp => neg_eq_right tmp n1722)
  have n1728 : ¬ m.v 21 = m.v 239 := (fun tmp => neg_eq_right tmp n1724)
  have p1643 : m.v 39 = m.v 159 := Classical.byContradiction (fun tmp => c101094 m n283 n330 n424 n866 n1618 n1630 tmp n1727 n1739 n1752 n1838 n1850 n1863 n2060 n2072 n2085 n3161 n3173 n3185)
  have p1680 : m.v 47 = m.v 159 := Classical.byContradiction (fun tmp => c9002 m n253 n283 n362 n455 n894 n1655 n1667 tmp n1728 n1740 n1753 n1912 n1924 n1937 n2134 n2146 n2159 n3235 n3247 n3259)
  have p1640 : m.v 159 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_eq_right p1643 tmp)
  have p1676 : m.v 47 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_eq_left p1680 tmp)
  exact neg_trans p1676 p1640 n510

theorem c107464 (m : Model) : m.v 183 = m.v 239 → m.v 166 ≤ m.v 229 → m.v 29 ≤ m.v 22 → False := by
  intro p3234 p3228 p3224
  have n3225 : ¬ m.outer 1262 := (fun tmp => c7976 m p3234 tmp p3224)
  exact c7981 m p3234 n3225 p3228

theorem c107466 (m : Model) : m.v 183 = m.v 303 → m.v 37 ≤ m.v 22 → m.v 158 ≤ m.v 229 → False := by
  intro p3345 p3335 p3339
  have p3336 : m.outer 1326 := Classical.byContradiction (fun tmp => c8251 m p3345 tmp p3339)
  exact c8246 m p3345 p3336 p3335

theorem c107469 (m : Model) : ¬ 1 < m.q 95 → ¬ m.q 95 < 1 → False := by
  intro n68 n128
  have n129 : ¬ m.q 95 = 1 := (fun tmp => c107302 m tmp)
  exact c257 m n68 n128 n129

theorem c107470 (m : Model) : ¬ 1 < m.q 303 → ¬ m.q 303 = 1 → False := by
  intro n457 n502
  have n501 : ¬ m.q 303 < 1 := (fun tmp => c107016 m tmp)
  exact c1047 m n457 n501 n502

theorem c107471 (m : Model) : ¬ m.q 668 < 1 → ¬ m.q 668 = 1 → False := by
  intro n547 n548
  have n239 : ¬ 1 < m.q 668 := (fun tmp => c2256 m tmp)
  exact c1141 m n239 n547 n548

theorem c107472 (m : Model) : ¬ 1 < m.q 1263 → ¬ m.q 1263 = 1 → False := by
  intro n749 n894
  have n893 : ¬ m.q 1263 < 1 := (fun tmp => c107233 m tmp)
  exact c1905 m n749 n893 n894

theorem c107473 (m : Model) : ¬ 1 < m.q 1838 → ¬ m.q 1838 = 1 → False := by
  intro n923 n982
  have n981 : ¬ m.q 1838 < 1 := (fun tmp => c2243 m tmp)
  exact c2093 m n923 n981 n982

theorem c107474 (m : Model) : ¬ m.q 668 = 1 → ¬ m.q 110 = 1 → ¬ m.q 1838 = 1 → ¬ m.q 86 = 1 → ¬ m.q 94 = 1 → ¬ m.q 102 = 1 → ¬ m.q 87 = 1 → ¬ m.q 101 = 1 → ¬ m.q 103 = 1 → ¬ m.q 158 = 1 → ¬ m.q 159 = 1 → ¬ m.q 165 = 1 → ¬ m.q 166 = 1 → ¬ m.q 167 = 1 → ¬ m.q 174 = 1 → ¬ m.q 175 = 1 → ¬ m.q 111 = 1 → ¬ m.q 229 = 1 → ¬ m.q 230 = 1 → ¬ m.q 231 = 1 → ¬ m.q 238 = 1 → ¬ m.q 239 = 1 → ¬ m.q 119 = 1 → ¬ m.q 695 = 1 → ¬ m.q 303 = 1 → ¬ m.q 247 = 1 → ¬ m.q 1262 = 1 → ¬ m.q 1326 = 1 → ¬ m.q 671 = 1 → ¬ m.q 669 = 1 → ¬ m.q 677 = 1 → ¬ m.q 678 = 1 → ¬ m.q 670 = 1 → ¬ m.q 687 = 1 → ¬ m.q 679 = 1 → ¬ m.q 741 = 1 → ¬ m.q 742 = 1 → ¬ m.q 743 = 1 → ¬ m.q 686 = 1 → ¬ m.q 751 = 1 → ¬ m.q 750 = 1 → ¬ m.q 814 = 1 → ¬ m.q 1253 = 1 → ¬ m.q 183 = 1 → ¬ m.q 1255 = 1 → ¬ m.q 1254 = 1 → ¬ m.q 1263 = 1 → ¬ m.q 759 = 1 → ¬ m.q 302 = 1 → False := by
  intro n548 n192 n982 n51 n113 n160 n67 n145 n176 n268 n283 n298 n314 n330 n346 n362 n207 n394 n409 n424 n439 n455 n223 n674 n502 n471 n880 n922 n590 n562 n604 n618 n576 n660 n632 n688 n703 n718 n646 n748 n733 n778 n838 n378 n866 n852 n894 n763 n487
  have n4 : ¬ m.q 83 = 1 := (fun tmp => c101051 m tmp)
  have n19 : ¬ m.q 84 = 1 := (fun tmp => c101059 m tmp)
  have n35 : ¬ m.q 85 = 1 := (fun tmp => c107343 m tmp)
  have n82 : ¬ m.q 92 = 1 := (fun tmp => c101067 m tmp)
  have n97 : ¬ m.q 93 = 1 := (fun tmp => c107326 m tmp)
  have n129 : ¬ m.q 95 = 1 := (fun tmp => c107302 m tmp)
  have n238 : ¬ m.q 156 = 1 := (fun tmp => c101075 m tmp)
  have n253 : ¬ m.q 157 = 1 := (fun tmp => c107303 m tmp)
  have n517 : ¬ m.q 311 = 1 := (fun tmp => c107037 m tmp)
  have n533 : ¬ m.q 375 = 1 := (fun tmp => c107025 m tmp)
  have n793 : ¬ m.q 815 = 1 := (fun tmp => c107027 m tmp)
  have n808 : ¬ m.q 823 = 1 := (fun tmp => c107057 m tmp)
  have n823 : ¬ m.q 887 = 1 := (fun tmp => c107089 m tmp)
  have n908 : ¬ m.q 1271 = 1 := (fun tmp => c107236 m tmp)
  have n937 : ¬ m.q 1327 = 1 := (fun tmp => c107047 m tmp)
  have n952 : ¬ m.q 1335 = 1 := (fun tmp => c107097 m tmp)
  have n967 : ¬ m.q 1399 = 1 := (fun tmp => c107153 m tmp)
  have n996 : ¬ m.q 1839 = 1 := (fun tmp => c101016 m tmp)
  have n1010 : ¬ m.q 1847 = 1 := (fun tmp => c101025 m tmp)
  have n1024 : ¬ m.q 1911 = 1 := (fun tmp => c101034 m tmp)
  have n1039 : ¬ m.q 2423 = 1 := (fun tmp => c101043 m tmp)
  exact c2241 m n4 n19 n35 n51 n67 n82 n97 n113 n129 n145 n160 n176 n192 n207 n223 n238 n253 n268 n283 n298 n314 n330 n346 n362 n378 n394 n409 n424 n439 n455 n471 n487 n502 n517 n533 n548 n562 n576 n590 n604 n618 n632 n646 n660 n674 n688 n703 n718 n733 n748 n763 n778 n793 n808 n823 n838 n852 n866 n880 n894 n908 n922 n937 n952 n967 n982 n996 n1010 n1024 n1039

theorem c107475 (m : Model) : ¬ m.v 28 = m.v 84 → ¬ m.v 12 = m.v 19 → ¬ m.v 20 = m.v 83 → ¬ m.q 668 = 1 → ¬ m.v 12 = m.v 83 → ¬ m.v 28 = m.v 83 → False := by
  intro n1076 n2371 n1261 n548 n1631 n1113
  have n1052 : ¬ m.v 12 = m.v 156 := (fun tmp => c101795 m tmp)
  have n1064 : ¬ m.v 20 = m.v 92 := (fun tmp => c102349 m tmp)
  have n1089 : ¬ m.v 11 = m.v 156 := (fun tmp => c101571 m tmp)
  have n1101 : ¬ m.v 19 = m.v 92 := (fun tmp => c102084 m tmp)
  have n1237 : ¬ m.v 10 = m.v 156 := (fun tmp => c101327 m tmp)
  have n1249 : ¬ m.v 19 = m.v 84 := (fun tmp => c102067 m tmp)
  have n1607 : ¬ m.v 10 = m.v 92 := (fun tmp => c101265 m tmp)
  have n1619 : ¬ m.v 11 = m.v 84 := (fun tmp => c101501 m tmp)
  have n2347 : ¬ m.v 10 = m.v 28 := (fun tmp => c101193 m tmp)
  have n2359 : ¬ m.v 11 = m.v 20 := (fun tmp => c101438 m tmp)
  exact c101082 m n548 n1052 n1064 n1076 n1089 n1101 n1113 n1237 n1249 n1261 n1607 n1619 n1631 n2347 n2359 n2371

theorem c107476 (m : Model) : ¬ m.q 669 = 1 → ¬ m.v 21 = m.v 83 → ¬ m.v 29 = m.v 85 → ¬ m.v 13 = m.v 19 → ¬ m.v 13 = m.v 83 → ¬ m.v 29 = m.v 83 → False := by
  intro n562 n1298 n1086 n2408 n1668 n1150
  have n97 : ¬ m.q 93 = 1 := (fun tmp => c107326 m tmp)
  have n253 : ¬ m.q 157 = 1 := (fun tmp => c107303 m tmp)
  have n1126 : ¬ m.v 11 = m.v 157 := (fun tmp => c107337 m tmp)
  have n35 : ¬ m.q 85 = 1 := (fun tmp => c107343 m tmp)
  have n1073 : ¬ m.v 21 = m.v 93 := (fun tmp => c107362 m tmp)
  have n1138 : ¬ m.v 19 = m.v 93 := (fun tmp => c107363 m tmp)
  have n1061 : ¬ m.v 13 = m.v 157 := (fun tmp => c107366 m tmp)
  have n1274 : ¬ m.v 10 = m.v 157 := (fun tmp => c107336 m tmp)
  have n1286 : ¬ m.v 19 = m.v 85 := (fun tmp => c107376 m tmp)
  have n1644 : ¬ m.v 10 = m.v 93 := (fun tmp => c107364 m tmp)
  have n1656 : ¬ m.v 11 = m.v 85 := (fun tmp => c107377 m tmp)
  have n2384 : ¬ m.v 10 = m.v 29 := (fun tmp => c107340 m tmp)
  have n2396 : ¬ m.v 11 = m.v 21 := (fun tmp => c107344 m tmp)
  exact c101083 m n35 n97 n253 n562 n1061 n1073 n1086 n1126 n1138 n1150 n1274 n1286 n1298 n1644 n1656 n1668 n2384 n2396 n2408

theorem c107477 (m : Model) : ¬ m.v 31 = m.v 87 → ¬ m.v 23 = m.v 83 → ¬ m.q 87 = 1 → ¬ m.v 11 = m.v 23 → ¬ m.q 159 = 1 → ¬ m.v 15 = m.v 159 → ¬ m.v 11 = m.v 159 → ¬ m.v 19 = m.v 95 → ¬ m.v 23 = m.v 95 → ¬ m.v 10 = m.v 159 → ¬ m.v 19 = m.v 87 → ¬ m.q 671 = 1 → ¬ m.v 10 = m.v 95 → ¬ m.v 11 = m.v 87 → ¬ m.v 31 = m.v 83 → ¬ m.v 15 = m.v 83 → ¬ m.v 10 = m.v 31 → ¬ m.v 15 = m.v 19 → False := by
  intro n1088 n1372 n67 n2470 n283 n1063 n1200 n1212 n1075 n1348 n1360 n590 n1718 n1730 n1224 n1742 n2458 n2482
  have n129 : ¬ m.q 95 = 1 := (fun tmp => c107302 m tmp)
  exact c101085 m n67 n129 n283 n590 n1063 n1075 n1088 n1200 n1212 n1224 n1348 n1360 n1372 n1718 n1730 n1742 n2458 n2470 n2482

theorem c107478 (m : Model) : ¬ m.v 20 = m.v 101 → ¬ m.v 37 = m.v 84 → ¬ m.v 21 = m.v 84 → ¬ m.q 101 = 1 → ¬ m.q 165 = 1 → ¬ m.v 13 = m.v 165 → ¬ m.v 12 = m.v 85 → ¬ m.v 20 = m.v 85 → ¬ m.v 21 = m.v 101 → ¬ m.v 12 = m.v 165 → ¬ m.v 10 = m.v 165 → ¬ m.v 13 = m.v 20 → ¬ m.v 13 = m.v 84 → ¬ m.v 10 = m.v 101 → ¬ m.q 677 = 1 → ¬ m.v 10 = m.v 37 → ¬ m.v 12 = m.v 21 → ¬ m.v 37 = m.v 85 → False := by
  intro n1147 n1160 n1409 n145 n298 n1098 n1767 n1397 n1110 n1135 n1385 n2519 n1779 n1755 n604 n2495 n2507 n1123
  have n35 : ¬ m.q 85 = 1 := (fun tmp => c107343 m tmp)
  exact c101086 m n35 n145 n298 n604 n1098 n1110 n1123 n1135 n1147 n1160 n1385 n1397 n1409 n1755 n1767 n1779 n2495 n2507 n2519

theorem c107479 (m : Model) : ¬ m.v 21 = m.v 86 → ¬ m.v 22 = m.v 110 → ¬ m.q 86 = 1 → ¬ m.v 14 = m.v 85 → ¬ m.v 14 = m.v 21 → ¬ m.q 110 = 1 → ¬ m.v 46 = m.v 86 → ¬ m.q 174 = 1 → ¬ m.v 14 = m.v 174 → ¬ m.v 13 = m.v 174 → ¬ m.v 21 = m.v 110 → ¬ m.v 10 = m.v 174 → ¬ m.q 686 = 1 → ¬ m.v 10 = m.v 110 → ¬ m.v 13 = m.v 86 → ¬ m.v 46 = m.v 85 → ¬ m.v 10 = m.v 46 → ¬ m.v 13 = m.v 22 → ¬ m.v 22 = m.v 85 → False := by
  intro n1508 n1148 n51 n1890 n2630 n192 n1161 n346 n1136 n1173 n1185 n1496 n646 n1866 n1878 n1198 n2606 n2618 n1520
  have n35 : ¬ m.q 85 = 1 := (fun tmp => c107343 m tmp)
  exact c8985 m n35 n51 n192 n346 n646 n1136 n1148 n1161 n1173 n1185 n1198 n1496 n1508 n1520 n1866 n1878 n1890 n2606 n2618 n2630

theorem c107480 (m : Model) : ¬ m.v 21 = m.v 87 → ¬ m.v 10 = m.v 111 → ¬ m.q 87 = 1 → ¬ m.v 23 = m.v 85 → ¬ m.v 47 = m.v 87 → ¬ m.q 111 = 1 → ¬ m.v 15 = m.v 85 → ¬ m.q 175 = 1 → ¬ m.v 15 = m.v 175 → ¬ m.v 13 = m.v 175 → ¬ m.v 10 = m.v 47 → ¬ m.v 13 = m.v 23 → ¬ m.v 23 = m.v 111 → ¬ m.v 10 = m.v 175 → ¬ m.v 13 = m.v 87 → ¬ m.v 21 = m.v 111 → ¬ m.q 687 = 1 → ¬ m.v 15 = m.v 21 → ¬ m.v 47 = m.v 85 → False := by
  intro n1545 n1903 n67 n1557 n1162 n207 n1927 n362 n1137 n1210 n2643 n2655 n1149 n1533 n1915 n1222 n660 n2667 n1235
  have n35 : ¬ m.q 85 = 1 := (fun tmp => c107343 m tmp)
  exact c8986 m n35 n67 n207 n362 n660 n1137 n1149 n1162 n1210 n1222 n1235 n1533 n1545 n1557 n1903 n1915 n1927 n2643 n2655 n2667

theorem c107481 (m : Model) : ¬ m.v 28 = m.v 93 → ¬ m.v 28 = m.v 101 → ¬ m.v 13 = m.v 28 → ¬ m.q 741 = 1 → ¬ m.q 229 = 1 → ¬ m.v 11 = m.v 101 → ¬ m.q 101 = 1 → ¬ m.v 13 = m.v 229 → ¬ m.v 12 = m.v 229 → ¬ m.v 11 = m.v 229 → ¬ m.v 29 = m.v 101 → ¬ m.v 37 = m.v 93 → ¬ m.v 29 = m.v 92 → ¬ m.v 12 = m.v 93 → ¬ m.v 13 = m.v 92 → ¬ m.v 11 = m.v 37 → ¬ m.v 12 = m.v 29 → ¬ m.v 37 = m.v 92 → False := by
  intro n1406 n1295 n2741 n688 n394 n1977 n145 n1246 n1283 n1394 n1258 n1271 n1419 n1989 n2001 n2717 n2729 n1308
  have n97 : ¬ m.q 93 = 1 := (fun tmp => c107326 m tmp)
  exact c101089 m n97 n145 n394 n688 n1246 n1258 n1271 n1283 n1295 n1308 n1394 n1406 n1419 n1977 n1989 n2001 n2717 n2729 n2741

theorem c107482 (m : Model) : ¬ m.v 28 = m.v 95 → ¬ m.v 15 = m.v 231 → ¬ m.q 103 = 1 → ¬ m.v 15 = m.v 92 → ¬ m.v 31 = m.v 103 → ¬ m.q 743 = 1 → ¬ m.v 12 = m.v 231 → ¬ m.v 28 = m.v 103 → ¬ m.v 39 = m.v 95 → ¬ m.v 31 = m.v 92 → ¬ m.v 15 = m.v 28 → ¬ m.v 11 = m.v 231 → ¬ m.q 231 = 1 → ¬ m.v 12 = m.v 95 → ¬ m.v 11 = m.v 103 → ¬ m.v 11 = m.v 39 → ¬ m.v 12 = m.v 31 → ¬ m.v 39 = m.v 92 → False := by
  intro n1480 n1248 n176 n2075 n1260 n718 n1357 n1369 n1273 n1493 n2815 n1468 n424 n2063 n2051 n2791 n2803 n1382
  have n129 : ¬ m.q 95 = 1 := (fun tmp => c107302 m tmp)
  exact c101091 m n129 n176 n424 n718 n1248 n1260 n1273 n1357 n1369 n1382 n1468 n1480 n1493 n2051 n2063 n2075 n2791 n2803 n2815

theorem c107483 (m : Model) : ¬ m.v 13 = m.v 238 → ¬ m.q 110 = 1 → ¬ m.q 94 = 1 → ¬ m.v 11 = m.v 46 → ¬ m.v 11 = m.v 110 → ¬ m.v 46 = m.v 93 → ¬ m.v 14 = m.v 238 → ¬ m.v 13 = m.v 30 → ¬ m.v 29 = m.v 110 → ¬ m.q 238 = 1 → ¬ m.v 11 = m.v 238 → ¬ m.v 29 = m.v 94 → ¬ m.q 750 = 1 → ¬ m.v 30 = m.v 110 → ¬ m.v 13 = m.v 94 → ¬ m.v 30 = m.v 93 → ¬ m.v 14 = m.v 29 → ¬ m.v 14 = m.v 93 → ¬ m.v 46 = m.v 94 → False := by
  intro n1321 n192 n113 n2828 n2088 n1346 n1284 n2840 n1333 n439 n1505 n1517 n733 n1296 n2100 n1530 n2852 n2112 n1309
  have n97 : ¬ m.q 93 = 1 := (fun tmp => c107326 m tmp)
  exact c8991 m n97 n113 n192 n439 n733 n1284 n1296 n1309 n1321 n1333 n1346 n1505 n1517 n1530 n2088 n2100 n2112 n2828 n2840 n2852

theorem c107486 (m : Model) : ¬ m.v 13 = m.v 39 → ¬ m.v 39 = m.v 111 → ¬ m.v 12 = m.v 111 → ¬ m.q 103 = 1 → ¬ m.q 111 = 1 → ¬ m.v 15 = m.v 303 → ¬ m.v 37 = m.v 103 → ¬ m.v 12 = m.v 303 → ¬ m.v 15 = m.v 37 → ¬ m.v 37 = m.v 111 → ¬ m.q 101 = 1 → ¬ m.v 39 = m.v 101 → ¬ m.q 303 = 1 → ¬ m.v 47 = m.v 103 → ¬ m.v 13 = m.v 103 → ¬ m.v 13 = m.v 303 → ¬ m.v 47 = m.v 101 → ¬ m.v 15 = m.v 101 → ¬ m.v 12 = m.v 47 → False := by
  intro n2988 n1408 n2236 n176 n207 n1396 n1555 n1543 n3000 n1481 n145 n1568 n502 n1421 n2248 n1469 n1494 n2260 n2976
  have n793 : ¬ m.q 815 = 1 := (fun tmp => c107027 m tmp)
  exact c8995 m n145 n176 n207 n502 n793 n1396 n1408 n1421 n1469 n1481 n1494 n1543 n1555 n1568 n2236 n2248 n2260 n2976 n2988 n3000

theorem c107489 (m : Model) : ¬ m.v 19 = m.v 229 → ¬ m.v 28 = m.v 157 → ¬ m.q 165 = 1 → ¬ m.q 229 = 1 → ¬ m.v 21 = m.v 156 → ¬ m.v 19 = m.v 37 → ¬ m.v 29 = m.v 156 → ¬ m.v 21 = m.v 229 → ¬ m.v 29 = m.v 165 → ¬ m.v 28 = m.v 165 → ¬ m.v 20 = m.v 229 → ¬ m.v 21 = m.v 28 → ¬ m.v 19 = m.v 165 → ¬ m.v 20 = m.v 29 → ¬ m.q 1253 = 1 → ¬ m.v 37 = m.v 156 → ¬ m.v 37 = m.v 157 → ¬ m.v 20 = m.v 157 → False := by
  intro n1764 n1776 n298 n394 n2011 n3087 n1789 n1616 n1628 n1665 n1653 n3111 n1986 n3099 n838 n1678 n1641 n1998
  have n253 : ¬ m.q 157 = 1 := (fun tmp => c107303 m tmp)
  exact c101092 m n253 n298 n394 n838 n1616 n1628 n1641 n1653 n1665 n1678 n1764 n1776 n1789 n1986 n1998 n2011 n3087 n3099 n3111

theorem c107490 (m : Model) : ¬ m.v 19 = m.v 174 → ¬ m.v 29 = m.v 158 → ¬ m.v 22 = m.v 157 → ¬ m.q 174 = 1 → ¬ m.v 22 = m.v 238 → ¬ m.v 30 = m.v 174 → ¬ m.q 1262 = 1 → ¬ m.q 238 = 1 → ¬ m.v 29 = m.v 174 → ¬ m.v 21 = m.v 238 → ¬ m.v 19 = m.v 238 → ¬ m.q 158 = 1 → ¬ m.v 46 = m.v 157 → ¬ m.v 21 = m.v 30 → ¬ m.v 46 = m.v 158 → ¬ m.v 30 = m.v 157 → ¬ m.v 19 = m.v 46 → ¬ m.v 21 = m.v 158 → ¬ m.v 22 = m.v 29 → False := by
  intro n2097 n1887 n2122 n346 n1654 n1666 n880 n439 n1703 n1691 n1875 n268 n1716 n3210 n1679 n1900 n3198 n2109 n3222
  have n253 : ¬ m.q 157 = 1 := (fun tmp => c107303 m tmp)
  exact c9001 m n253 n268 n346 n439 n880 n1654 n1666 n1679 n1691 n1703 n1716 n1875 n1887 n1900 n2097 n2109 n2122 n3198 n3210 n3222

theorem c107491 (m : Model) : ¬ m.v 29 = m.v 159 → ¬ m.v 21 = m.v 159 → ¬ m.v 31 = m.v 157 → ¬ m.q 175 = 1 → ¬ m.v 23 = m.v 157 → ¬ m.v 47 = m.v 159 → ¬ m.v 19 = m.v 47 → ¬ m.v 19 = m.v 239 → ¬ m.q 239 = 1 → ¬ m.v 21 = m.v 239 → ¬ m.v 31 = m.v 175 → ¬ m.v 19 = m.v 175 → ¬ m.v 29 = m.v 175 → ¬ m.q 159 = 1 → ¬ m.v 47 = m.v 157 → ¬ m.q 1263 = 1 → ¬ m.v 23 = m.v 29 → ¬ m.v 23 = m.v 239 → ¬ m.v 21 = m.v 31 → False := by
  intro n1924 n2146 n1937 n362 n2159 n1680 n3235 n1912 n455 n1728 n1667 n2134 n1740 n283 n1753 n894 n3259 n1655 n3247
  have n253 : ¬ m.q 157 = 1 := (fun tmp => c107303 m tmp)
  exact c9002 m n253 n283 n362 n455 n894 n1655 n1667 n1680 n1728 n1740 n1753 n1912 n1924 n1937 n2134 n2146 n2159 n3235 n3247 n3259

theorem c107492 (m : Model) : ¬ m.v 30 = m.v 159 → ¬ m.v 22 = m.v 31 → ¬ m.v 19 = m.v 247 → ¬ m.q 159 = 1 → ¬ m.q 183 = 1 → ¬ m.q 247 = 1 → ¬ m.v 19 = m.v 183 → ¬ m.v 22 = m.v 247 → ¬ m.v 30 = m.v 183 → ¬ m.v 55 = m.v 159 → ¬ m.v 55 = m.v 158 → ¬ m.v 23 = m.v 247 → ¬ m.q 158 = 1 → ¬ m.v 19 = m.v 55 → ¬ m.v 31 = m.v 158 → ¬ m.v 23 = m.v 158 → ¬ m.v 23 = m.v 30 → ¬ m.v 31 = m.v 183 → ¬ m.v 22 = m.v 159 → False := by
  intro n1961 n3284 n1949 n283 n378 n471 n2171 n1729 n1741 n1717 n1754 n1692 n268 n3272 n1974 n2196 n3296 n1704 n2183
  have n908 : ¬ m.q 1271 = 1 := (fun tmp => c107236 m tmp)
  exact c9003 m n268 n283 n378 n471 n908 n1692 n1704 n1717 n1729 n1741 n1754 n1949 n1961 n1974 n2171 n2183 n2196 n3272 n3284 n3296

theorem c107493 (m : Model) : ¬ m.v 39 = m.v 165 → ¬ m.v 47 = m.v 167 → ¬ m.q 165 = 1 → ¬ m.v 21 = m.v 303 → ¬ m.q 175 = 1 → ¬ m.v 23 = m.v 37 → ¬ m.v 39 = m.v 175 → ¬ m.v 23 = m.v 303 → ¬ m.q 167 = 1 → ¬ m.v 20 = m.v 303 → ¬ m.v 37 = m.v 175 → ¬ m.v 37 = m.v 167 → ¬ m.v 47 = m.v 165 → ¬ m.v 20 = m.v 175 → ¬ m.v 21 = m.v 167 → ¬ m.v 23 = m.v 165 → ¬ m.v 20 = m.v 47 → ¬ m.v 21 = m.v 39 → ¬ m.q 303 = 1 → False := by
  intro n1938 n1791 n298 n1839 n362 n3370 n1778 n1766 n330 n1913 n1851 n1925 n1864 n2245 n2257 n2270 n3346 n3358 n502
  have n937 : ¬ m.q 1327 = 1 := (fun tmp => c107047 m tmp)
  exact c9005 m n298 n330 n362 n502 n937 n1766 n1778 n1791 n1839 n1851 n1864 n1913 n1925 n1938 n2245 n2257 n2270 n3346 n3358 n3370

theorem c107494 (m : Model) : ¬ m.v 23 = m.v 38 → ¬ m.v 23 = m.v 166 → ¬ m.q 166 = 1 → ¬ m.q 167 = 1 → ¬ m.q 183 = 1 → ¬ m.v 55 = m.v 167 → ¬ m.v 22 = m.v 311 → ¬ m.v 38 = m.v 183 → ¬ m.v 38 = m.v 167 → ¬ m.v 20 = m.v 311 → ¬ m.v 39 = m.v 183 → ¬ m.v 22 = m.v 39 → ¬ m.v 20 = m.v 183 → ¬ m.v 22 = m.v 167 → ¬ m.v 39 = m.v 166 → ¬ m.v 23 = m.v 311 → ¬ m.v 20 = m.v 55 → ¬ m.v 55 = m.v 166 → False := by
  intro n3407 n2307 n314 n330 n378 n1828 n1840 n1852 n1962 n1950 n1815 n3395 n2282 n2294 n1975 n1803 n3383 n1865
  have n952 : ¬ m.q 1335 = 1 := (fun tmp => c107097 m tmp)
  have n517 : ¬ m.q 311 = 1 := (fun tmp => c107037 m tmp)
  exact c9006 m n314 n330 n378 n517 n952 n1803 n1815 n1828 n1840 n1852 n1865 n1950 n1962 n1975 n2282 n2294 n2307 n3383 n3395 n3407

theorem c107495 (m : Model) : ¬ m.v 55 = m.v 175 → ¬ m.v 47 = m.v 174 → ¬ m.v 46 = m.v 175 → ¬ m.q 175 = 1 → ¬ m.q 183 = 1 → ¬ m.v 47 = m.v 183 → ¬ m.q 174 = 1 → ¬ m.v 23 = m.v 46 → ¬ m.v 55 = m.v 174 → ¬ m.v 22 = m.v 175 → ¬ m.v 23 = m.v 375 → ¬ m.v 46 = m.v 183 → ¬ m.v 21 = m.v 183 → ¬ m.v 22 = m.v 375 → ¬ m.v 21 = m.v 375 → ¬ m.v 21 = m.v 55 → ¬ m.v 22 = m.v 47 → ¬ m.v 23 = m.v 174 → False := by
  intro n1902 n1976 n1963 n362 n378 n1889 n346 n3444 n1939 n2331 n1877 n1926 n2319 n1914 n1951 n3420 n3432 n2344
  have n967 : ¬ m.q 1399 = 1 := (fun tmp => c107153 m tmp)
  have n533 : ¬ m.q 375 = 1 := (fun tmp => c107025 m tmp)
  exact c9007 m n346 n362 n378 n533 n967 n1877 n1889 n1902 n1914 n1926 n1939 n1951 n1963 n1976 n2319 n2331 n2344 n3420 n3432 n3444

theorem c107496 (m : Model) : ¬ m.v 39 = m.v 230 → ¬ m.v 55 = m.v 231 → ¬ m.q 230 = 1 → ¬ m.v 30 = m.v 39 → ¬ m.q 247 = 1 → ¬ m.q 231 = 1 → ¬ m.v 28 = m.v 55 → ¬ m.v 30 = m.v 231 → ¬ m.v 38 = m.v 247 → ¬ m.v 31 = m.v 311 → ¬ m.v 39 = m.v 247 → ¬ m.v 30 = m.v 311 → ¬ m.v 28 = m.v 247 → ¬ m.v 38 = m.v 231 → ¬ m.v 28 = m.v 311 → ¬ m.v 55 = m.v 230 → ¬ m.v 31 = m.v 230 → ¬ m.v 31 = m.v 38 → False := by
  intro n2197 n2050 n409 n3543 n471 n424 n3531 n2295 n2074 n2025 n2037 n2062 n2283 n2184 n2172 n2087 n2308 n3555
  have n517 : ¬ m.q 311 = 1 := (fun tmp => c107037 m tmp)
  exact c101096 m n409 n424 n471 n517 n2025 n2037 n2050 n2062 n2074 n2087 n2172 n2184 n2197 n2283 n2295 n2308 n3531 n3543 n3555

theorem c107497 (m : Model) : ¬ m.v 55 = m.v 238 → ¬ m.v 47 = m.v 238 → ¬ m.q 238 = 1 → ¬ m.q 239 = 1 → ¬ m.v 30 = m.v 47 → ¬ m.q 247 = 1 → ¬ m.v 29 = m.v 55 → ¬ m.v 30 = m.v 239 → ¬ m.v 46 = m.v 247 → ¬ m.v 29 = m.v 375 → ¬ m.v 29 = m.v 247 → ¬ m.v 47 = m.v 247 → ¬ m.v 31 = m.v 375 → ¬ m.v 46 = m.v 239 → ¬ m.v 30 = m.v 375 → ¬ m.v 31 = m.v 238 → ¬ m.v 31 = m.v 46 → ¬ m.v 55 = m.v 239 → False := by
  intro n2161 n2198 n439 n455 n3580 n471 n3568 n2332 n2148 n2173 n2320 n2111 n2099 n2185 n2136 n2345 n3592 n2124
  have n533 : ¬ m.q 375 = 1 := (fun tmp => c107025 m tmp)
  exact c101097 m n439 n455 n471 n533 n2099 n2111 n2124 n2136 n2148 n2161 n2173 n2185 n2198 n2320 n2332 n2345 n3568 n3580 n3592

theorem c107498 (m : Model) : ¬ m.v 47 = m.v 302 → ¬ m.v 39 = m.v 46 → ¬ m.q 303 = 1 → ¬ m.q 302 = 1 → ¬ m.v 37 = m.v 375 → ¬ m.v 55 = m.v 302 → ¬ m.v 37 = m.v 311 → ¬ m.v 38 = m.v 303 → ¬ m.v 39 = m.v 302 → ¬ m.v 37 = m.v 55 → ¬ m.v 38 = m.v 47 → ¬ m.v 55 = m.v 303 → False := by
  intro n2309 n3629 n502 n487 n2284 n2272 n2321 n2333 n2346 n3605 n3617 n2235
  have n517 : ¬ m.q 311 = 1 := (fun tmp => c107037 m tmp)
  have n2210 : ¬ m.v 39 = m.v 375 := (fun tmp => c107149 m tmp)
  have n2222 : ¬ m.v 47 = m.v 311 := (fun tmp => c107024 m tmp)
  have n533 : ¬ m.q 375 = 1 := (fun tmp => c107025 m tmp)
  have n2247 : ¬ m.v 38 = m.v 375 := (fun tmp => c107151 m tmp)
  have n2259 : ¬ m.v 46 = m.v 311 := (fun tmp => c107194 m tmp)
  have n2296 : ¬ m.v 46 = m.v 303 := (fun tmp => c107193 m tmp)
  exact c101098 m n487 n502 n517 n533 n2210 n2222 n2235 n2247 n2259 n2272 n2284 n2296 n2309 n2321 n2333 n2346 n3605 n3617 n3629

theorem c107499 (m : Model) : ¬ m.v 95 = m.v 158 → ¬ m.v 87 = m.v 158 → ¬ m.q 670 = 1 → ¬ m.q 671 = 1 → ¬ m.q 759 = 1 → ¬ m.v 87 = m.v 247 → ¬ m.v 86 = m.v 159 → ¬ m.q 695 = 1 → ¬ m.v 94 = m.v 183 → ¬ m.v 119 = m.v 159 → ¬ m.v 95 = m.v 183 → ¬ m.v 86 = m.v 247 → ¬ m.v 119 = m.v 158 → ¬ m.v 83 = m.v 183 → ¬ m.v 83 = m.v 247 → ¬ m.v 87 = m.v 94 → ¬ m.v 94 = m.v 159 → ¬ m.v 86 = m.v 95 → ¬ m.v 83 = m.v 119 → False := by
  intro n2714 n2936 n576 n590 n763 n2432 n2923 n674 n2481 n2457 n2444 n2469 n2494 n2911 n2689 n3306 n2701 n3293 n3281
  have n908 : ¬ m.q 1271 = 1 := (fun tmp => c107236 m tmp)
  exact c9018 m n576 n590 n674 n763 n908 n2432 n2444 n2457 n2469 n2481 n2494 n2689 n2701 n2714 n2911 n2923 n2936 n3281 n3293 n3306

theorem c107501 (m : Model) : ¬ m.v 103 = m.v 166 → ¬ m.v 119 = m.v 166 → ¬ m.q 678 = 1 → ¬ m.q 679 = 1 → ¬ m.v 87 = m.v 311 → ¬ m.v 86 = m.v 167 → ¬ m.v 103 = m.v 183 → ¬ m.v 102 = m.v 183 → ¬ m.v 102 = m.v 167 → ¬ m.v 86 = m.v 311 → ¬ m.q 695 = 1 → ¬ m.v 119 = m.v 167 → ¬ m.v 84 = m.v 183 → ¬ m.v 84 = m.v 311 → ¬ m.v 87 = m.v 166 → ¬ m.v 84 = m.v 119 → ¬ m.v 86 = m.v 103 → ¬ m.v 87 = m.v 102 → False := by
  intro n2715 n2605 n618 n632 n2543 n3034 n2555 n2592 n2702 n2580 n674 n2568 n3022 n2690 n3047 n3392 n3404 n3417
  have n952 : ¬ m.q 1335 = 1 := (fun tmp => c107097 m tmp)
  have n808 : ¬ m.q 823 = 1 := (fun tmp => c107057 m tmp)
  exact c9021 m n618 n632 n674 n808 n952 n2543 n2555 n2568 n2580 n2592 n2605 n2690 n2702 n2715 n3022 n3034 n3047 n3392 n3404 n3417

theorem c107502 (m : Model) : ¬ m.v 119 = m.v 174 → ¬ m.v 111 = m.v 174 → ¬ m.q 686 = 1 → ¬ m.q 687 = 1 → ¬ m.v 110 = m.v 175 → ¬ m.v 85 = m.v 119 → ¬ m.q 695 = 1 → ¬ m.v 110 = m.v 183 → ¬ m.v 87 = m.v 375 → ¬ m.v 86 = m.v 375 → ¬ m.v 111 = m.v 183 → ¬ m.v 85 = m.v 375 → ¬ m.v 85 = m.v 183 → ¬ m.v 86 = m.v 175 → ¬ m.v 87 = m.v 174 → ¬ m.v 87 = m.v 110 → ¬ m.v 119 = m.v 175 → ¬ m.v 86 = m.v 111 → False := by
  intro n2679 n2716 n646 n660 n2703 n3429 n674 n2666 n2617 n2654 n2629 n2691 n3059 n3071 n3084 n3454 n2642 n3441
  have n967 : ¬ m.q 1399 = 1 := (fun tmp => c107153 m tmp)
  have n823 : ¬ m.q 887 = 1 := (fun tmp => c107089 m tmp)
  exact c9022 m n646 n660 n674 n823 n967 n2617 n2629 n2642 n2654 n2666 n2679 n2691 n2703 n2716 n3059 n3071 n3084 n3429 n3441 n3454

theorem c107503 (m : Model) : ¬ m.v 111 = m.v 229 → ¬ m.v 103 = m.v 229 → ¬ m.q 741 = 1 → ¬ m.v 95 = m.v 229 → ¬ m.q 751 = 1 → ¬ m.v 92 = m.v 239 → ¬ m.v 92 = m.v 111 → ¬ m.v 93 = m.v 231 → ¬ m.q 743 = 1 → ¬ m.v 93 = m.v 303 → ¬ m.v 101 = m.v 239 → ¬ m.v 101 = m.v 231 → ¬ m.v 95 = m.v 101 → ¬ m.v 111 = m.v 231 → ¬ m.v 103 = m.v 239 → ¬ m.v 95 = m.v 303 → ¬ m.v 92 = m.v 303 → ¬ m.v 93 = m.v 103 → False := by
  intro n2826 n2900 n688 n3011 n748 n2986 n3503 n2998 n718 n2801 n2813 n2887 n3528 n2753 n2740 n2728 n2875 n3515
  have n793 : ¬ m.q 815 = 1 := (fun tmp => c107027 m tmp)
  exact c101099 m n688 n718 n748 n793 n2728 n2740 n2753 n2801 n2813 n2826 n2875 n2887 n2900 n2986 n2998 n3011 n3503 n3515 n3528

theorem c107504 (m : Model) : ¬ m.v 119 = m.v 230 → ¬ m.v 119 = m.v 231 → ¬ m.q 742 = 1 → ¬ m.q 759 = 1 → ¬ m.v 95 = m.v 311 → ¬ m.v 103 = m.v 247 → ¬ m.v 94 = m.v 311 → ¬ m.v 102 = m.v 247 → ¬ m.q 743 = 1 → ¬ m.v 94 = m.v 231 → ¬ m.v 102 = m.v 231 → ¬ m.v 95 = m.v 102 → ¬ m.v 92 = m.v 311 → ¬ m.v 94 = m.v 103 → ¬ m.v 95 = m.v 230 → ¬ m.v 103 = m.v 230 → ¬ m.v 92 = m.v 119 → ¬ m.v 92 = m.v 247 → False := by
  intro n2827 n2790 n703 n763 n2765 n2777 n2802 n2814 n718 n3035 n2924 n3565 n2912 n3552 n3048 n2937 n3540 n3023
  have n808 : ¬ m.q 823 = 1 := (fun tmp => c107057 m tmp)
  exact c101100 m n703 n718 n763 n808 n2765 n2777 n2790 n2802 n2814 n2827 n2912 n2924 n2937 n3023 n3035 n3048 n3540 n3552 n3565

theorem c107505 (m : Model) : ¬ m.v 119 = m.v 238 → ¬ m.v 119 = m.v 239 → ¬ m.q 751 = 1 → ¬ m.q 759 = 1 → ¬ m.v 95 = m.v 375 → ¬ m.v 111 = m.v 247 → ¬ m.v 94 = m.v 375 → ¬ m.v 94 = m.v 111 → ¬ m.q 750 = 1 → ¬ m.v 94 = m.v 239 → ¬ m.v 95 = m.v 110 → ¬ m.v 111 = m.v 238 → ¬ m.v 93 = m.v 375 → ¬ m.v 93 = m.v 247 → ¬ m.v 110 = m.v 239 → ¬ m.v 93 = m.v 119 → ¬ m.v 110 = m.v 247 → ¬ m.v 95 = m.v 238 → False := by
  intro n2901 n2864 n748 n763 n2839 n2851 n2876 n3589 n733 n3072 n3602 n2938 n2913 n3060 n2925 n3577 n2888 n3085
  have n823 : ¬ m.q 887 = 1 := (fun tmp => c107089 m tmp)
  exact c101101 m n733 n748 n763 n823 n2839 n2851 n2864 n2876 n2888 n2901 n2913 n2925 n2938 n3060 n3072 n3085 n3577 n3589 n3602

theorem c107506 (m : Model) : ¬ m.v 119 = m.v 303 → ¬ m.v 119 = m.v 302 → ¬ m.q 814 = 1 → ¬ m.v 111 = m.v 302 → ¬ m.v 103 = m.v 302 → ¬ m.v 103 = m.v 110 → False := by
  intro n2975 n3012 n778 n3049 n3086 n3639
  have n793 : ¬ m.q 815 = 1 := (fun tmp => c107027 m tmp)
  have n823 : ¬ m.q 887 = 1 := (fun tmp => c107089 m tmp)
  have n808 : ¬ m.q 823 = 1 := (fun tmp => c107057 m tmp)
  have n2962 : ¬ m.v 111 = m.v 311 := (fun tmp => c107127 m tmp)
  have n2950 : ¬ m.v 103 = m.v 375 := (fun tmp => c107131 m tmp)
  have n2987 : ¬ m.v 102 = m.v 375 := (fun tmp => c107185 m tmp)
  have n2999 : ¬ m.v 110 = m.v 311 := (fun tmp => c107208 m tmp)
  have n3024 : ¬ m.v 101 = m.v 375 := (fun tmp => c107135 m tmp)
  have n3036 : ¬ m.v 110 = m.v 303 := (fun tmp => c107186 m tmp)
  have n3061 : ¬ m.v 101 = m.v 311 := (fun tmp => c107134 m tmp)
  have n3073 : ¬ m.v 102 = m.v 303 := (fun tmp => c107188 m tmp)
  have n3614 : ¬ m.v 101 = m.v 119 := (fun tmp => c107191 m tmp)
  have n3626 : ¬ m.v 102 = m.v 111 := (fun tmp => c107189 m tmp)
  exact c101102 m n778 n793 n808 n823 n2950 n2962 n2975 n2987 n2999 n3012 n3024 n3036 n3049 n3061 n3073 n3086 n3614 n3626 n3639

theorem c107507 (m : Model) : ¬ m.v 175 = m.v 231 → ¬ m.v 159 = m.v 165 → ¬ m.v 167 = m.v 229 → ¬ m.v 156 = m.v 303 → ¬ m.v 159 = m.v 229 → ¬ m.q 1263 = 1 → ¬ m.v 159 = m.v 303 → ¬ m.v 157 = m.v 303 → ¬ m.v 165 = m.v 239 → ¬ m.v 175 = m.v 229 → ¬ m.v 167 = m.v 239 → ¬ m.q 1253 = 1 → ¬ m.v 165 = m.v 231 → ¬ m.v 156 = m.v 239 → ¬ m.v 157 = m.v 231 → ¬ m.v 156 = m.v 175 → ¬ m.v 157 = m.v 167 → ¬ m.q 1255 = 1 → False := by
  intro n3123 n3529 n3270 n3245 n3381 n894 n3098 n3171 n3183 n3196 n3110 n838 n3257 n3356 n3368 n3504 n3516 n866
  have n937 : ¬ m.q 1327 = 1 := (fun tmp => c107047 m tmp)
  exact c101103 m n838 n866 n894 n937 n3098 n3110 n3123 n3171 n3183 n3196 n3245 n3257 n3270 n3356 n3368 n3381 n3504 n3516 n3529

theorem c107508 (m : Model) : ¬ m.v 183 = m.v 231 → ¬ m.v 167 = m.v 230 → ¬ m.q 1254 = 1 → ¬ m.q 1255 = 1 → ¬ m.v 158 = m.v 167 → ¬ m.v 158 = m.v 231 → ¬ m.v 166 = m.v 231 → ¬ m.v 183 = m.v 230 → ¬ m.v 156 = m.v 311 → ¬ m.v 159 = m.v 230 → ¬ m.v 159 = m.v 166 → ¬ m.v 156 = m.v 247 → ¬ m.v 156 = m.v 183 → False := by
  intro n3160 n3307 n852 n866 n3553 n3405 n3294 n3197 n3282 n3418 n3566 n3393 n3541
  have n908 : ¬ m.q 1271 = 1 := (fun tmp => c107236 m tmp)
  have n3135 : ¬ m.v 159 = m.v 311 := (fun tmp => c107267 m tmp)
  have n952 : ¬ m.q 1335 = 1 := (fun tmp => c107097 m tmp)
  have n3172 : ¬ m.v 158 = m.v 311 := (fun tmp => c107271 m tmp)
  have n3184 : ¬ m.v 166 = m.v 247 := (fun tmp => c107262 m tmp)
  have n3147 : ¬ m.v 167 = m.v 247 := (fun tmp => c107261 m tmp)
  exact c101104 m n852 n866 n908 n952 n3135 n3147 n3160 n3172 n3184 n3197 n3282 n3294 n3307 n3393 n3405 n3418 n3541 n3553 n3566

theorem c107509 (m : Model) : ¬ m.v 183 = m.v 239 → ¬ m.v 175 = m.v 238 → ¬ m.q 1263 = 1 → ¬ m.v 174 = m.v 239 → ¬ m.v 157 = m.v 375 → ¬ m.q 1262 = 1 → ¬ m.v 159 = m.v 238 → ¬ m.v 183 = m.v 238 → ¬ m.v 157 = m.v 247 → ¬ m.v 158 = m.v 239 → ¬ m.v 157 = m.v 183 → ¬ m.v 158 = m.v 175 → ¬ m.v 159 = m.v 174 → False := by
  intro n3234 n3308 n894 n3295 n3283 n880 n3455 n3271 n3430 n3442 n3578 n3590 n3603
  have n908 : ¬ m.q 1271 = 1 := (fun tmp => c107236 m tmp)
  have n3209 : ¬ m.v 159 = m.v 375 := (fun tmp => c107268 m tmp)
  have n3221 : ¬ m.v 175 = m.v 247 := (fun tmp => c107263 m tmp)
  have n967 : ¬ m.q 1399 = 1 := (fun tmp => c107153 m tmp)
  have n3246 : ¬ m.v 158 = m.v 375 := (fun tmp => c107272 m tmp)
  have n3258 : ¬ m.v 174 = m.v 247 := (fun tmp => c107264 m tmp)
  exact c101105 m n880 n894 n908 n967 n3209 n3221 n3234 n3246 n3258 n3271 n3283 n3295 n3308 n3430 n3442 n3455 n3578 n3590 n3603

theorem c107510 (m : Model) : ¬ m.v 175 = m.v 302 → ¬ m.v 167 = m.v 302 → ¬ m.q 1326 = 1 → ¬ m.v 183 = m.v 303 → ¬ m.v 183 = m.v 302 → ¬ m.v 167 = m.v 174 → False := by
  intro n3419 n3456 n922 n3345 n3382 n3640
  have n937 : ¬ m.q 1327 = 1 := (fun tmp => c107047 m tmp)
  have n967 : ¬ m.q 1399 = 1 := (fun tmp => c107153 m tmp)
  have n952 : ¬ m.q 1335 = 1 := (fun tmp => c107097 m tmp)
  have n3332 : ¬ m.v 175 = m.v 311 := (fun tmp => c107175 m tmp)
  have n3320 : ¬ m.v 167 = m.v 375 := (fun tmp => c107177 m tmp)
  have n3357 : ¬ m.v 166 = m.v 375 := (fun tmp => c107204 m tmp)
  have n3369 : ¬ m.v 174 = m.v 311 := (fun tmp => c107211 m tmp)
  have n3394 : ¬ m.v 165 = m.v 375 := (fun tmp => c107181 m tmp)
  have n3406 : ¬ m.v 174 = m.v 303 := (fun tmp => c107210 m tmp)
  have n3431 : ¬ m.v 165 = m.v 311 := (fun tmp => c107180 m tmp)
  have n3443 : ¬ m.v 166 = m.v 303 := (fun tmp => c107207 m tmp)
  have n3615 : ¬ m.v 165 = m.v 183 := (fun tmp => c107115 m tmp)
  have n3627 : ¬ m.v 166 = m.v 175 := (fun tmp => c107190 m tmp)
  exact c101106 m n922 n937 n952 n967 n3320 n3332 n3345 n3357 n3369 n3382 n3394 n3406 n3419 n3431 n3443 n3456 n3615 n3627 n3640

theorem c107511 (m : Model) : ¬ m.v 247 = m.v 303 → ¬ m.v 231 = m.v 302 → ¬ m.q 1838 = 1 → ¬ m.v 247 = m.v 302 → ¬ m.v 239 = m.v 302 → ¬ m.v 231 = m.v 238 → False := by
  intro n3493 n3604 n982 n3530 n3567 n3641
  have n3468 : ¬ m.v 231 = m.v 375 := (fun tmp => c105762 m tmp)
  have n3480 : ¬ m.v 239 = m.v 311 := (fun tmp => c105958 m tmp)
  have n3505 : ¬ m.v 230 = m.v 375 := (fun tmp => c105336 m tmp)
  have n3517 : ¬ m.v 238 = m.v 311 := (fun tmp => c105730 m tmp)
  have n3542 : ¬ m.v 229 = m.v 375 := (fun tmp => c105334 m tmp)
  have n3554 : ¬ m.v 238 = m.v 303 := (fun tmp => c105701 m tmp)
  have n3579 : ¬ m.v 229 = m.v 311 := (fun tmp => c105304 m tmp)
  have n3591 : ¬ m.v 230 = m.v 303 := (fun tmp => c105271 m tmp)
  have n3616 : ¬ m.v 229 = m.v 247 := (fun tmp => c105236 m tmp)
  have n3628 : ¬ m.v 230 = m.v 239 := (fun tmp => c105202 m tmp)
  exact c101107 m n982 n3468 n3480 n3493 n3505 n3517 n3530 n3542 n3554 n3567 n3579 n3591 n3604 n3616 n3628 n3641

theorem c107531 (m : Model) : m.v 10 ≤ m.v 22 → m.v 22 ≤ m.v 156 → False := by
  intro p63 p2042
  have n1238 : ¬ m.v 10 ≤ m.v 156 := (fun tmp => c101326 m tmp)
  exact neg_trans p63 p2042 n1238

theorem c107535 (m : Model) : m.v 10 ≤ m.v 23 → m.v 23 ≤ m.v 28 → False := by
  intro p78 p3186
  have n2348 : ¬ m.v 10 ≤ m.v 28 := (fun tmp => c101192 m tmp)
  exact neg_trans p78 p3186 n2348

theorem c107565 (m : Model) : m.v 10 ≤ m.v 38 → ¬ m.v 10 ≤ m.v 39 → False := by
  intro p2533 n2570
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p2533 p531 n2570

theorem c107633 (m : Model) : m.v 10 ≤ m.v 102 → ¬ m.v 10 ≤ m.v 111 → False := by
  intro p1793 n1904
  have p3620 : m.v 102 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107137 m tmp)
  exact neg_trans p1793 p3620 n1904

theorem c107665 (m : Model) : m.v 10 ≤ m.v 158 → ¬ m.v 10 ≤ m.v 159 → False := by
  intro p1312 n1349
  have p920 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107256 m tmp)
  exact neg_trans p1312 p920 n1349

theorem c107685 (m : Model) : m.v 10 ≤ m.v 166 → ¬ m.v 10 ≤ m.v 167 → False := by
  intro p1423 n1460
  have p965 : m.v 166 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107170 m tmp)
  exact neg_trans p1423 p965 n1460

theorem c107702 (m : Model) : m.v 10 ≤ m.v 175 → m.v 175 ≤ m.v 21 → False := by
  intro p1534 p369
  have n47 : ¬ m.v 10 ≤ m.v 21 := (fun tmp => c107324 m tmp)
  exact neg_trans p1534 p369 n47

theorem c107730 (m : Model) : m.v 11 ≤ m.v 22 → m.v 22 ≤ m.v 156 → False := by
  intro p2434 p2042
  have n1090 : ¬ m.v 11 ≤ m.v 156 := (fun tmp => c101570 m tmp)
  exact neg_trans p2434 p2042 n1090

theorem c107827 (m : Model) : m.v 11 ≤ m.v 102 → ¬ m.v 11 ≤ m.v 103 → False := by
  intro p2015 n2052
  have p821 : m.v 102 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107123 m tmp)
  exact neg_trans p2015 p821 n2052

theorem c107842 (m : Model) : m.v 11 ≤ m.v 110 → ¬ m.v 11 ≤ m.v 111 → False := by
  intro p2089 n2126
  have p836 : m.v 110 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107163 m tmp)
  exact neg_trans p2089 p836 n2126

theorem c107900 (m : Model) : m.v 12 ≤ m.v 22 → m.v 22 ≤ m.v 156 → False := by
  intro p2545 p2042
  have n1053 : ¬ m.v 12 ≤ m.v 156 := (fun tmp => c101794 m tmp)
  exact neg_trans p2545 p2042 n1053

theorem c107904 (m : Model) : m.v 12 ≤ m.v 29 → ¬ m.v 12 ≤ m.v 21 → False := by
  intro p2730 n2508
  have p261 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107319 m tmp)
  exact neg_trans p2730 p261 n2508

theorem c107927 (m : Model) : m.v 12 ≤ m.v 85 → ¬ m.v 12 ≤ m.v 21 → False := by
  intro p1768 n2508
  have p38 : m.v 85 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107368 m tmp)
  exact neg_trans p1768 p38 n2508

theorem c107955 (m : Model) : m.v 12 ≤ m.v 110 → ¬ m.v 12 ≤ m.v 111 → False := by
  intro p2200 n2237
  have p836 : m.v 110 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107163 m tmp)
  exact neg_trans p2200 p836 n2237

theorem c107974 (m : Model) : m.v 10 ≤ m.v 15 → ¬ m.v 13 ≤ m.v 15 → False := by
  intro p80 n221
  have p48 : m.v 13 ≤ m.v 10 := Classical.byContradiction (fun tmp => c107367 m tmp)
  exact neg_trans p48 p80 n221

theorem c107983 (m : Model) : m.v 10 ≤ m.v 47 → ¬ m.v 13 ≤ m.v 47 → False := by
  intro p2644 n219
  have p48 : m.v 13 ≤ m.v 10 := Classical.byContradiction (fun tmp => c107367 m tmp)
  exact neg_trans p48 p2644 n219

theorem c107989 (m : Model) : m.v 10 ≤ m.v 101 → ¬ m.v 13 ≤ m.v 101 → False := by
  intro p1756 n150
  have p48 : m.v 13 ≤ m.v 10 := Classical.byContradiction (fun tmp => c107367 m tmp)
  exact neg_trans p48 p1756 n150

theorem c107990 (m : Model) : m.v 10 ≤ m.v 102 → ¬ m.v 13 ≤ m.v 102 → False := by
  intro p1793 n2212
  have p48 : m.v 13 ≤ m.v 10 := Classical.byContradiction (fun tmp => c107367 m tmp)
  exact neg_trans p48 p1793 n2212

theorem c107999 (m : Model) : ¬ m.v 13 ≤ m.v 15 → m.v 11 ≤ m.v 15 → False := by
  intro n221 p143
  have p110 : m.v 13 ≤ m.v 11 := Classical.byContradiction (fun tmp => c107353 m tmp)
  exact neg_trans p110 p143 n221

theorem c108008 (m : Model) : m.v 11 ≤ m.v 47 → ¬ m.v 13 ≤ m.v 47 → False := by
  intro p2866 n219
  have p110 : m.v 13 ≤ m.v 11 := Classical.byContradiction (fun tmp => c107353 m tmp)
  exact neg_trans p110 p2866 n219

theorem c108018 (m : Model) : m.v 11 ≤ m.v 111 → ¬ m.v 13 ≤ m.v 111 → False := by
  intro p2126 n215
  have p110 : m.v 13 ≤ m.v 11 := Classical.byContradiction (fun tmp => c107353 m tmp)
  exact neg_trans p110 p2126 n215

theorem c108047 (m : Model) : m.v 13 ≤ m.v 28 → m.v 28 ≤ m.v 21 → False := by
  intro p2742 p3113
  have n45 : ¬ m.v 13 ≤ m.v 21 := (fun tmp => c107358 m tmp)
  exact neg_trans p2742 p3113 n45

theorem c108048 (m : Model) : m.v 13 ≤ m.v 28 → m.v 28 ≤ m.v 29 → False := by
  intro p2742 p407
  have n107 : ¬ m.v 13 ≤ m.v 29 := (fun tmp => c107330 m tmp)
  exact neg_trans p2742 p407 n107

theorem c108050 (m : Model) : m.v 13 ≤ m.v 28 → m.v 28 ≤ m.v 157 → False := by
  intro p2742 p1770
  have n1055 : ¬ m.v 13 ≤ m.v 157 := (fun tmp => c107352 m tmp)
  exact neg_trans p2742 p1770 n1055

theorem c108093 (m : Model) : m.v 13 ≤ m.v 83 → m.v 83 ≤ m.v 21 → False := by
  intro p1669 p1300
  have n45 : ¬ m.v 13 ≤ m.v 21 := (fun tmp => c107358 m tmp)
  exact neg_trans p1669 p1300 n45

theorem c108094 (m : Model) : m.v 13 ≤ m.v 83 → m.v 83 ≤ m.v 29 → False := by
  intro p1669 p1152
  have n107 : ¬ m.v 13 ≤ m.v 29 := (fun tmp => c107330 m tmp)
  exact neg_trans p1669 p1152 n107

theorem c108099 (m : Model) : m.v 13 ≤ m.v 84 → m.v 84 ≤ m.v 21 → False := by
  intro p1780 p1411
  have n45 : ¬ m.v 13 ≤ m.v 21 := (fun tmp => c107358 m tmp)
  exact neg_trans p1780 p1411 n45

theorem c108138 (m : Model) : m.v 13 ≤ m.v 102 → ¬ m.v 13 ≤ m.v 111 → False := by
  intro p2212 n215
  have p3620 : m.v 102 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107137 m tmp)
  exact neg_trans p2212 p3620 n215

theorem c108184 (m : Model) : m.v 13 ≤ m.v 175 → m.v 175 ≤ m.v 21 → False := by
  intro p1205 p369
  have n45 : ¬ m.v 13 ≤ m.v 21 := (fun tmp => c107358 m tmp)
  exact neg_trans p1205 p369 n45

theorem c108224 (m : Model) : ¬ m.v 14 ≤ m.v 11 → m.v 14 ≤ m.v 13 → False := by
  intro n126 p204
  have p110 : m.v 13 ≤ m.v 11 := Classical.byContradiction (fun tmp => c107353 m tmp)
  exact neg_trans p204 p110 n126

theorem c108238 (m : Model) : m.v 14 ≤ m.v 39 → ¬ m.v 14 ≤ m.v 55 → False := by
  intro p3026 n234
  have p527 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107085 m tmp)
  exact neg_trans p3026 p527 n234

theorem c108242 (m : Model) : ¬ m.v 14 ≤ m.v 55 → m.v 14 ≤ m.v 46 → False := by
  intro n234 p201
  have p544 : m.v 46 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107143 m tmp)
  exact neg_trans p201 p544 n234

theorem c108275 (m : Model) : m.v 14 ≤ m.v 103 → ¬ m.v 14 ≤ m.v 119 → False := by
  intro p2286 n230
  have p817 : m.v 103 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107121 m tmp)
  exact neg_trans p2286 p817 n230

theorem c108278 (m : Model) : ¬ m.v 14 ≤ m.v 111 → m.v 14 ≤ m.v 110 → False := by
  intro n2323 p197
  have p836 : m.v 110 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107163 m tmp)
  exact neg_trans p197 p836 n2323

theorem c108282 (m : Model) : m.v 14 ≤ m.v 111 → ¬ m.v 14 ≤ m.v 119 → False := by
  intro p2323 n230
  have p832 : m.v 111 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107161 m tmp)
  exact neg_trans p2323 p832 n230

theorem c108285 (m : Model) : ¬ m.v 14 ≤ m.v 311 → m.v 14 ≤ m.v 119 → False := by
  intro n1466 p230
  have p811 : m.v 119 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107117 m tmp)
  exact neg_trans p230 p811 n1466

theorem c108304 (m : Model) : ¬ m.v 15 ≤ m.v 10 → m.v 15 ≤ m.v 13 → False := by
  intro n79 p220
  have p48 : m.v 13 ≤ m.v 10 := Classical.byContradiction (fun tmp => c107367 m tmp)
  exact neg_trans p220 p48 n79

theorem c108322 (m : Model) : m.v 15 ≤ m.v 46 → ¬ m.v 15 ≤ m.v 47 → False := by
  intro p3075 n217
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  exact neg_trans p3075 p546 n217

theorem c108360 (m : Model) : ¬ m.v 15 ≤ m.v 119 → m.v 15 ≤ m.v 103 → False := by
  intro n228 p182
  have p817 : m.v 103 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107121 m tmp)
  exact neg_trans p182 p817 n228

theorem c108369 (m : Model) : m.v 15 ≤ m.v 111 → ¬ m.v 15 ≤ m.v 119 → False := by
  intro p213 n228
  have p832 : m.v 111 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107161 m tmp)
  exact neg_trans p213 p832 n228

theorem c108399 (m : Model) : m.v 19 ≤ m.v 13 → m.v 13 ≤ m.v 84 → False := by
  intro p2410 p1780
  have n1250 : ¬ m.v 19 ≤ m.v 84 := (fun tmp => c102066 m tmp)
  exact neg_trans p2410 p1780 n1250

theorem c108400 (m : Model) : m.v 19 ≤ m.v 13 → m.v 13 ≤ m.v 92 → False := by
  intro p2410 p2002
  have n1102 : ¬ m.v 19 ≤ m.v 92 := (fun tmp => c102083 m tmp)
  exact neg_trans p2410 p2002 n1102

theorem c108401 (m : Model) : m.v 19 ≤ m.v 14 → m.v 14 ≤ m.v 21 → False := by
  intro p2447 p2631
  have n266 : ¬ m.v 19 ≤ m.v 21 := (fun tmp => c107311 m tmp)
  exact neg_trans p2447 p2631 n266

theorem c108403 (m : Model) : m.v 19 ≤ m.v 14 → m.v 14 ≤ m.v 84 → False := by
  intro p2447 p1817
  have n1250 : ¬ m.v 19 ≤ m.v 84 := (fun tmp => c102066 m tmp)
  exact neg_trans p2447 p1817 n1250

theorem c108405 (m : Model) : m.v 19 ≤ m.v 14 → m.v 14 ≤ m.v 92 → False := by
  intro p2447 p2039
  have n1102 : ¬ m.v 19 ≤ m.v 92 := (fun tmp => c102083 m tmp)
  exact neg_trans p2447 p2039 n1102

theorem c108407 (m : Model) : m.v 15 ≤ m.v 21 → m.v 19 ≤ m.v 15 → False := by
  intro p2668 p2484
  have n266 : ¬ m.v 19 ≤ m.v 21 := (fun tmp => c107311 m tmp)
  exact neg_trans p2484 p2668 n266

theorem c108409 (m : Model) : m.v 19 ≤ m.v 15 → m.v 15 ≤ m.v 84 → False := by
  intro p2484 p1854
  have n1250 : ¬ m.v 19 ≤ m.v 84 := (fun tmp => c102066 m tmp)
  exact neg_trans p2484 p1854 n1250

theorem c108413 (m : Model) : m.v 19 ≤ m.v 22 → m.v 22 ≤ m.v 21 → False := by
  intro p281 p359
  have n266 : ¬ m.v 19 ≤ m.v 21 := (fun tmp => c107311 m tmp)
  exact neg_trans p281 p359 n266

theorem c108459 (m : Model) : m.v 19 ≤ m.v 47 → m.v 47 ≤ m.v 29 → False := by
  intro p3236 p466
  have n264 : ¬ m.v 19 ≤ m.v 29 := (fun tmp => c107310 m tmp)
  exact neg_trans p3236 p466 n264

theorem c108517 (m : Model) : m.v 19 ≤ m.v 167 → ¬ m.v 19 ≤ m.v 175 → False := by
  intro p2054 n2128
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p2054 p946 n2128

theorem c108525 (m : Model) : m.v 19 ≤ m.v 174 → ¬ m.v 19 ≤ m.v 175 → False := by
  intro p2091 n2128
  have p980 : m.v 174 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107199 m tmp)
  exact neg_trans p2091 p980 n2128

theorem c108528 (m : Model) : m.v 19 ≤ m.v 175 → m.v 175 ≤ m.v 21 → False := by
  intro p2128 p369
  have n266 : ¬ m.v 19 ≤ m.v 21 := (fun tmp => c107311 m tmp)
  exact neg_trans p2128 p369 n266

theorem c108570 (m : Model) : m.v 20 ≤ m.v 29 → ¬ m.v 20 ≤ m.v 21 → False := by
  intro p3100 n312
  have p261 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107319 m tmp)
  exact neg_trans p3100 p261 n312

theorem c108592 (m : Model) : m.v 20 ≤ m.v 85 → ¬ m.v 20 ≤ m.v 21 → False := by
  intro p1398 n312
  have p38 : m.v 85 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107368 m tmp)
  exact neg_trans p1398 p38 n312

theorem c108599 (m : Model) : m.v 20 ≤ m.v 102 → ¬ m.v 20 ≤ m.v 103 → False := by
  intro p1178 n1215
  have p821 : m.v 102 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107123 m tmp)
  exact neg_trans p1178 p821 n1215

theorem c108605 (m : Model) : m.v 20 ≤ m.v 157 → ¬ m.v 20 ≤ m.v 21 → False := by
  intro p1992 n312
  have p257 : m.v 157 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107315 m tmp)
  exact neg_trans p1992 p257 n312

theorem c108622 (m : Model) : ¬ m.v 20 ≤ m.v 175 → m.v 20 ≤ m.v 167 → False := by
  intro n2239 p338
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p338 p946 n2239

theorem c108624 (m : Model) : ¬ m.v 20 ≤ m.v 303 → m.v 20 ≤ m.v 167 → False := by
  intro n1908 p338
  have p942 : m.v 167 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107107 m tmp)
  exact neg_trans p338 p942 n1908

theorem c108626 (m : Model) : m.v 20 ≤ m.v 174 → ¬ m.v 20 ≤ m.v 175 → False := by
  intro p2202 n2239
  have p980 : m.v 174 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107199 m tmp)
  exact neg_trans p2202 p980 n2239

theorem c108638 (m : Model) : m.v 10 ≤ m.v 22 → ¬ m.v 21 ≤ m.v 22 → False := by
  intro p63 n360
  have p46 : m.v 21 ≤ m.v 10 := Classical.byContradiction (fun tmp => c107341 m tmp)
  exact neg_trans p46 p63 n360

theorem c108639 (m : Model) : m.v 10 ≤ m.v 23 → ¬ m.v 21 ≤ m.v 23 → False := by
  intro p78 n376
  have p46 : m.v 21 ≤ m.v 10 := Classical.byContradiction (fun tmp => c107341 m tmp)
  exact neg_trans p46 p78 n376

theorem c108642 (m : Model) : m.v 10 ≤ m.v 37 → ¬ m.v 21 ≤ m.v 37 → False := by
  intro p2496 n308
  have p46 : m.v 21 ≤ m.v 10 := Classical.byContradiction (fun tmp => c107341 m tmp)
  exact neg_trans p46 p2496 n308

theorem c108645 (m : Model) : m.v 10 ≤ m.v 46 → ¬ m.v 21 ≤ m.v 46 → False := by
  intro p2607 n358
  have p46 : m.v 21 ≤ m.v 10 := Classical.byContradiction (fun tmp => c107341 m tmp)
  exact neg_trans p46 p2607 n358

theorem c108646 (m : Model) : m.v 10 ≤ m.v 47 → ¬ m.v 21 ≤ m.v 47 → False := by
  intro p2644 n374
  have p46 : m.v 21 ≤ m.v 10 := Classical.byContradiction (fun tmp => c107341 m tmp)
  exact neg_trans p46 p2644 n374

theorem c108651 (m : Model) : m.v 10 ≤ m.v 110 → ¬ m.v 21 ≤ m.v 110 → False := by
  intro p1867 n1180
  have p46 : m.v 21 ≤ m.v 10 := Classical.byContradiction (fun tmp => c107341 m tmp)
  exact neg_trans p46 p1867 n1180

theorem c108655 (m : Model) : m.v 10 ≤ m.v 165 → ¬ m.v 21 ≤ m.v 165 → False := by
  intro p1386 n304
  have p46 : m.v 21 ≤ m.v 10 := Classical.byContradiction (fun tmp => c107341 m tmp)
  exact neg_trans p46 p1386 n304

theorem c108656 (m : Model) : m.v 10 ≤ m.v 166 → ¬ m.v 21 ≤ m.v 166 → False := by
  intro p1423 n2214
  have p46 : m.v 21 ≤ m.v 10 := Classical.byContradiction (fun tmp => c107341 m tmp)
  exact neg_trans p46 p1423 n2214

theorem c108659 (m : Model) : m.v 10 ≤ m.v 175 → ¬ m.v 21 ≤ m.v 175 → False := by
  intro p1534 n370
  have p46 : m.v 21 ≤ m.v 10 := Classical.byContradiction (fun tmp => c107341 m tmp)
  exact neg_trans p46 p1534 n370

theorem c108663 (m : Model) : m.v 11 ≤ m.v 22 → ¬ m.v 21 ≤ m.v 22 → False := by
  intro p2434 n360
  have p2398 : m.v 21 ≤ m.v 11 := Classical.byContradiction (fun tmp => c107342 m tmp)
  exact neg_trans p2398 p2434 n360

theorem c108664 (m : Model) : m.v 11 ≤ m.v 23 → ¬ m.v 21 ≤ m.v 23 → False := by
  intro p2471 n376
  have p2398 : m.v 21 ≤ m.v 11 := Classical.byContradiction (fun tmp => c107342 m tmp)
  exact neg_trans p2398 p2471 n376

theorem c108667 (m : Model) : m.v 11 ≤ m.v 37 → ¬ m.v 21 ≤ m.v 37 → False := by
  intro p2718 n308
  have p2398 : m.v 21 ≤ m.v 11 := Classical.byContradiction (fun tmp => c107342 m tmp)
  exact neg_trans p2398 p2718 n308

theorem c108669 (m : Model) : m.v 11 ≤ m.v 39 → ¬ m.v 21 ≤ m.v 39 → False := by
  intro p2792 n3359
  have p2398 : m.v 21 ≤ m.v 11 := Classical.byContradiction (fun tmp => c107342 m tmp)
  exact neg_trans p2398 p2792 n3359

theorem c108671 (m : Model) : m.v 11 ≤ m.v 47 → ¬ m.v 21 ≤ m.v 47 → False := by
  intro p2866 n374
  have p2398 : m.v 21 ≤ m.v 11 := Classical.byContradiction (fun tmp => c107342 m tmp)
  exact neg_trans p2398 p2866 n374

theorem c108678 (m : Model) : m.v 11 ≤ m.v 158 → ¬ m.v 21 ≤ m.v 158 → False := by
  intro p1164 n2103
  have p2398 : m.v 21 ≤ m.v 11 := Classical.byContradiction (fun tmp => c107342 m tmp)
  exact neg_trans p2398 p1164 n2103

theorem c108690 (m : Model) : m.v 13 ≤ m.v 22 → ¬ m.v 21 ≤ m.v 22 → False := by
  intro p2619 n360
  have p44 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => c107373 m tmp)
  exact neg_trans p44 p2619 n360

theorem c108691 (m : Model) : m.v 13 ≤ m.v 23 → ¬ m.v 21 ≤ m.v 23 → False := by
  intro p2656 n376
  have p44 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => c107373 m tmp)
  exact neg_trans p44 p2656 n376

theorem c108701 (m : Model) : m.v 13 ≤ m.v 83 → ¬ m.v 21 ≤ m.v 83 → False := by
  intro p1669 n1299
  have p44 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => c107373 m tmp)
  exact neg_trans p44 p1669 n1299

theorem c108708 (m : Model) : m.v 13 ≤ m.v 165 → ¬ m.v 21 ≤ m.v 165 → False := by
  intro p1092 n304
  have p44 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => c107373 m tmp)
  exact neg_trans p44 p1092 n304

theorem c108709 (m : Model) : m.v 13 ≤ m.v 174 → ¬ m.v 21 ≤ m.v 174 → False := by
  intro p1168 n354
  have p44 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => c107373 m tmp)
  exact neg_trans p44 p1168 n354

theorem c108710 (m : Model) : m.v 13 ≤ m.v 175 → ¬ m.v 21 ≤ m.v 175 → False := by
  intro p1205 n370
  have p44 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => c107373 m tmp)
  exact neg_trans p44 p1205 n370

theorem c108730 (m : Model) : m.v 19 ≤ m.v 37 → ¬ m.v 21 ≤ m.v 37 → False := by
  intro p3088 n308
  have p265 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107323 m tmp)
  exact neg_trans p265 p3088 n308

theorem c108733 (m : Model) : m.v 19 ≤ m.v 46 → ¬ m.v 21 ≤ m.v 46 → False := by
  intro p3199 n358
  have p265 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107323 m tmp)
  exact neg_trans p265 p3199 n358

theorem c108734 (m : Model) : m.v 19 ≤ m.v 47 → ¬ m.v 21 ≤ m.v 47 → False := by
  intro p3236 n374
  have p265 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107323 m tmp)
  exact neg_trans p265 p3236 n374

theorem c108739 (m : Model) : ¬ m.v 21 ≤ m.v 159 → m.v 19 ≤ m.v 159 → False := by
  intro n2140 p290
  have p265 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107323 m tmp)
  exact neg_trans p265 p290 n2140

theorem c108740 (m : Model) : m.v 19 ≤ m.v 165 → ¬ m.v 21 ≤ m.v 165 → False := by
  intro p1980 n304
  have p265 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107323 m tmp)
  exact neg_trans p265 p1980 n304

theorem c108741 (m : Model) : m.v 19 ≤ m.v 166 → ¬ m.v 21 ≤ m.v 166 → False := by
  intro p2017 n2214
  have p265 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107323 m tmp)
  exact neg_trans p265 p2017 n2214

theorem c108742 (m : Model) : m.v 19 ≤ m.v 167 → ¬ m.v 21 ≤ m.v 167 → False := by
  intro p2054 n2251
  have p265 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107323 m tmp)
  exact neg_trans p265 p2054 n2251

theorem c108743 (m : Model) : m.v 19 ≤ m.v 174 → ¬ m.v 21 ≤ m.v 174 → False := by
  intro p2091 n354
  have p265 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107323 m tmp)
  exact neg_trans p265 p2091 n354

theorem c108744 (m : Model) : m.v 19 ≤ m.v 175 → ¬ m.v 21 ≤ m.v 175 → False := by
  intro p2128 n370
  have p265 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107323 m tmp)
  exact neg_trans p265 p2128 n370

theorem c108779 (m : Model) : m.v 21 ≤ m.v 46 → ¬ m.v 21 ≤ m.v 47 → False := by
  intro p358 n374
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  exact neg_trans p358 p546 n374

theorem c108780 (m : Model) : ¬ m.v 21 ≤ m.v 55 → m.v 21 ≤ m.v 46 → False := by
  intro n3421 p358
  have p544 : m.v 46 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107143 m tmp)
  exact neg_trans p358 p544 n3421

theorem c108786 (m : Model) : m.v 21 ≤ m.v 47 → m.v 47 ≤ m.v 29 → False := by
  intro p374 p466
  have n262 : ¬ m.v 21 ≤ m.v 29 := (fun tmp => c107309 m tmp)
  exact neg_trans p374 p466 n262

theorem c108795 (m : Model) : m.v 21 ≤ m.v 83 → m.v 83 ≤ m.v 29 → False := by
  intro p1299 p1152
  have n262 : ¬ m.v 21 ≤ m.v 29 := (fun tmp => c107309 m tmp)
  exact neg_trans p1299 p1152 n262

theorem c108799 (m : Model) : m.v 21 ≤ m.v 84 → m.v 84 ≤ m.v 85 → False := by
  intro p1410 p616
  have n39 : ¬ m.v 21 ≤ m.v 85 := (fun tmp => c107355 m tmp)
  exact neg_trans p1410 p616 n39

theorem c108800 (m : Model) : m.v 21 ≤ m.v 84 → m.v 84 ≤ m.v 93 → False := by
  intro p1410 p3102
  have n1067 : ¬ m.v 21 ≤ m.v 93 := (fun tmp => c107346 m tmp)
  exact neg_trans p1410 p3102 n1067

theorem c108801 (m : Model) : m.v 21 ≤ m.v 84 → m.v 84 ≤ m.v 157 → False := by
  intro p1410 p2732
  have n258 : ¬ m.v 21 ≤ m.v 157 := (fun tmp => c107307 m tmp)
  exact neg_trans p1410 p2732 n258

theorem c108850 (m : Model) : m.v 21 ≤ m.v 165 → ¬ m.v 21 ≤ m.v 175 → False := by
  intro p304 n370
  have p948 : m.v 165 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107113 m tmp)
  exact neg_trans p304 p948 n370

theorem c108857 (m : Model) : m.v 21 ≤ m.v 166 → ¬ m.v 21 ≤ m.v 175 → False := by
  intro p2214 n370
  have p3622 : m.v 166 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107206 m tmp)
  exact neg_trans p2214 p3622 n370

theorem c108863 (m : Model) : m.v 21 ≤ m.v 167 → ¬ m.v 21 ≤ m.v 175 → False := by
  intro p2251 n370
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p2251 p946 n370

theorem c108871 (m : Model) : m.v 21 ≤ m.v 174 → ¬ m.v 21 ≤ m.v 175 → False := by
  intro p354 n370
  have p980 : m.v 174 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107199 m tmp)
  exact neg_trans p354 p980 n370

theorem c108895 (m : Model) : m.v 21 ≤ m.v 239 → m.v 239 ≤ m.v 29 → False := by
  intro p1723 p462
  have n262 : ¬ m.v 21 ≤ m.v 29 := (fun tmp => c107309 m tmp)
  exact neg_trans p1723 p462 n262

theorem c108913 (m : Model) : ¬ m.v 22 ≤ m.v 10 → m.v 22 ≤ m.v 21 → False := by
  intro n62 p359
  have p46 : m.v 21 ≤ m.v 10 := Classical.byContradiction (fun tmp => c107341 m tmp)
  exact neg_trans p359 p46 n62

theorem c108914 (m : Model) : ¬ m.v 22 ≤ m.v 11 → m.v 22 ≤ m.v 21 → False := by
  intro n2435 p359
  have p2398 : m.v 21 ≤ m.v 11 := Classical.byContradiction (fun tmp => c107342 m tmp)
  exact neg_trans p359 p2398 n2435

theorem c108916 (m : Model) : ¬ m.v 22 ≤ m.v 19 → m.v 22 ≤ m.v 21 → False := by
  intro n280 p359
  have p265 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107323 m tmp)
  exact neg_trans p359 p265 n280

theorem c108923 (m : Model) : ¬ m.v 22 ≤ m.v 55 → m.v 22 ≤ m.v 38 → False := by
  intro n390 p324
  have p529 : m.v 38 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107086 m tmp)
  exact neg_trans p324 p529 n390

theorem c108929 (m : Model) : ¬ m.v 22 ≤ m.v 47 → m.v 22 ≤ m.v 46 → False := by
  intro n3433 p356
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  exact neg_trans p356 p546 n3433

theorem c108930 (m : Model) : ¬ m.v 22 ≤ m.v 55 → m.v 22 ≤ m.v 46 → False := by
  intro n390 p356
  have p544 : m.v 46 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107143 m tmp)
  exact neg_trans p356 p544 n390

theorem c108931 (m : Model) : ¬ m.v 22 ≤ m.v 311 → m.v 22 ≤ m.v 46 → False := by
  intro n1836 p356
  have p2255 : m.v 46 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107147 m tmp)
  exact neg_trans p356 p2255 n1836

theorem c108962 (m : Model) : m.v 22 ≤ m.v 159 → ¬ m.v 22 ≤ m.v 183 → False := by
  intro p2177 n386
  have p916 : m.v 159 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107254 m tmp)
  exact neg_trans p2177 p916 n386

theorem c108968 (m : Model) : m.v 22 ≤ m.v 165 → ¬ m.v 22 ≤ m.v 183 → False := by
  intro p2227 n386
  have p3610 : m.v 165 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107116 m tmp)
  exact neg_trans p2227 p3610 n386

theorem c108973 (m : Model) : ¬ m.v 22 ≤ m.v 183 → m.v 22 ≤ m.v 166 → False := by
  intro n386 p320
  have p963 : m.v 166 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107169 m tmp)
  exact neg_trans p320 p963 n386

theorem c108983 (m : Model) : ¬ m.v 22 ≤ m.v 183 → m.v 22 ≤ m.v 174 → False := by
  intro n386 p352
  have p978 : m.v 174 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107198 m tmp)
  exact neg_trans p352 p978 n386

theorem c108984 (m : Model) : ¬ m.v 22 ≤ m.v 247 → m.v 22 ≤ m.v 174 → False := by
  intro n1725 p352
  have p3254 : m.v 174 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107260 m tmp)
  exact neg_trans p352 p3254 n1725

theorem c108998 (m : Model) : ¬ m.v 23 ≤ m.v 10 → m.v 23 ≤ m.v 21 → False := by
  intro n77 p375
  have p46 : m.v 21 ≤ m.v 10 := Classical.byContradiction (fun tmp => c107341 m tmp)
  exact neg_trans p375 p46 n77

theorem c108999 (m : Model) : ¬ m.v 23 ≤ m.v 11 → m.v 23 ≤ m.v 21 → False := by
  intro n2472 p375
  have p2398 : m.v 21 ≤ m.v 11 := Classical.byContradiction (fun tmp => c107342 m tmp)
  exact neg_trans p375 p2398 n2472

theorem c109001 (m : Model) : m.v 23 ≤ m.v 21 → ¬ m.v 23 ≤ m.v 19 → False := by
  intro p375 n295
  have p265 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107323 m tmp)
  exact neg_trans p375 p265 n295

theorem c109007 (m : Model) : m.v 23 ≤ m.v 38 → ¬ m.v 23 ≤ m.v 39 → False := by
  intro p3408 n340
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p3408 p531 n340

theorem c109011 (m : Model) : ¬ m.v 23 ≤ m.v 55 → m.v 23 ≤ m.v 39 → False := by
  intro n388 p340
  have p527 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107085 m tmp)
  exact neg_trans p340 p527 n388

theorem c109047 (m : Model) : m.v 23 ≤ m.v 158 → ¬ m.v 23 ≤ m.v 159 → False := by
  intro p2190 n288
  have p920 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107256 m tmp)
  exact neg_trans p2190 p920 n288

theorem c109052 (m : Model) : ¬ m.v 23 ≤ m.v 183 → m.v 23 ≤ m.v 159 → False := by
  intro n384 p288
  have p916 : m.v 159 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107254 m tmp)
  exact neg_trans p288 p916 n384

theorem c109062 (m : Model) : m.v 23 ≤ m.v 166 → ¬ m.v 23 ≤ m.v 167 → False := by
  intro p2301 n336
  have p965 : m.v 166 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107170 m tmp)
  exact neg_trans p2301 p965 n336

theorem c109063 (m : Model) : m.v 23 ≤ m.v 166 → ¬ m.v 23 ≤ m.v 175 → False := by
  intro p2301 n368
  have p3622 : m.v 166 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107206 m tmp)
  exact neg_trans p2301 p3622 n368

theorem c109069 (m : Model) : m.v 23 ≤ m.v 167 → ¬ m.v 23 ≤ m.v 175 → False := by
  intro p336 n368
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p336 p946 n368

theorem c109070 (m : Model) : ¬ m.v 23 ≤ m.v 183 → m.v 23 ≤ m.v 167 → False := by
  intro n384 p336
  have p961 : m.v 167 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107168 m tmp)
  exact neg_trans p336 p961 n384

theorem c109082 (m : Model) : m.v 23 ≤ m.v 175 → ¬ m.v 23 ≤ m.v 247 → False := by
  intro p368 n1688
  have p3217 : m.v 175 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107259 m tmp)
  exact neg_trans p368 p3217 n1688

theorem c109093 (m : Model) : ¬ m.v 28 ≤ m.v 21 → m.v 28 ≤ m.v 29 → False := by
  intro n3113 p407
  have p261 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107319 m tmp)
  exact neg_trans p407 p261 n3113

theorem c109095 (m : Model) : ¬ m.v 28 ≤ m.v 55 → m.v 28 ≤ m.v 38 → False := by
  intro n3532 p420
  have p529 : m.v 38 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107086 m tmp)
  exact neg_trans p420 p529 n3532

theorem c109097 (m : Model) : ¬ m.v 28 ≤ m.v 55 → m.v 28 ≤ m.v 39 → False := by
  intro n3532 p435
  have p527 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107085 m tmp)
  exact neg_trans p435 p527 n3532

theorem c109109 (m : Model) : m.v 28 ≤ m.v 93 → ¬ m.v 28 ≤ m.v 29 → False := by
  intro p1400 n407
  have p100 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107345 m tmp)
  exact neg_trans p1400 p100 n407

theorem c109120 (m : Model) : m.v 28 ≤ m.v 157 → ¬ m.v 28 ≤ m.v 29 → False := by
  intro p1770 n407
  have p255 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107314 m tmp)
  exact neg_trans p1770 p255 n407

theorem c109129 (m : Model) : m.v 28 ≤ m.v 166 → ¬ m.v 28 ≤ m.v 167 → False := by
  intro p1696 n1733
  have p965 : m.v 166 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107170 m tmp)
  exact neg_trans p1696 p965 n1733

theorem c109147 (m : Model) : m.v 10 ≤ m.v 30 → ¬ m.v 29 ≤ m.v 30 → False := by
  intro p2422 n453
  have p2386 : m.v 29 ≤ m.v 10 := Classical.byContradiction (fun tmp => c107338 m tmp)
  exact neg_trans p2386 p2422 n453

theorem c109152 (m : Model) : m.v 10 ≤ m.v 46 → ¬ m.v 29 ≤ m.v 46 → False := by
  intro p2607 n451
  have p2386 : m.v 29 ≤ m.v 10 := Classical.byContradiction (fun tmp => c107338 m tmp)
  exact neg_trans p2386 p2607 n451

theorem c109203 (m : Model) : m.v 13 ≤ m.v 46 → ¬ m.v 29 ≤ m.v 46 → False := by
  intro p203 n451
  have p106 : m.v 29 ≤ m.v 13 := Classical.byContradiction (fun tmp => c107351 m tmp)
  exact neg_trans p106 p203 n451

theorem c109254 (m : Model) : ¬ m.v 29 ≤ m.v 20 → m.v 21 ≤ m.v 20 → False := by
  intro n3101 p311
  have p261 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107319 m tmp)
  exact neg_trans p261 p311 n3101

theorem c109256 (m : Model) : ¬ m.v 29 ≤ m.v 23 → m.v 21 ≤ m.v 23 → False := by
  intro n3261 p376
  have p261 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107319 m tmp)
  exact neg_trans p261 p376 n3261

theorem c109259 (m : Model) : m.v 21 ≤ m.v 31 → ¬ m.v 29 ≤ m.v 31 → False := by
  intro p3248 n469
  have p261 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107319 m tmp)
  exact neg_trans p261 p3248 n469

theorem c109266 (m : Model) : m.v 21 ≤ m.v 83 → ¬ m.v 29 ≤ m.v 83 → False := by
  intro p1299 n1151
  have p261 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107319 m tmp)
  exact neg_trans p261 p1299 n1151

theorem c109270 (m : Model) : m.v 21 ≤ m.v 156 → ¬ m.v 29 ≤ m.v 156 → False := by
  intro p2005 n1783
  have p261 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107319 m tmp)
  exact neg_trans p261 p2005 n1783

theorem c109284 (m : Model) : m.v 28 ≤ m.v 93 → m.v 29 ≤ m.v 28 → False := by
  intro p1400 p406
  have n101 : ¬ m.v 29 ≤ m.v 93 := (fun tmp => c107327 m tmp)
  exact neg_trans p406 p1400 n101

theorem c109290 (m : Model) : m.v 37 ≤ m.v 93 → m.v 29 ≤ m.v 37 → False := by
  intro p1265 p403
  have n101 : ¬ m.v 29 ≤ m.v 93 := (fun tmp => c107327 m tmp)
  exact neg_trans p403 p1265 n101

theorem c109303 (m : Model) : ¬ m.v 29 ≤ m.v 55 → m.v 29 ≤ m.v 47 → False := by
  intro n3569 p467
  have p542 : m.v 47 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107142 m tmp)
  exact neg_trans p467 p542 n3569

theorem c109360 (m : Model) : m.v 29 ≤ m.v 229 → m.v 229 ≤ m.v 93 → False := by
  intro p399 p692
  have n101 : ¬ m.v 29 ≤ m.v 93 := (fun tmp => c107327 m tmp)
  exact neg_trans p399 p692 n101

theorem c109369 (m : Model) : m.v 29 ≤ m.v 231 → m.v 231 ≤ m.v 93 → False := by
  intro p2253 p2994
  have n101 : ¬ m.v 29 ≤ m.v 93 := (fun tmp => c107327 m tmp)
  exact neg_trans p2253 p2994 n101

theorem c109370 (m : Model) : m.v 29 ≤ m.v 231 → m.v 231 ≤ m.v 157 → False := by
  intro p2253 p3364
  have n256 : ¬ m.v 29 ≤ m.v 157 := (fun tmp => c107306 m tmp)
  exact neg_trans p2253 p3364 n256

theorem c109394 (m : Model) : ¬ m.v 30 ≤ m.v 19 → m.v 30 ≤ m.v 29 → False := by
  intro n278 p452
  have p263 : m.v 29 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107320 m tmp)
  exact neg_trans p452 p263 n278

theorem c109396 (m : Model) : ¬ m.v 30 ≤ m.v 39 → m.v 30 ≤ m.v 38 → False := by
  intro n3544 p418
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p418 p531 n3544

theorem c109403 (m : Model) : m.v 30 ≤ m.v 46 → ¬ m.v 30 ≤ m.v 47 → False := by
  intro p449 n3581
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  exact neg_trans p449 p546 n3581

theorem c109417 (m : Model) : m.v 30 ≤ m.v 93 → ¬ m.v 30 ≤ m.v 29 → False := by
  intro p1524 n452
  have p100 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107345 m tmp)
  exact neg_trans p1524 p100 n452

theorem c109431 (m : Model) : m.v 30 ≤ m.v 157 → ¬ m.v 30 ≤ m.v 29 → False := by
  intro p1894 n452
  have p255 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107314 m tmp)
  exact neg_trans p1894 p255 n452

theorem c109475 (m : Model) : m.v 31 ≤ m.v 39 → ¬ m.v 31 ≤ m.v 55 → False := by
  intro p433 n481
  have p527 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107085 m tmp)
  exact neg_trans p433 p527 n481

theorem c109494 (m : Model) : m.v 31 ≤ m.v 93 → ¬ m.v 31 ≤ m.v 29 → False := by
  intro p1561 n468
  have p100 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107345 m tmp)
  exact neg_trans p1561 p100 n468

theorem c109548 (m : Model) : ¬ m.v 37 ≤ m.v 11 → m.v 37 ≤ m.v 21 → False := by
  intro n2719 p307
  have p2398 : m.v 21 ≤ m.v 11 := Classical.byContradiction (fun tmp => c107342 m tmp)
  exact neg_trans p307 p2398 n2719

theorem c109549 (m : Model) : ¬ m.v 37 ≤ m.v 13 → m.v 37 ≤ m.v 21 → False := by
  intro n153 p307
  have p44 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => c107373 m tmp)
  exact neg_trans p307 p44 n153

theorem c109550 (m : Model) : ¬ m.v 37 ≤ m.v 19 → m.v 37 ≤ m.v 21 → False := by
  intro n3089 p307
  have p265 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107323 m tmp)
  exact neg_trans p307 p265 n3089

theorem c109556 (m : Model) : m.v 37 ≤ m.v 38 → ¬ m.v 37 ≤ m.v 39 → False := by
  intro p500 n515
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p500 p531 n515

theorem c109563 (m : Model) : m.v 37 ≤ m.v 46 → ¬ m.v 37 ≤ m.v 47 → False := by
  intro p498 n513
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  exact neg_trans p498 p546 n513

theorem c109564 (m : Model) : ¬ m.v 37 ≤ m.v 55 → m.v 37 ≤ m.v 46 → False := by
  intro n3606 p498
  have p544 : m.v 46 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107143 m tmp)
  exact neg_trans p498 p544 n3606

theorem c109565 (m : Model) : ¬ m.v 37 ≤ m.v 303 → m.v 37 ≤ m.v 46 → False := by
  intro n509 p498
  have p2292 : m.v 46 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107192 m tmp)
  exact neg_trans p498 p2292 n509

theorem c109599 (m : Model) : m.v 37 ≤ m.v 110 → ¬ m.v 37 ≤ m.v 111 → False := by
  intro p1439 n1476
  have p836 : m.v 110 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107163 m tmp)
  exact neg_trans p1439 p836 n1476

theorem c109658 (m : Model) : ¬ m.v 38 ≤ m.v 15 → m.v 39 ≤ m.v 15 → False := by
  intro n3039 p185
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p531 p185 n3039

theorem c109660 (m : Model) : ¬ m.v 38 ≤ m.v 20 → m.v 39 ≤ m.v 20 → False := by
  intro n325 p341
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p531 p341 n325

theorem c109663 (m : Model) : ¬ m.v 38 ≤ m.v 23 → m.v 39 ≤ m.v 23 → False := by
  intro n3409 p339
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p531 p339 n3409

theorem c109666 (m : Model) : m.v 39 ≤ m.v 30 → ¬ m.v 38 ≤ m.v 30 → False := by
  intro p3545 n417
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p531 p3545 n417

theorem c109667 (m : Model) : ¬ m.v 38 ≤ m.v 31 → m.v 39 ≤ m.v 31 → False := by
  intro n3557 p432
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p531 p432 n3557

theorem c109670 (m : Model) : ¬ m.v 38 ≤ m.v 47 → m.v 39 ≤ m.v 47 → False := by
  intro n3618 p511
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p531 p511 n3618

theorem c109672 (m : Model) : ¬ m.v 38 ≤ m.v 92 → m.v 39 ≤ m.v 92 → False := by
  intro n1339 p1376
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p531 p1376 n1339

theorem c109674 (m : Model) : m.v 39 ≤ m.v 102 → ¬ m.v 38 ≤ m.v 102 → False := by
  intro p1600 n164
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p531 p1600 n164

theorem c109679 (m : Model) : m.v 39 ≤ m.v 166 → ¬ m.v 38 ≤ m.v 166 → False := by
  intro p1970 n318
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p531 p1970 n318

theorem c109683 (m : Model) : m.v 39 ≤ m.v 230 → ¬ m.v 38 ≤ m.v 230 → False := by
  intro p2192 n412
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p531 p2192 n412

theorem c109684 (m : Model) : m.v 39 ≤ m.v 231 → ¬ m.v 38 ≤ m.v 231 → False := by
  intro p427 n2179
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p531 p427 n2179

theorem c109687 (m : Model) : m.v 39 ≤ m.v 303 → ¬ m.v 38 ≤ m.v 303 → False := by
  intro p507 n2329
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p531 p507 n2329

theorem c109688 (m : Model) : ¬ m.v 38 ≤ m.v 47 → m.v 38 ≤ m.v 46 → False := by
  intro n3618 p496
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  exact neg_trans p496 p546 n3618

theorem c109701 (m : Model) : m.v 55 ≤ m.v 23 → ¬ m.v 38 ≤ m.v 23 → False := by
  intro p387 n3409
  have p529 : m.v 38 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107086 m tmp)
  exact neg_trans p529 p387 n3409

theorem c109702 (m : Model) : m.v 55 ≤ m.v 28 → ¬ m.v 38 ≤ m.v 28 → False := by
  intro p3533 n419
  have p529 : m.v 38 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107086 m tmp)
  exact neg_trans p529 p3533 n419

theorem c109718 (m : Model) : m.v 55 ≤ m.v 230 → ¬ m.v 38 ≤ m.v 230 → False := by
  intro p2083 n412
  have p529 : m.v 38 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107086 m tmp)
  exact neg_trans p529 p2083 n412

theorem c109765 (m : Model) : m.v 311 ≤ m.v 92 → ¬ m.v 38 ≤ m.v 92 → False := by
  intro p2908 n1339
  have p525 : m.v 38 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107083 m tmp)
  exact neg_trans p525 p2908 n1339

theorem c109806 (m : Model) : m.v 37 ≤ m.v 38 → m.v 39 ≤ m.v 37 → False := by
  intro p500 p514
  have n530 : ¬ m.v 39 ≤ m.v 38 := (fun tmp => c107044 m tmp)
  exact neg_trans p514 p500 n530

theorem c109807 (m : Model) : m.v 39 ≤ m.v 46 → m.v 46 ≤ m.v 38 → False := by
  intro p3630 p495
  have n530 : ¬ m.v 39 ≤ m.v 38 := (fun tmp => c107044 m tmp)
  exact neg_trans p3630 p495 n530

theorem c109819 (m : Model) : m.v 55 ≤ m.v 20 → ¬ m.v 39 ≤ m.v 20 → False := by
  intro p3385 n341
  have p527 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107085 m tmp)
  exact neg_trans p527 p3385 n341

theorem c109823 (m : Model) : m.v 55 ≤ m.v 28 → ¬ m.v 39 ≤ m.v 28 → False := by
  intro p3533 n434
  have p527 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107085 m tmp)
  exact neg_trans p527 p3533 n434

theorem c109826 (m : Model) : m.v 55 ≤ m.v 31 → ¬ m.v 39 ≤ m.v 31 → False := by
  intro p480 n432
  have p527 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107085 m tmp)
  exact neg_trans p527 p480 n432

theorem c109838 (m : Model) : ¬ m.v 39 ≤ m.v 183 → m.v 55 ≤ m.v 183 → False := by
  intro n1811 p382
  have p527 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107085 m tmp)
  exact neg_trans p527 p382 n1811

theorem c109839 (m : Model) : m.v 55 ≤ m.v 230 → ¬ m.v 39 ≤ m.v 230 → False := by
  intro p2083 n2192
  have p527 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107085 m tmp)
  exact neg_trans p527 p2083 n2192

theorem c109840 (m : Model) : m.v 55 ≤ m.v 231 → ¬ m.v 39 ≤ m.v 231 → False := by
  intro p2046 n427
  have p527 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107085 m tmp)
  exact neg_trans p527 p2046 n427

theorem c109842 (m : Model) : ¬ m.v 39 ≤ m.v 247 → m.v 55 ≤ m.v 247 → False := by
  intro n2033 p475
  have p527 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107085 m tmp)
  exact neg_trans p527 p475 n2033

theorem c109853 (m : Model) : m.v 39 ≤ m.v 102 → ¬ m.v 39 ≤ m.v 103 → False := by
  intro p1600 n180
  have p821 : m.v 102 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107123 m tmp)
  exact neg_trans p1600 p821 n180

theorem c109873 (m : Model) : m.v 39 ≤ m.v 166 → ¬ m.v 39 ≤ m.v 167 → False := by
  intro p1970 n334
  have p965 : m.v 166 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107170 m tmp)
  exact neg_trans p1970 p965 n334

theorem c109893 (m : Model) : m.v 39 ≤ m.v 231 → m.v 231 ≤ m.v 38 → False := by
  intro p427 p2180
  have n530 : ¬ m.v 39 ≤ m.v 38 := (fun tmp => c107044 m tmp)
  exact neg_trans p427 p2180 n530

theorem c109934 (m : Model) : ¬ m.v 46 ≤ m.v 21 → m.v 46 ≤ m.v 29 → False := by
  intro n357 p450
  have p261 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107319 m tmp)
  exact neg_trans p450 p261 n357

theorem c109939 (m : Model) : ¬ m.v 46 ≤ m.v 13 → m.v 47 ≤ m.v 13 → False := by
  intro n202 p218
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  exact neg_trans p546 p218 n202

theorem c109941 (m : Model) : ¬ m.v 46 ≤ m.v 15 → m.v 47 ≤ m.v 15 → False := by
  intro n3076 p216
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  exact neg_trans p546 p216 n3076

theorem c109944 (m : Model) : ¬ m.v 46 ≤ m.v 21 → m.v 47 ≤ m.v 21 → False := by
  intro n357 p373
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  exact neg_trans p546 p373 n357

theorem c109945 (m : Model) : m.v 47 ≤ m.v 22 → ¬ m.v 46 ≤ m.v 22 → False := by
  intro p3434 n355
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  exact neg_trans p546 p3434 n355

theorem c109946 (m : Model) : ¬ m.v 46 ≤ m.v 23 → m.v 47 ≤ m.v 23 → False := by
  intro n3446 p371
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  exact neg_trans p546 p371 n3446

theorem c109949 (m : Model) : m.v 47 ≤ m.v 30 → ¬ m.v 46 ≤ m.v 30 → False := by
  intro p3582 n448
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  exact neg_trans p546 p3582 n448

theorem c109952 (m : Model) : m.v 47 ≤ m.v 38 → ¬ m.v 46 ≤ m.v 38 → False := by
  intro p3619 n495
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  exact neg_trans p546 p3619 n495

theorem c109962 (m : Model) : m.v 47 ≤ m.v 174 → ¬ m.v 46 ≤ m.v 174 → False := by
  intro p1972 n350
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  exact neg_trans p546 p1972 n350

theorem c109979 (m : Model) : m.v 55 ≤ m.v 22 → ¬ m.v 46 ≤ m.v 22 → False := by
  intro p389 n355
  have p544 : m.v 46 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107143 m tmp)
  exact neg_trans p544 p389 n355

theorem c109980 (m : Model) : m.v 55 ≤ m.v 23 → ¬ m.v 46 ≤ m.v 23 → False := by
  intro p387 n3446
  have p544 : m.v 46 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107143 m tmp)
  exact neg_trans p544 p387 n3446

theorem c109982 (m : Model) : m.v 55 ≤ m.v 29 → ¬ m.v 46 ≤ m.v 29 → False := by
  intro p3570 n450
  have p544 : m.v 46 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107143 m tmp)
  exact neg_trans p544 p3570 n450

theorem c109985 (m : Model) : m.v 55 ≤ m.v 37 → ¬ m.v 46 ≤ m.v 37 → False := by
  intro p3607 n497
  have p544 : m.v 46 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107143 m tmp)
  exact neg_trans p544 p3607 n497

theorem c109994 (m : Model) : m.v 55 ≤ m.v 174 → ¬ m.v 46 ≤ m.v 174 → False := by
  intro p1935 n350
  have p544 : m.v 46 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107143 m tmp)
  exact neg_trans p544 p1935 n350

theorem c109996 (m : Model) : ¬ m.v 46 ≤ m.v 183 → m.v 55 ≤ m.v 183 → False := by
  intro n1922 p382
  have p544 : m.v 46 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107143 m tmp)
  exact neg_trans p544 p382 n1922

theorem c110000 (m : Model) : ¬ m.v 46 ≤ m.v 247 → m.v 55 ≤ m.v 247 → False := by
  intro n2144 p475
  have p544 : m.v 46 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107143 m tmp)
  exact neg_trans p544 p475 n2144

theorem c110012 (m : Model) : m.v 46 ≤ m.v 93 → ¬ m.v 46 ≤ m.v 29 → False := by
  intro p1341 n450
  have p100 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107345 m tmp)
  exact neg_trans p1341 p100 n450

theorem c110025 (m : Model) : m.v 46 ≤ m.v 157 → ¬ m.v 46 ≤ m.v 29 → False := by
  intro p1711 n450
  have p255 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107314 m tmp)
  exact neg_trans p1711 p255 n450

theorem c110043 (m : Model) : ¬ m.v 46 ≤ m.v 15 → m.v 303 ≤ m.v 15 → False := by
  intro n3076 p1393
  have p2292 : m.v 46 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107192 m tmp)
  exact neg_trans p2292 p1393 n3076

theorem c110047 (m : Model) : m.v 303 ≤ m.v 28 → ¬ m.v 46 ≤ m.v 28 → False := by
  intro p2131 n3459
  have p2292 : m.v 46 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107192 m tmp)
  exact neg_trans p2292 p2131 n3459

theorem c110057 (m : Model) : ¬ m.v 46 ≤ m.v 183 → m.v 303 ≤ m.v 183 → False := by
  intro n1922 p3342
  have p2292 : m.v 46 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107192 m tmp)
  exact neg_trans p2292 p3342 n1922

theorem c110063 (m : Model) : m.v 311 ≤ m.v 22 → ¬ m.v 46 ≤ m.v 22 → False := by
  intro p1837 n355
  have p2255 : m.v 46 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107147 m tmp)
  exact neg_trans p2255 p1837 n355

theorem c110075 (m : Model) : m.v 375 ≤ m.v 22 → ¬ m.v 46 ≤ m.v 22 → False := by
  intro p1911 n355
  have p540 : m.v 46 ≤ m.v 375 := Classical.byContradiction (fun tmp => c107141 m tmp)
  exact neg_trans p540 p1911 n355

theorem c110097 (m : Model) : ¬ m.v 47 ≤ m.v 11 → m.v 47 ≤ m.v 21 → False := by
  intro n2867 p373
  have p2398 : m.v 21 ≤ m.v 11 := Classical.byContradiction (fun tmp => c107342 m tmp)
  exact neg_trans p373 p2398 n2867

theorem c110099 (m : Model) : ¬ m.v 47 ≤ m.v 19 → m.v 47 ≤ m.v 21 → False := by
  intro n3237 p373
  have p265 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107323 m tmp)
  exact neg_trans p373 p265 n3237

theorem c110107 (m : Model) : ¬ m.v 47 ≤ m.v 19 → m.v 47 ≤ m.v 29 → False := by
  intro n3237 p466
  have p263 : m.v 29 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107320 m tmp)
  exact neg_trans p466 p263 n3237

theorem c110113 (m : Model) : m.v 47 ≤ m.v 38 → ¬ m.v 47 ≤ m.v 39 → False := by
  intro p3619 n510
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p3619 p531 n510

theorem c110124 (m : Model) : m.v 55 ≤ m.v 21 → ¬ m.v 47 ≤ m.v 21 → False := by
  intro p3422 n373
  have p542 : m.v 47 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107142 m tmp)
  exact neg_trans p542 p3422 n373

theorem c110128 (m : Model) : m.v 55 ≤ m.v 29 → ¬ m.v 47 ≤ m.v 29 → False := by
  intro p3570 n466
  have p542 : m.v 47 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107142 m tmp)
  exact neg_trans p542 p3570 n466

theorem c110131 (m : Model) : m.v 55 ≤ m.v 37 → ¬ m.v 47 ≤ m.v 37 → False := by
  intro p3607 n512
  have p542 : m.v 47 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107142 m tmp)
  exact neg_trans p542 p3607 n512

theorem c110136 (m : Model) : m.v 55 ≤ m.v 111 → ¬ m.v 47 ≤ m.v 111 → False := by
  intro p1528 n211
  have p542 : m.v 47 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107142 m tmp)
  exact neg_trans p542 p1528 n211

theorem c110141 (m : Model) : m.v 55 ≤ m.v 175 → ¬ m.v 47 ≤ m.v 175 → False := by
  intro p1898 n366
  have p542 : m.v 47 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107142 m tmp)
  exact neg_trans p542 p1898 n366

theorem c110142 (m : Model) : ¬ m.v 47 ≤ m.v 183 → m.v 55 ≤ m.v 183 → False := by
  intro n1885 p382
  have p542 : m.v 47 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107142 m tmp)
  exact neg_trans p542 p382 n1885

theorem c110178 (m : Model) : m.v 47 ≤ m.v 157 → ¬ m.v 47 ≤ m.v 29 → False := by
  intro p1748 n466
  have p255 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107314 m tmp)
  exact neg_trans p1748 p255 n466

theorem c110186 (m : Model) : m.v 47 ≤ m.v 167 → ¬ m.v 47 ≤ m.v 175 → False := by
  intro p1787 n366
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p1787 p946 n366

theorem c110195 (m : Model) : m.v 47 ≤ m.v 175 → ¬ m.v 47 ≤ m.v 247 → False := by
  intro p366 n2107
  have p3217 : m.v 175 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107259 m tmp)
  exact neg_trans p366 p3217 n2107

theorem c110219 (m : Model) : m.v 303 ≤ m.v 95 → ¬ m.v 47 ≤ m.v 95 → False := by
  intro p2725 n1306
  have p505 : m.v 47 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107015 m tmp)
  exact neg_trans p505 p2725 n1306

theorem c110231 (m : Model) : m.v 311 ≤ m.v 28 → ¬ m.v 47 ≤ m.v 28 → False := by
  intro p2168 n3496
  have p2218 : m.v 47 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107017 m tmp)
  exact neg_trans p2218 p2168 n3496

theorem c110232 (m : Model) : m.v 311 ≤ m.v 30 → ¬ m.v 47 ≤ m.v 30 → False := by
  intro p2059 n3582
  have p2218 : m.v 47 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107017 m tmp)
  exact neg_trans p2218 p2059 n3582

theorem c110248 (m : Model) : m.v 375 ≤ m.v 87 → ¬ m.v 47 ≤ m.v 87 → False := by
  intro p2614 n1158
  have p538 : m.v 47 ≤ m.v 375 := Classical.byContradiction (fun tmp => c107018 m tmp)
  exact neg_trans p538 p2614 n1158

theorem c110303 (m : Model) : m.v 55 ≤ m.v 28 → m.v 28 ≤ m.v 39 → False := by
  intro p3533 p435
  have n526 : ¬ m.v 55 ≤ m.v 39 := (fun tmp => c107042 m tmp)
  exact neg_trans p3533 p435 n526

theorem c110323 (m : Model) : m.v 55 ≤ m.v 37 → m.v 37 ≤ m.v 38 → False := by
  intro p3607 p500
  have n528 : ¬ m.v 55 ≤ m.v 38 := (fun tmp => c107043 m tmp)
  exact neg_trans p3607 p500 n528

theorem c110362 (m : Model) : m.v 119 ≤ m.v 47 → m.v 55 ≤ m.v 119 → False := by
  intro p1516 p226
  have n541 : ¬ m.v 55 ≤ m.v 47 := (fun tmp => c107077 m tmp)
  exact neg_trans p226 p1516 n541

theorem c110375 (m : Model) : m.v 55 ≤ m.v 166 → ¬ m.v 55 ≤ m.v 167 → False := by
  intro p1861 n1824
  have p965 : m.v 166 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107170 m tmp)
  exact neg_trans p1861 p965 n1824

theorem c110382 (m : Model) : m.v 55 ≤ m.v 167 → m.v 167 ≤ m.v 47 → False := by
  intro p1824 p1788
  have n541 : ¬ m.v 55 ≤ m.v 47 := (fun tmp => c107077 m tmp)
  exact neg_trans p1824 p1788 n541

theorem c110390 (m : Model) : m.v 55 ≤ m.v 174 → ¬ m.v 55 ≤ m.v 175 → False := by
  intro p1935 n1898
  have p980 : m.v 174 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107199 m tmp)
  exact neg_trans p1935 p980 n1898

theorem c110396 (m : Model) : m.v 55 ≤ m.v 175 → m.v 175 ≤ m.v 47 → False := by
  intro p1898 p365
  have n541 : ¬ m.v 55 ≤ m.v 47 := (fun tmp => c107077 m tmp)
  exact neg_trans p1898 p365 n541

theorem c110406 (m : Model) : m.v 55 ≤ m.v 230 → m.v 230 ≤ m.v 39 → False := by
  intro p2083 p2193
  have n526 : ¬ m.v 55 ≤ m.v 39 := (fun tmp => c107042 m tmp)
  exact neg_trans p2083 p2193 n526

theorem c110411 (m : Model) : m.v 55 ≤ m.v 231 → m.v 231 ≤ m.v 39 → False := by
  intro p2046 p426
  have n526 : ¬ m.v 55 ≤ m.v 39 := (fun tmp => c107042 m tmp)
  exact neg_trans p2046 p426 n526

theorem c110412 (m : Model) : m.v 55 ≤ m.v 231 → m.v 231 ≤ m.v 47 → False := by
  intro p2046 p2010
  have n541 : ¬ m.v 55 ≤ m.v 47 := (fun tmp => c107077 m tmp)
  exact neg_trans p2046 p2010 n541

theorem c110415 (m : Model) : m.v 55 ≤ m.v 238 → m.v 238 ≤ m.v 47 → False := by
  intro p2157 p2195
  have n541 : ¬ m.v 55 ≤ m.v 47 := (fun tmp => c107077 m tmp)
  exact neg_trans p2157 p2195 n541

theorem c110427 (m : Model) : m.v 55 ≤ m.v 302 → m.v 302 ≤ m.v 47 → False := by
  intro p2268 p2306
  have n541 : ¬ m.v 55 ≤ m.v 47 := (fun tmp => c107077 m tmp)
  exact neg_trans p2268 p2306 n541

theorem c110437 (m : Model) : m.v 311 ≤ m.v 28 → ¬ m.v 55 ≤ m.v 28 → False := by
  intro p2168 n3533
  have p521 : m.v 55 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107080 m tmp)
  exact neg_trans p521 p2168 n3533

theorem c110459 (m : Model) : ¬ m.v 83 ≤ m.v 13 → m.v 83 ≤ m.v 21 → False := by
  intro n1670 p1300
  have p44 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => c107373 m tmp)
  exact neg_trans p1300 p44 n1670

theorem c110460 (m : Model) : ¬ m.v 83 ≤ m.v 13 → m.v 83 ≤ m.v 29 → False := by
  intro n1670 p1152
  have p106 : m.v 29 ≤ m.v 13 := Classical.byContradiction (fun tmp => c107351 m tmp)
  exact neg_trans p1152 p106 n1670

theorem c110461 (m : Model) : m.v 83 ≤ m.v 29 → ¬ m.v 83 ≤ m.v 21 → False := by
  intro p1152 n1300
  have p261 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107319 m tmp)
  exact neg_trans p1152 p261 n1300

theorem c110504 (m : Model) : ¬ m.v 84 ≤ m.v 13 → m.v 84 ≤ m.v 21 → False := by
  intro n1781 p1411
  have p44 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => c107373 m tmp)
  exact neg_trans p1411 p44 n1781

theorem c110505 (m : Model) : m.v 84 ≤ m.v 38 → ¬ m.v 84 ≤ m.v 39 → False := by
  intro p1192 n1229
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p1192 p531 n1229

theorem c110598 (m : Model) : m.v 11 ≤ m.v 87 → ¬ m.v 85 ≤ m.v 87 → False := by
  intro p1731 n672
  have p1658 : m.v 85 ≤ m.v 11 := Classical.byContradiction (fun tmp => c107374 m tmp)
  exact neg_trans p1658 p1731 n672

theorem c110605 (m : Model) : m.v 11 ≤ m.v 111 → ¬ m.v 85 ≤ m.v 111 → False := by
  intro p2126 n670
  have p1658 : m.v 85 ≤ m.v 11 := Classical.byContradiction (fun tmp => c107374 m tmp)
  exact neg_trans p1658 p2126 n670

theorem c110652 (m : Model) : m.v 19 ≤ m.v 87 → ¬ m.v 85 ≤ m.v 87 → False := by
  intro p1361 n672
  have p1288 : m.v 85 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107375 m tmp)
  exact neg_trans p1288 p1361 n672

theorem c110660 (m : Model) : m.v 19 ≤ m.v 174 → ¬ m.v 85 ≤ m.v 174 → False := by
  intro p2091 n652
  have p1288 : m.v 85 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107375 m tmp)
  exact neg_trans p1288 p2091 n652

theorem c110666 (m : Model) : ¬ m.v 85 ≤ m.v 12 → m.v 21 ≤ m.v 12 → False := by
  intro n1769 p2509
  have p38 : m.v 85 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107368 m tmp)
  exact neg_trans p38 p2509 n1769

theorem c110667 (m : Model) : m.v 21 ≤ m.v 14 → ¬ m.v 85 ≤ m.v 14 → False := by
  intro p2632 n1892
  have p38 : m.v 85 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107368 m tmp)
  exact neg_trans p38 p2632 n1892

theorem c110669 (m : Model) : ¬ m.v 85 ≤ m.v 20 → m.v 21 ≤ m.v 20 → False := by
  intro n1399 p311
  have p38 : m.v 85 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107368 m tmp)
  exact neg_trans p38 p311 n1399

theorem c110676 (m : Model) : m.v 21 ≤ m.v 84 → ¬ m.v 85 ≤ m.v 84 → False := by
  intro p1410 n615
  have p38 : m.v 85 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107368 m tmp)
  exact neg_trans p38 p1410 n615

theorem c110721 (m : Model) : ¬ m.v 85 ≤ m.v 119 → m.v 85 ≤ m.v 111 → False := by
  intro n3423 p670
  have p832 : m.v 111 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107161 m tmp)
  exact neg_trans p670 p832 n3423

theorem c110732 (m : Model) : m.v 85 ≤ m.v 165 → ¬ m.v 85 ≤ m.v 175 → False := by
  intro p608 n666
  have p948 : m.v 165 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107113 m tmp)
  exact neg_trans p608 p948 n666

theorem c110834 (m : Model) : m.v 86 ≤ m.v 174 → ¬ m.v 86 ≤ m.v 247 → False := by
  intro p650 n2465
  have p3254 : m.v 174 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107260 m tmp)
  exact neg_trans p650 p3254 n2465

theorem c110841 (m : Model) : ¬ m.v 86 ≤ m.v 247 → m.v 86 ≤ m.v 183 → False := by
  intro n2465 p680
  have p910 : m.v 183 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107243 m tmp)
  exact neg_trans p680 p910 n2465

theorem c110842 (m : Model) : ¬ m.v 86 ≤ m.v 311 → m.v 86 ≤ m.v 183 → False := by
  intro n2576 p680
  have p955 : m.v 183 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107164 m tmp)
  exact neg_trans p680 p955 n2576

theorem c110904 (m : Model) : m.v 87 ≤ m.v 158 → ¬ m.v 87 ≤ m.v 159 → False := by
  intro p2930 n594
  have p920 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107256 m tmp)
  exact neg_trans p2930 p920 n594

theorem c110943 (m : Model) : ¬ m.v 87 ≤ m.v 247 → m.v 87 ≤ m.v 183 → False := by
  intro n2428 p678
  have p910 : m.v 183 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107243 m tmp)
  exact neg_trans p678 p910 n2428

theorem c110950 (m : Model) : ¬ m.v 92 ≤ m.v 311 → m.v 92 ≤ m.v 38 → False := by
  intro n2907 p1340
  have p525 : m.v 38 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107083 m tmp)
  exact neg_trans p1340 p525 n2907

theorem c110953 (m : Model) : ¬ m.v 92 ≤ m.v 13 → m.v 92 ≤ m.v 93 → False := by
  intro n2003 p701
  have p102 : m.v 93 ≤ m.v 13 := Classical.byContradiction (fun tmp => c107348 m tmp)
  exact neg_trans p701 p102 n2003

theorem c110956 (m : Model) : ¬ m.v 92 ≤ m.v 111 → m.v 92 ≤ m.v 101 → False := by
  intro n3497 p699
  have p804 : m.v 101 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107073 m tmp)
  exact neg_trans p699 p804 n3497

theorem c110961 (m : Model) : m.v 92 ≤ m.v 102 → ¬ m.v 92 ≤ m.v 111 → False := by
  intro p714 n3497
  have p3620 : m.v 102 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107137 m tmp)
  exact neg_trans p714 p3620 n3497

theorem c110962 (m : Model) : ¬ m.v 92 ≤ m.v 119 → m.v 92 ≤ m.v 102 → False := by
  intro n3534 p714
  have p819 : m.v 102 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107122 m tmp)
  exact neg_trans p714 p819 n3534

theorem c110996 (m : Model) : m.v 92 ≤ m.v 230 → ¬ m.v 92 ≤ m.v 239 → False := by
  intro p710 n2981
  have p3624 : m.v 230 ≤ m.v 239 := Classical.byContradiction (fun tmp => c104929 m tmp)
  exact neg_trans p710 p3624 n2981

theorem c111096 (m : Model) : m.v 19 ≤ m.v 229 → ¬ m.v 93 ≤ m.v 229 → False := by
  intro p1758 n693
  have p1140 : m.v 93 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107360 m tmp)
  exact neg_trans p1140 p1758 n693

theorem c111118 (m : Model) : m.v 21 ≤ m.v 156 → ¬ m.v 93 ≤ m.v 156 → False := by
  intro p2005 n2523
  have p1068 : m.v 93 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107359 m tmp)
  exact neg_trans p1068 p2005 n2523

theorem c111133 (m : Model) : ¬ m.v 93 ≤ m.v 28 → m.v 29 ≤ m.v 28 → False := by
  intro n1401 p406
  have p100 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107345 m tmp)
  exact neg_trans p100 p406 n1401

theorem c111136 (m : Model) : ¬ m.v 93 ≤ m.v 37 → m.v 29 ≤ m.v 37 → False := by
  intro n1266 p403
  have p100 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107345 m tmp)
  exact neg_trans p100 p403 n1266

theorem c111144 (m : Model) : m.v 29 ≤ m.v 101 → ¬ m.v 93 ≤ m.v 101 → False := by
  intro p1252 n697
  have p100 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107345 m tmp)
  exact neg_trans p100 p1252 n697

theorem c111154 (m : Model) : m.v 29 ≤ m.v 230 → ¬ m.v 93 ≤ m.v 230 → False := by
  intro p2216 n2956
  have p100 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107345 m tmp)
  exact neg_trans p100 p2216 n2956

theorem c111156 (m : Model) : m.v 29 ≤ m.v 238 → ¬ m.v 93 ≤ m.v 238 → False := by
  intro p447 n740
  have p100 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107345 m tmp)
  exact neg_trans p100 p447 n740

theorem c111160 (m : Model) : m.v 29 ≤ m.v 303 → ¬ m.v 93 ≤ m.v 303 → False := by
  intro p2056 n2796
  have p100 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107345 m tmp)
  exact neg_trans p100 p2056 n2796

theorem c111239 (m : Model) : ¬ m.v 94 ≤ m.v 103 → m.v 94 ≤ m.v 102 → False := by
  intro n3546 p712
  have p821 : m.v 102 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107123 m tmp)
  exact neg_trans p712 p821 n3546

theorem c111240 (m : Model) : ¬ m.v 94 ≤ m.v 111 → m.v 94 ≤ m.v 102 → False := by
  intro n3583 p712
  have p3620 : m.v 102 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107137 m tmp)
  exact neg_trans p712 p3620 n3583

theorem c111285 (m : Model) : m.v 94 ≤ m.v 230 → ¬ m.v 94 ≤ m.v 239 → False := by
  intro p708 n3067
  have p3624 : m.v 230 ≤ m.v 239 := Classical.byContradiction (fun tmp => c104929 m tmp)
  exact neg_trans p708 p3624 n3067

theorem c111327 (m : Model) : ¬ m.v 95 ≤ m.v 119 → m.v 95 ≤ m.v 103 → False := by
  intro n772 p727
  have p817 : m.v 103 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107121 m tmp)
  exact neg_trans p727 p817 n772

theorem c111347 (m : Model) : m.v 95 ≤ m.v 158 → ¬ m.v 95 ≤ m.v 159 → False := by
  intro p2708 n592
  have p920 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107256 m tmp)
  exact neg_trans p2708 p920 n592

theorem c111390 (m : Model) : m.v 101 ≤ m.v 46 → ¬ m.v 101 ≤ m.v 47 → False := by
  intro p1453 n1490
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  exact neg_trans p1453 p546 n1490

theorem c111399 (m : Model) : ¬ m.v 101 ≤ m.v 29 → m.v 101 ≤ m.v 93 → False := by
  intro n1253 p696
  have p100 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107345 m tmp)
  exact neg_trans p696 p100 n1253

theorem c111418 (m : Model) : m.v 103 ≤ m.v 93 → ¬ m.v 101 ≤ m.v 93 → False := by
  intro p3510 n696
  have p806 : m.v 101 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107074 m tmp)
  exact neg_trans p806 p3510 n696

theorem c111427 (m : Model) : m.v 103 ≤ m.v 229 → ¬ m.v 101 ≤ m.v 229 → False := by
  intro p2895 n691
  have p806 : m.v 101 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107074 m tmp)
  exact neg_trans p806 p2895 n691

theorem c111429 (m : Model) : m.v 103 ≤ m.v 231 → ¬ m.v 101 ≤ m.v 231 → False := by
  intro p721 n2882
  have p806 : m.v 101 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107074 m tmp)
  exact neg_trans p806 p721 n2882

theorem c111449 (m : Model) : m.v 111 ≤ m.v 92 → ¬ m.v 101 ≤ m.v 92 → False := by
  intro p3498 n698
  have p804 : m.v 101 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107073 m tmp)
  exact neg_trans p804 p3498 n698

theorem c111457 (m : Model) : ¬ m.v 101 ≤ m.v 175 → m.v 111 ≤ m.v 175 → False := by
  intro n2586 p662
  have p804 : m.v 101 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107073 m tmp)
  exact neg_trans p804 p662 n2586

theorem c111458 (m : Model) : m.v 111 ≤ m.v 229 → ¬ m.v 101 ≤ m.v 229 → False := by
  intro p2821 n691
  have p804 : m.v 101 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107073 m tmp)
  exact neg_trans p804 p2821 n691

theorem c111478 (m : Model) : m.v 119 ≤ m.v 92 → ¬ m.v 101 ≤ m.v 92 → False := by
  intro p3535 n698
  have p3608 : m.v 101 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107139 m tmp)
  exact neg_trans p3608 p3535 n698

theorem c111479 (m : Model) : m.v 119 ≤ m.v 93 → ¬ m.v 101 ≤ m.v 93 → False := by
  intro p3572 n696
  have p3608 : m.v 101 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107139 m tmp)
  exact neg_trans p3608 p3572 n696

theorem c111520 (m : Model) : ¬ m.v 101 ≤ m.v 156 → m.v 303 ≤ m.v 156 → False := by
  intro n2412 p3241
  have p800 : m.v 101 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107069 m tmp)
  exact neg_trans p800 p3241 n2412

theorem c111534 (m : Model) : m.v 311 ≤ m.v 156 → ¬ m.v 101 ≤ m.v 156 → False := by
  intro p3278 n2412
  have p3057 : m.v 101 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107132 m tmp)
  exact neg_trans p3057 p3278 n2412

theorem c111579 (m : Model) : m.v 103 ≤ m.v 94 → ¬ m.v 102 ≤ m.v 94 → False := by
  intro p3547 n711
  have p821 : m.v 102 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107123 m tmp)
  exact neg_trans p821 p3547 n711

theorem c111581 (m : Model) : m.v 103 ≤ m.v 110 → ¬ m.v 102 ≤ m.v 110 → False := by
  intro p3633 n787
  have p821 : m.v 102 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107123 m tmp)
  exact neg_trans p821 p3633 n787

theorem c111584 (m : Model) : m.v 103 ≤ m.v 166 → ¬ m.v 102 ≤ m.v 166 → False := by
  intro p2710 n620
  have p821 : m.v 102 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107123 m tmp)
  exact neg_trans p821 p2710 n620

theorem c111587 (m : Model) : m.v 103 ≤ m.v 229 → ¬ m.v 102 ≤ m.v 229 → False := by
  intro p2895 n2858
  have p821 : m.v 102 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107123 m tmp)
  exact neg_trans p821 p2895 n2858

theorem c111588 (m : Model) : m.v 103 ≤ m.v 230 → ¬ m.v 102 ≤ m.v 230 → False := by
  intro p2932 n706
  have p821 : m.v 102 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107123 m tmp)
  exact neg_trans p821 p2932 n706

theorem c111589 (m : Model) : m.v 103 ≤ m.v 231 → ¬ m.v 102 ≤ m.v 231 → False := by
  intro p721 n2919
  have p821 : m.v 102 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107123 m tmp)
  exact neg_trans p821 p721 n2919

theorem c111591 (m : Model) : m.v 103 ≤ m.v 302 → ¬ m.v 102 ≤ m.v 302 → False := by
  intro p3082 n783
  have p821 : m.v 102 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107123 m tmp)
  exact neg_trans p821 p3082 n783

theorem c111607 (m : Model) : ¬ m.v 102 ≤ m.v 92 → m.v 111 ≤ m.v 92 → False := by
  intro n713 p3498
  have p3620 : m.v 102 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107137 m tmp)
  exact neg_trans p3620 p3498 n713

theorem c111609 (m : Model) : m.v 111 ≤ m.v 94 → ¬ m.v 102 ≤ m.v 94 → False := by
  intro p3584 n711
  have p3620 : m.v 102 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107137 m tmp)
  exact neg_trans p3620 p3584 n711

theorem c111615 (m : Model) : m.v 111 ≤ m.v 229 → ¬ m.v 102 ≤ m.v 229 → False := by
  intro p2821 n2858
  have p3620 : m.v 102 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107137 m tmp)
  exact neg_trans p3620 p2821 n2858

theorem c111637 (m : Model) : m.v 119 ≤ m.v 92 → ¬ m.v 102 ≤ m.v 92 → False := by
  intro p3535 n713
  have p819 : m.v 102 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107122 m tmp)
  exact neg_trans p819 p3535 n713

theorem c111642 (m : Model) : m.v 119 ≤ m.v 166 → ¬ m.v 102 ≤ m.v 166 → False := by
  intro p2601 n620
  have p819 : m.v 102 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107122 m tmp)
  exact neg_trans p819 p2601 n620

theorem c111646 (m : Model) : m.v 119 ≤ m.v 230 → ¬ m.v 102 ≤ m.v 230 → False := by
  intro p2823 n706
  have p819 : m.v 102 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107122 m tmp)
  exact neg_trans p819 p2823 n706

theorem c111736 (m : Model) : ¬ m.v 103 ≤ m.v 55 → m.v 103 ≤ m.v 47 → False := by
  intro n1455 p1418
  have p542 : m.v 47 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107142 m tmp)
  exact neg_trans p1418 p542 n1455

theorem c111767 (m : Model) : ¬ m.v 103 ≤ m.v 12 → m.v 111 ≤ m.v 12 → False := by
  intro n183 p2238
  have p802 : m.v 103 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107072 m tmp)
  exact neg_trans p802 p2238 n183

theorem c111775 (m : Model) : ¬ m.v 103 ≤ m.v 47 → m.v 111 ≤ m.v 47 → False := by
  intro n1418 p210
  have p802 : m.v 103 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107072 m tmp)
  exact neg_trans p802 p210 n1418

theorem c111782 (m : Model) : m.v 111 ≤ m.v 92 → ¬ m.v 103 ≤ m.v 92 → False := by
  intro p3498 n728
  have p802 : m.v 103 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107072 m tmp)
  exact neg_trans p802 p3498 n728

theorem c111788 (m : Model) : m.v 111 ≤ m.v 167 → ¬ m.v 103 ≤ m.v 167 → False := by
  intro p2527 n634
  have p802 : m.v 103 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107072 m tmp)
  exact neg_trans p802 p2527 n634

theorem c111789 (m : Model) : ¬ m.v 103 ≤ m.v 175 → m.v 111 ≤ m.v 175 → False := by
  intro n2514 p662
  have p802 : m.v 103 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107072 m tmp)
  exact neg_trans p802 p662 n2514

theorem c111790 (m : Model) : m.v 111 ≤ m.v 183 → ¬ m.v 103 ≤ m.v 183 → False := by
  intro p2625 n2551
  have p802 : m.v 103 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107072 m tmp)
  exact neg_trans p802 p2625 n2551

theorem c111792 (m : Model) : m.v 111 ≤ m.v 231 → ¬ m.v 103 ≤ m.v 231 → False := by
  intro p2749 n721
  have p802 : m.v 103 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107072 m tmp)
  exact neg_trans p802 p2749 n721

theorem c111794 (m : Model) : m.v 111 ≤ m.v 247 → ¬ m.v 103 ≤ m.v 247 → False := by
  intro p2847 n2773
  have p802 : m.v 103 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107072 m tmp)
  exact neg_trans p802 p2847 n2773

theorem c111813 (m : Model) : m.v 119 ≤ m.v 92 → ¬ m.v 103 ≤ m.v 92 → False := by
  intro p3535 n728
  have p817 : m.v 103 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107121 m tmp)
  exact neg_trans p817 p3535 n728

theorem c111819 (m : Model) : m.v 119 ≤ m.v 167 → ¬ m.v 103 ≤ m.v 167 → False := by
  intro p2564 n634
  have p817 : m.v 103 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107121 m tmp)
  exact neg_trans p817 p2564 n634

theorem c111821 (m : Model) : ¬ m.v 103 ≤ m.v 183 → m.v 119 ≤ m.v 183 → False := by
  intro n2551 p676
  have p817 : m.v 103 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107121 m tmp)
  exact neg_trans p817 p676 n2551

theorem c111823 (m : Model) : m.v 119 ≤ m.v 231 → ¬ m.v 103 ≤ m.v 231 → False := by
  intro p2786 n721
  have p817 : m.v 103 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107121 m tmp)
  exact neg_trans p817 p2786 n721

theorem c111856 (m : Model) : m.v 103 ≤ m.v 230 → m.v 230 ≤ m.v 102 → False := by
  intro p2932 p705
  have n820 : ¬ m.v 103 ≤ m.v 102 := (fun tmp => c107063 m tmp)
  exact neg_trans p2932 p705 n820

theorem c111864 (m : Model) : m.v 303 ≤ m.v 12 → ¬ m.v 103 ≤ m.v 12 → False := by
  intro p1539 n183
  have p798 : m.v 103 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107067 m tmp)
  exact neg_trans p798 p1539 n183

theorem c111869 (m : Model) : ¬ m.v 103 ≤ m.v 28 → m.v 303 ≤ m.v 28 → False := by
  intro n1364 p2131
  have p798 : m.v 103 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107067 m tmp)
  exact neg_trans p798 p2131 n1364

theorem c111923 (m : Model) : ¬ m.v 110 ≤ m.v 47 → m.v 110 ≤ m.v 46 → False := by
  intro n1603 p194
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  exact neg_trans p194 p546 n1603

theorem c111945 (m : Model) : ¬ m.v 110 ≤ m.v 37 → m.v 111 ≤ m.v 37 → False := by
  intro n1440 p1477
  have p836 : m.v 110 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107163 m tmp)
  exact neg_trans p836 p1477 n1440

theorem c111949 (m : Model) : ¬ m.v 110 ≤ m.v 83 → m.v 111 ≤ m.v 83 → False := by
  intro n3202 p3239
  have p836 : m.v 110 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107163 m tmp)
  exact neg_trans p836 p3239 n3202

theorem c111956 (m : Model) : m.v 111 ≤ m.v 94 → ¬ m.v 110 ≤ m.v 94 → False := by
  intro p3584 n741
  have p836 : m.v 110 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107163 m tmp)
  exact neg_trans p836 p3584 n741

theorem c111960 (m : Model) : m.v 111 ≤ m.v 174 → ¬ m.v 110 ≤ m.v 174 → False := by
  intro p2712 n648
  have p836 : m.v 110 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107163 m tmp)
  exact neg_trans p836 p2712 n648

theorem c111961 (m : Model) : ¬ m.v 110 ≤ m.v 175 → m.v 111 ≤ m.v 175 → False := by
  intro n2699 p662
  have p836 : m.v 110 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107163 m tmp)
  exact neg_trans p836 p662 n2699

theorem c111967 (m : Model) : m.v 111 ≤ m.v 302 → ¬ m.v 110 ≤ m.v 302 → False := by
  intro p3045 n781
  have p836 : m.v 110 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107163 m tmp)
  exact neg_trans p836 p3045 n781

theorem c111983 (m : Model) : m.v 119 ≤ m.v 86 → ¬ m.v 110 ≤ m.v 86 → False := by
  intro p683 n653
  have p834 : m.v 110 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107162 m tmp)
  exact neg_trans p834 p683 n653

theorem c111985 (m : Model) : m.v 119 ≤ m.v 92 → ¬ m.v 110 ≤ m.v 92 → False := by
  intro p3535 n3461
  have p834 : m.v 110 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107162 m tmp)
  exact neg_trans p834 p3535 n3461

theorem c111986 (m : Model) : m.v 119 ≤ m.v 93 → ¬ m.v 110 ≤ m.v 93 → False := by
  intro p3572 n743
  have p834 : m.v 110 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107162 m tmp)
  exact neg_trans p834 p3572 n743

theorem c111991 (m : Model) : m.v 119 ≤ m.v 174 → ¬ m.v 110 ≤ m.v 174 → False := by
  intro p2675 n648
  have p834 : m.v 110 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107162 m tmp)
  exact neg_trans p834 p2675 n648

theorem c111993 (m : Model) : ¬ m.v 110 ≤ m.v 183 → m.v 119 ≤ m.v 183 → False := by
  intro n2662 p676
  have p834 : m.v 110 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107162 m tmp)
  exact neg_trans p834 p676 n2662

theorem c111998 (m : Model) : m.v 119 ≤ m.v 302 → ¬ m.v 110 ≤ m.v 302 → False := by
  intro p3008 n781
  have p834 : m.v 110 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107162 m tmp)
  exact neg_trans p834 p3008 n781

theorem c112031 (m : Model) : m.v 303 ≤ m.v 92 → ¬ m.v 110 ≤ m.v 92 → False := by
  intro p2871 n3461
  have p3032 : m.v 110 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107187 m tmp)
  exact neg_trans p3032 p2871 n3461

theorem c112116 (m : Model) : ¬ m.v 111 ≤ m.v 55 → m.v 111 ≤ m.v 47 → False := by
  intro n1529 p210
  have p542 : m.v 47 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107142 m tmp)
  exact neg_trans p210 p542 n1529

theorem c112148 (m : Model) : m.v 111 ≤ m.v 92 → m.v 92 ≤ m.v 102 → False := by
  intro p3498 p714
  have n3621 : ¬ m.v 111 ≤ m.v 102 := (fun tmp => c107136 m tmp)
  exact neg_trans p3498 p714 n3621

theorem c112182 (m : Model) : m.v 119 ≤ m.v 85 → ¬ m.v 111 ≤ m.v 85 → False := by
  intro p3424 n669
  have p832 : m.v 111 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107161 m tmp)
  exact neg_trans p832 p3424 n669

theorem c112185 (m : Model) : m.v 119 ≤ m.v 92 → ¬ m.v 111 ≤ m.v 92 → False := by
  intro p3535 n3498
  have p832 : m.v 111 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107161 m tmp)
  exact neg_trans p832 p3535 n3498

theorem c112186 (m : Model) : m.v 119 ≤ m.v 93 → ¬ m.v 111 ≤ m.v 93 → False := by
  intro p3572 n758
  have p832 : m.v 111 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107161 m tmp)
  exact neg_trans p832 p3572 n758

theorem c112189 (m : Model) : m.v 119 ≤ m.v 159 → ¬ m.v 111 ≤ m.v 159 → False := by
  intro p2453 n2416
  have p832 : m.v 111 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107161 m tmp)
  exact neg_trans p832 p2453 n2416

theorem c112193 (m : Model) : ¬ m.v 111 ≤ m.v 183 → m.v 119 ≤ m.v 183 → False := by
  intro n2625 p676
  have p832 : m.v 111 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107161 m tmp)
  exact neg_trans p832 p676 n2625

theorem c112194 (m : Model) : m.v 119 ≤ m.v 231 → ¬ m.v 111 ≤ m.v 231 → False := by
  intro p2786 n2749
  have p832 : m.v 111 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107161 m tmp)
  exact neg_trans p832 p2786 n2749

theorem c112198 (m : Model) : m.v 119 ≤ m.v 302 → ¬ m.v 111 ≤ m.v 302 → False := by
  intro p3008 n3045
  have p832 : m.v 111 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107161 m tmp)
  exact neg_trans p832 p3008 n3045

theorem c112219 (m : Model) : m.v 111 ≤ m.v 167 → ¬ m.v 111 ≤ m.v 175 → False := by
  intro p2527 n662
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p2527 p946 n662

theorem c112228 (m : Model) : m.v 111 ≤ m.v 175 → m.v 175 ≤ m.v 101 → False := by
  intro p662 p2587
  have n803 : ¬ m.v 111 ≤ m.v 101 := (fun tmp => c107034 m tmp)
  exact neg_trans p662 p2587 n803

theorem c112229 (m : Model) : m.v 111 ≤ m.v 175 → m.v 175 ≤ m.v 103 → False := by
  intro p662 p2515
  have n801 : ¬ m.v 111 ≤ m.v 103 := (fun tmp => c107033 m tmp)
  exact neg_trans p662 p2515 n801

theorem c112230 (m : Model) : m.v 175 ≤ m.v 110 → m.v 111 ≤ m.v 175 → False := by
  intro p2700 p662
  have n835 : ¬ m.v 111 ≤ m.v 110 := (fun tmp => c107095 m tmp)
  exact neg_trans p662 p2700 n835

theorem c112231 (m : Model) : ¬ m.v 111 ≤ m.v 183 → m.v 111 ≤ m.v 175 → False := by
  intro n2625 p662
  have p976 : m.v 175 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107197 m tmp)
  exact neg_trans p662 p976 n2625

theorem c112232 (m : Model) : ¬ m.v 111 ≤ m.v 247 → m.v 111 ≤ m.v 175 → False := by
  intro n2847 p662
  have p3217 : m.v 175 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107259 m tmp)
  exact neg_trans p662 p3217 n2847

theorem c112235 (m : Model) : m.v 111 ≤ m.v 183 → m.v 183 ≤ m.v 110 → False := by
  intro p2625 p2663
  have n835 : ¬ m.v 111 ≤ m.v 110 := (fun tmp => c107095 m tmp)
  exact neg_trans p2625 p2663 n835

theorem c112238 (m : Model) : m.v 111 ≤ m.v 229 → m.v 229 ≤ m.v 102 → False := by
  intro p2821 p2859
  have n3621 : ¬ m.v 111 ≤ m.v 102 := (fun tmp => c107136 m tmp)
  exact neg_trans p2821 p2859 n3621

theorem c112259 (m : Model) : m.v 303 ≤ m.v 13 → ¬ m.v 111 ≤ m.v 13 → False := by
  intro p1465 n214
  have p796 : m.v 111 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107064 m tmp)
  exact neg_trans p796 p1465 n214

theorem c112276 (m : Model) : m.v 303 ≤ m.v 159 → ¬ m.v 111 ≤ m.v 159 → False := by
  intro p3095 n2416
  have p796 : m.v 111 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107064 m tmp)
  exact neg_trans p796 p3095 n2416

theorem c112427 (m : Model) : m.v 119 ≤ m.v 158 → ¬ m.v 119 ≤ m.v 159 → False := by
  intro p2490 n2453
  have p920 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107256 m tmp)
  exact neg_trans p2490 p920 n2453

theorem c112480 (m : Model) : m.v 119 ≤ m.v 231 → m.v 231 ≤ m.v 111 → False := by
  intro p2786 p2750
  have n831 : ¬ m.v 119 ≤ m.v 111 := (fun tmp => c107093 m tmp)
  exact neg_trans p2786 p2750 n831

theorem c112498 (m : Model) : m.v 119 ≤ m.v 302 → m.v 302 ≤ m.v 111 → False := by
  intro p3008 p3046
  have n831 : ¬ m.v 119 ≤ m.v 111 := (fun tmp => c107093 m tmp)
  exact neg_trans p3008 p3046 n831

theorem c112509 (m : Model) : m.v 311 ≤ m.v 92 → ¬ m.v 119 ≤ m.v 92 → False := by
  intro p2908 n3535
  have p811 : m.v 119 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107117 m tmp)
  exact neg_trans p811 p2908 n3535

theorem c112532 (m : Model) : m.v 156 ≤ m.v 101 → ¬ m.v 156 ≤ m.v 103 → False := by
  intro p2413 n2487
  have p806 : m.v 101 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107074 m tmp)
  exact neg_trans p2413 p806 n2487

theorem c112534 (m : Model) : ¬ m.v 156 ≤ m.v 311 → m.v 156 ≤ m.v 101 → False := by
  intro n3277 p2413
  have p3057 : m.v 101 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107132 m tmp)
  exact neg_trans p2413 p3057 n3277

theorem c112549 (m : Model) : m.v 156 ≤ m.v 165 → ¬ m.v 156 ≤ m.v 167 → False := by
  intro p848 n876
  have p950 : m.v 165 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107114 m tmp)
  exact neg_trans p848 p950 n876

theorem c112555 (m : Model) : ¬ m.v 156 ≤ m.v 175 → m.v 156 ≤ m.v 166 → False := by
  intro n3499 p862
  have p3622 : m.v 166 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107206 m tmp)
  exact neg_trans p862 p3622 n3499

theorem c112560 (m : Model) : m.v 156 ≤ m.v 167 → ¬ m.v 156 ≤ m.v 175 → False := by
  intro p876 n3499
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p876 p946 n3499

theorem c112680 (m : Model) : ¬ m.v 157 ≤ m.v 20 → m.v 21 ≤ m.v 20 → False := by
  intro n1993 p311
  have p257 : m.v 157 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107315 m tmp)
  exact neg_trans p257 p311 n1993

theorem c112696 (m : Model) : m.v 21 ≤ m.v 156 → ¬ m.v 157 ≤ m.v 156 → False := by
  intro p2005 n849
  have p257 : m.v 157 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107315 m tmp)
  exact neg_trans p257 p2005 n849

theorem c112714 (m : Model) : ¬ m.v 157 ≤ m.v 28 → m.v 29 ≤ m.v 28 → False := by
  intro n1771 p406
  have p255 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107314 m tmp)
  exact neg_trans p255 p406 n1771

theorem c112715 (m : Model) : ¬ m.v 157 ≤ m.v 30 → m.v 29 ≤ m.v 30 → False := by
  intro n1895 p453
  have p255 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107314 m tmp)
  exact neg_trans p255 p453 n1895

theorem c112717 (m : Model) : ¬ m.v 157 ≤ m.v 37 → m.v 29 ≤ m.v 37 → False := by
  intro n1636 p403
  have p255 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107314 m tmp)
  exact neg_trans p255 p403 n1636

theorem c112718 (m : Model) : ¬ m.v 157 ≤ m.v 46 → m.v 29 ≤ m.v 46 → False := by
  intro n1712 p451
  have p255 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107314 m tmp)
  exact neg_trans p255 p451 n1712

theorem c112731 (m : Model) : m.v 29 ≤ m.v 165 → ¬ m.v 157 ≤ m.v 165 → False := by
  intro p1622 n846
  have p255 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107314 m tmp)
  exact neg_trans p255 p1622 n846

theorem c112764 (m : Model) : m.v 157 ≤ m.v 165 → ¬ m.v 157 ≤ m.v 175 → False := by
  intro p846 n904
  have p948 : m.v 165 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107113 m tmp)
  exact neg_trans p846 p948 n904

theorem c112832 (m : Model) : ¬ m.v 158 ≤ m.v 31 → m.v 159 ≤ m.v 31 → False := by
  intro n1969 p285
  have p920 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107256 m tmp)
  exact neg_trans p920 p285 n1969

theorem c112846 (m : Model) : m.v 159 ≤ m.v 165 → ¬ m.v 158 ≤ m.v 165 → False := by
  intro p3524 n3487
  have p920 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107256 m tmp)
  exact neg_trans p920 p3524 n3487

theorem c112847 (m : Model) : m.v 159 ≤ m.v 166 → ¬ m.v 158 ≤ m.v 166 → False := by
  intro p3561 n860
  have p920 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107256 m tmp)
  exact neg_trans p920 p3561 n860

theorem c112848 (m : Model) : ¬ m.v 158 ≤ m.v 167 → m.v 159 ≤ m.v 167 → False := by
  intro n3548 p874
  have p920 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107256 m tmp)
  exact neg_trans p920 p874 n3548

theorem c112851 (m : Model) : m.v 159 ≤ m.v 229 → ¬ m.v 158 ≤ m.v 229 → False := by
  intro p3376 n3339
  have p920 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107256 m tmp)
  exact neg_trans p920 p3376 n3339

theorem c112853 (m : Model) : ¬ m.v 158 ≤ m.v 231 → m.v 159 ≤ m.v 231 → False := by
  intro n3400 p870
  have p920 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107256 m tmp)
  exact neg_trans p920 p870 n3400

theorem c112858 (m : Model) : ¬ m.v 158 ≤ m.v 167 → m.v 158 ≤ m.v 166 → False := by
  intro n3548 p860
  have p965 : m.v 166 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107170 m tmp)
  exact neg_trans p860 p965 n3548

theorem c112859 (m : Model) : ¬ m.v 158 ≤ m.v 175 → m.v 158 ≤ m.v 166 → False := by
  intro n3585 p860
  have p3622 : m.v 166 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107206 m tmp)
  exact neg_trans p860 p3622 n3585

theorem c112988 (m : Model) : ¬ m.v 159 ≤ m.v 119 → m.v 159 ≤ m.v 111 → False := by
  intro n2454 p2417
  have p832 : m.v 111 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107161 m tmp)
  exact neg_trans p2417 p832 n2454

theorem c112998 (m : Model) : m.v 159 ≤ m.v 165 → m.v 165 ≤ m.v 158 → False := by
  intro p3524 p3488
  have n919 : ¬ m.v 159 ≤ m.v 158 := (fun tmp => c107242 m tmp)
  exact neg_trans p3524 p3488 n919

theorem c113042 (m : Model) : m.v 183 ≤ m.v 303 → ¬ m.v 159 ≤ m.v 303 → False := by
  intro p3341 n3094
  have p916 : m.v 159 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107254 m tmp)
  exact neg_trans p916 p3341 n3094

theorem c113123 (m : Model) : ¬ m.v 165 ≤ m.v 103 → m.v 165 ≤ m.v 101 → False := by
  intro n2674 p605
  have p806 : m.v 101 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107074 m tmp)
  exact neg_trans p605 p806 n2674

theorem c113124 (m : Model) : ¬ m.v 165 ≤ m.v 111 → m.v 165 ≤ m.v 101 → False := by
  intro n2600 p605
  have p804 : m.v 101 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107073 m tmp)
  exact neg_trans p605 p804 n2600

theorem c113158 (m : Model) : ¬ m.v 165 ≤ m.v 157 → m.v 167 ≤ m.v 157 → False := by
  intro n845 p3512
  have p950 : m.v 165 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107114 m tmp)
  exact neg_trans p950 p3512 n845

theorem c113162 (m : Model) : m.v 167 ≤ m.v 229 → ¬ m.v 165 ≤ m.v 229 → False := by
  intro p3265 n840
  have p950 : m.v 165 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107114 m tmp)
  exact neg_trans p950 p3265 n840

theorem c113173 (m : Model) : ¬ m.v 165 ≤ m.v 23 → m.v 175 ≤ m.v 23 → False := by
  intro n2265 p367
  have p948 : m.v 165 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107113 m tmp)
  exact neg_trans p948 p367 n2265

theorem c113181 (m : Model) : ¬ m.v 165 ≤ m.v 85 → m.v 175 ≤ m.v 85 → False := by
  intro n607 p665
  have p948 : m.v 165 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107113 m tmp)
  exact neg_trans p948 p665 n607

theorem c113189 (m : Model) : ¬ m.v 165 ≤ m.v 156 → m.v 175 ≤ m.v 156 → False := by
  intro n847 p3500
  have p948 : m.v 165 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107113 m tmp)
  exact neg_trans p948 p3500 n847

theorem c113193 (m : Model) : m.v 175 ≤ m.v 229 → ¬ m.v 165 ≤ m.v 229 → False := by
  intro p3191 n840
  have p948 : m.v 165 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107113 m tmp)
  exact neg_trans p948 p3191 n840

theorem c113202 (m : Model) : m.v 183 ≤ m.v 22 → ¬ m.v 165 ≤ m.v 22 → False := by
  intro p385 n2228
  have p3610 : m.v 165 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107116 m tmp)
  exact neg_trans p3610 p385 n2228

theorem c113217 (m : Model) : m.v 183 ≤ m.v 156 → ¬ m.v 165 ≤ m.v 156 → False := by
  intro p3537 n847
  have p3610 : m.v 165 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107116 m tmp)
  exact neg_trans p3610 p3537 n847

theorem c113218 (m : Model) : m.v 183 ≤ m.v 157 → ¬ m.v 165 ≤ m.v 157 → False := by
  intro p3574 n845
  have p3610 : m.v 165 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107116 m tmp)
  exact neg_trans p3610 p3574 n845

theorem c113277 (m : Model) : ¬ m.v 166 ≤ m.v 103 → m.v 166 ≤ m.v 102 → False := by
  intro n2711 p619
  have p821 : m.v 102 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107123 m tmp)
  exact neg_trans p619 p821 n2711

theorem c113284 (m : Model) : ¬ m.v 166 ≤ m.v 159 → m.v 166 ≤ m.v 158 → False := by
  intro n3562 p859
  have p920 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107256 m tmp)
  exact neg_trans p859 p920 n3562

theorem c113302 (m : Model) : ¬ m.v 166 ≤ m.v 92 → m.v 167 ≤ m.v 92 → False := by
  intro n2437 p2474
  have p965 : m.v 166 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107170 m tmp)
  exact neg_trans p965 p2474 n2437

theorem c113309 (m : Model) : m.v 167 ≤ m.v 158 → ¬ m.v 166 ≤ m.v 158 → False := by
  intro p3549 n859
  have p965 : m.v 166 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107170 m tmp)
  exact neg_trans p965 p3549 n859

theorem c113311 (m : Model) : m.v 167 ≤ m.v 174 → ¬ m.v 166 ≤ m.v 174 → False := by
  intro p3635 n931
  have p965 : m.v 166 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107170 m tmp)
  exact neg_trans p965 p3635 n931

theorem c113312 (m : Model) : m.v 167 ≤ m.v 229 → ¬ m.v 166 ≤ m.v 229 → False := by
  intro p3265 n3228
  have p965 : m.v 166 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107170 m tmp)
  exact neg_trans p965 p3265 n3228

theorem c113313 (m : Model) : m.v 167 ≤ m.v 230 → ¬ m.v 166 ≤ m.v 230 → False := by
  intro p3302 n854
  have p965 : m.v 166 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107170 m tmp)
  exact neg_trans p965 p3302 n854

theorem c113315 (m : Model) : m.v 167 ≤ m.v 302 → ¬ m.v 166 ≤ m.v 302 → False := by
  intro p3452 n927
  have p965 : m.v 166 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107170 m tmp)
  exact neg_trans p965 p3452 n927

theorem c113321 (m : Model) : ¬ m.v 166 ≤ m.v 23 → m.v 175 ≤ m.v 23 → False := by
  intro n2302 p367
  have p3622 : m.v 166 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107206 m tmp)
  exact neg_trans p3622 p367 n2302

theorem c113335 (m : Model) : m.v 175 ≤ m.v 156 → ¬ m.v 166 ≤ m.v 156 → False := by
  intro p3500 n861
  have p3622 : m.v 166 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107206 m tmp)
  exact neg_trans p3622 p3500 n861

theorem c113337 (m : Model) : m.v 175 ≤ m.v 158 → ¬ m.v 166 ≤ m.v 158 → False := by
  intro p3586 n859
  have p3622 : m.v 166 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107206 m tmp)
  exact neg_trans p3622 p3586 n859

theorem c113339 (m : Model) : m.v 175 ≤ m.v 229 → ¬ m.v 166 ≤ m.v 229 → False := by
  intro p3191 n3228
  have p3622 : m.v 166 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107206 m tmp)
  exact neg_trans p3622 p3191 n3228

theorem c113340 (m : Model) : m.v 175 ≤ m.v 231 → ¬ m.v 166 ≤ m.v 231 → False := by
  intro p3119 n3289
  have p3622 : m.v 166 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107206 m tmp)
  exact neg_trans p3622 p3119 n3289

theorem c113365 (m : Model) : m.v 183 ≤ m.v 156 → ¬ m.v 166 ≤ m.v 156 → False := by
  intro p3537 n861
  have p963 : m.v 166 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107169 m tmp)
  exact neg_trans p963 p3537 n861

theorem c113444 (m : Model) : m.v 167 ≤ m.v 21 → ¬ m.v 167 ≤ m.v 19 → False := by
  intro p2252 n2055
  have p265 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107323 m tmp)
  exact neg_trans p2252 p265 n2055

theorem c113452 (m : Model) : m.v 28 ≤ m.v 166 → m.v 167 ≤ m.v 28 → False := by
  intro p1696 p1734
  have n964 : ¬ m.v 167 ≤ m.v 166 := (fun tmp => c107103 m tmp)
  exact neg_trans p1734 p1696 n964

theorem c113454 (m : Model) : m.v 167 ≤ m.v 37 → m.v 37 ≤ m.v 166 → False := by
  intro p1921 p1883
  have n964 : ¬ m.v 167 ≤ m.v 166 := (fun tmp => c107103 m tmp)
  exact neg_trans p1921 p1883 n964

theorem c113455 (m : Model) : m.v 167 ≤ m.v 38 → ¬ m.v 167 ≤ m.v 39 → False := by
  intro p1958 n333
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p1958 p531 n333

theorem c113490 (m : Model) : ¬ m.v 167 ≤ m.v 111 → m.v 167 ≤ m.v 103 → False := by
  intro n2528 p633
  have p802 : m.v 103 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107072 m tmp)
  exact neg_trans p633 p802 n2528

theorem c113504 (m : Model) : m.v 167 ≤ m.v 158 → ¬ m.v 167 ≤ m.v 159 → False := by
  intro p3549 n873
  have p920 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107256 m tmp)
  exact neg_trans p3549 p920 n873

theorem c113506 (m : Model) : m.v 167 ≤ m.v 158 → m.v 158 ≤ m.v 166 → False := by
  intro p3549 p860
  have n964 : ¬ m.v 167 ≤ m.v 166 := (fun tmp => c107103 m tmp)
  exact neg_trans p3549 p860 n964

theorem c113514 (m : Model) : m.v 175 ≤ m.v 20 → ¬ m.v 167 ≤ m.v 20 → False := by
  intro p2240 n337
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p946 p2240 n337

theorem c113515 (m : Model) : ¬ m.v 167 ≤ m.v 21 → m.v 175 ≤ m.v 21 → False := by
  intro n2252 p369
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p946 p369 n2252

theorem c113517 (m : Model) : ¬ m.v 167 ≤ m.v 23 → m.v 175 ≤ m.v 23 → False := by
  intro n335 p367
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p946 p367 n335

theorem c113520 (m : Model) : m.v 175 ≤ m.v 39 → ¬ m.v 167 ≤ m.v 39 → False := by
  intro p1775 n333
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p946 p1775 n333

theorem c113521 (m : Model) : ¬ m.v 167 ≤ m.v 47 → m.v 175 ≤ m.v 47 → False := by
  intro n1788 p365
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p946 p365 n1788

theorem c113533 (m : Model) : ¬ m.v 167 ≤ m.v 156 → m.v 175 ≤ m.v 156 → False := by
  intro n875 p3500
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p946 p3500 n875

theorem c113537 (m : Model) : m.v 175 ≤ m.v 229 → ¬ m.v 167 ≤ m.v 229 → False := by
  intro p3191 n3265
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p946 p3191 n3265

theorem c113538 (m : Model) : m.v 175 ≤ m.v 231 → ¬ m.v 167 ≤ m.v 231 → False := by
  intro p3119 n868
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p946 p3119 n868

theorem c113540 (m : Model) : m.v 175 ≤ m.v 302 → ¬ m.v 167 ≤ m.v 302 → False := by
  intro p3415 n3452
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p946 p3415 n3452

theorem c113544 (m : Model) : m.v 183 ≤ m.v 20 → ¬ m.v 167 ≤ m.v 20 → False := by
  intro p2277 n337
  have p961 : m.v 167 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107168 m tmp)
  exact neg_trans p961 p2277 n337

theorem c113550 (m : Model) : m.v 183 ≤ m.v 39 → ¬ m.v 167 ≤ m.v 39 → False := by
  intro p1812 n333
  have p961 : m.v 167 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107168 m tmp)
  exact neg_trans p961 p1812 n333

theorem c113552 (m : Model) : m.v 183 ≤ m.v 55 → ¬ m.v 167 ≤ m.v 55 → False := by
  intro p381 n1825
  have p961 : m.v 167 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107168 m tmp)
  exact neg_trans p961 p381 n1825

theorem c113563 (m : Model) : m.v 183 ≤ m.v 156 → ¬ m.v 167 ≤ m.v 156 → False := by
  intro p3537 n875
  have p961 : m.v 167 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107168 m tmp)
  exact neg_trans p961 p3537 n875

theorem c113603 (m : Model) : m.v 303 ≤ m.v 20 → ¬ m.v 167 ≤ m.v 20 → False := by
  intro p1909 n337
  have p942 : m.v 167 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107107 m tmp)
  exact neg_trans p942 p1909 n337

theorem c113605 (m : Model) : m.v 303 ≤ m.v 23 → ¬ m.v 167 ≤ m.v 23 → False := by
  intro p1763 n335
  have p942 : m.v 167 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107107 m tmp)
  exact neg_trans p942 p1763 n335

theorem c113624 (m : Model) : m.v 311 ≤ m.v 20 → ¬ m.v 167 ≤ m.v 20 → False := by
  intro p1946 n337
  have p957 : m.v 167 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107165 m tmp)
  exact neg_trans p957 p1946 n337

theorem c113626 (m : Model) : m.v 311 ≤ m.v 23 → ¬ m.v 167 ≤ m.v 23 → False := by
  intro p1800 n335
  have p957 : m.v 167 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107165 m tmp)
  exact neg_trans p957 p1800 n335

theorem c113656 (m : Model) : ¬ m.v 174 ≤ m.v 47 → m.v 174 ≤ m.v 46 → False := by
  intro n1973 p349
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  exact neg_trans p349 p546 n1973

theorem c113685 (m : Model) : ¬ m.v 174 ≤ m.v 19 → m.v 175 ≤ m.v 19 → False := by
  intro n2092 p2129
  have p980 : m.v 174 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107199 m tmp)
  exact neg_trans p980 p2129 n2092

theorem c113686 (m : Model) : ¬ m.v 174 ≤ m.v 20 → m.v 175 ≤ m.v 20 → False := by
  intro n2203 p2240
  have p980 : m.v 174 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107199 m tmp)
  exact neg_trans p980 p2240 n2203

theorem c113694 (m : Model) : m.v 175 ≤ m.v 55 → ¬ m.v 174 ≤ m.v 55 → False := by
  intro p1899 n1936
  have p980 : m.v 174 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107199 m tmp)
  exact neg_trans p980 p1899 n1936

theorem c113712 (m : Model) : m.v 175 ≤ m.v 302 → ¬ m.v 174 ≤ m.v 302 → False := by
  intro p3415 n925
  have p980 : m.v 174 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107199 m tmp)
  exact neg_trans p980 p3415 n925

theorem c113727 (m : Model) : m.v 183 ≤ m.v 85 → ¬ m.v 174 ≤ m.v 85 → False := by
  intro p3054 n651
  have p978 : m.v 174 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107198 m tmp)
  exact neg_trans p978 p3054 n651

theorem c113728 (m : Model) : m.v 183 ≤ m.v 86 → ¬ m.v 174 ≤ m.v 86 → False := by
  intro p679 n649
  have p978 : m.v 174 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107198 m tmp)
  exact neg_trans p978 p679 n649

theorem c113732 (m : Model) : m.v 183 ≤ m.v 110 → ¬ m.v 174 ≤ m.v 110 → False := by
  intro p2663 n647
  have p978 : m.v 174 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107198 m tmp)
  exact neg_trans p978 p2663 n647

theorem c113736 (m : Model) : m.v 183 ≤ m.v 157 → ¬ m.v 174 ≤ m.v 157 → False := by
  intro p3574 n889
  have p978 : m.v 174 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107198 m tmp)
  exact neg_trans p978 p3574 n889

theorem c113737 (m : Model) : m.v 183 ≤ m.v 230 → ¬ m.v 174 ≤ m.v 230 → False := by
  intro p3193 n3117
  have p978 : m.v 174 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107198 m tmp)
  exact neg_trans p978 p3193 n3117

theorem c113740 (m : Model) : m.v 183 ≤ m.v 302 → ¬ m.v 174 ≤ m.v 302 → False := by
  intro p3378 n925
  have p978 : m.v 174 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107198 m tmp)
  exact neg_trans p978 p3378 n925

theorem c113744 (m : Model) : m.v 247 ≤ m.v 22 → ¬ m.v 174 ≤ m.v 22 → False := by
  intro p1726 n351
  have p3254 : m.v 174 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107260 m tmp)
  exact neg_trans p3254 p1726 n351

theorem c113753 (m : Model) : m.v 247 ≤ m.v 86 → ¬ m.v 174 ≤ m.v 86 → False := by
  intro p2466 n649
  have p3254 : m.v 174 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107260 m tmp)
  exact neg_trans p3254 p2466 n649

theorem c113758 (m : Model) : m.v 247 ≤ m.v 110 → ¬ m.v 174 ≤ m.v 110 → False := by
  intro p2885 n647
  have p3254 : m.v 174 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107260 m tmp)
  exact neg_trans p3254 p2885 n647

theorem c113762 (m : Model) : m.v 247 ≤ m.v 157 → ¬ m.v 174 ≤ m.v 157 → False := by
  intro p3426 n889
  have p3254 : m.v 174 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107260 m tmp)
  exact neg_trans p3254 p3426 n889

theorem c113766 (m : Model) : m.v 303 ≤ m.v 21 → ¬ m.v 174 ≤ m.v 21 → False := by
  intro p1835 n353
  have p3402 : m.v 174 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107209 m tmp)
  exact neg_trans p3402 p1835 n353

theorem c113774 (m : Model) : m.v 303 ≤ m.v 85 → ¬ m.v 174 ≤ m.v 85 → False := by
  intro p2575 n651
  have p3402 : m.v 174 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107209 m tmp)
  exact neg_trans p3402 p2575 n651

theorem c113778 (m : Model) : m.v 303 ≤ m.v 156 → ¬ m.v 174 ≤ m.v 156 → False := by
  intro p3241 n3463
  have p3402 : m.v 174 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107209 m tmp)
  exact neg_trans p3402 p3241 n3463

theorem c113783 (m : Model) : m.v 311 ≤ m.v 22 → ¬ m.v 174 ≤ m.v 22 → False := by
  intro p1837 n351
  have p3365 : m.v 174 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107202 m tmp)
  exact neg_trans p3365 p1837 n351

theorem c113800 (m : Model) : m.v 375 ≤ m.v 85 → ¬ m.v 174 ≤ m.v 85 → False := by
  intro p2688 n651
  have p974 : m.v 174 ≤ m.v 375 := Classical.byContradiction (fun tmp => c107196 m tmp)
  exact neg_trans p974 p2688 n651

theorem c113823 (m : Model) : ¬ m.v 175 ≤ m.v 13 → m.v 175 ≤ m.v 21 → False := by
  intro n1206 p369
  have p44 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => c107373 m tmp)
  exact neg_trans p369 p44 n1206

theorem c113827 (m : Model) : m.v 21 ≤ m.v 167 → m.v 175 ≤ m.v 21 → False := by
  intro p2251 p369
  have n945 : ¬ m.v 175 ≤ m.v 167 := (fun tmp => c107052 m tmp)
  exact neg_trans p369 p2251 n945

theorem c113845 (m : Model) : m.v 37 ≤ m.v 166 → m.v 175 ≤ m.v 37 → False := by
  intro p1883 p1847
  have n3623 : ¬ m.v 175 ≤ m.v 166 := (fun tmp => c107171 m tmp)
  exact neg_trans p1847 p1883 n3623

theorem c113852 (m : Model) : m.v 175 ≤ m.v 46 → ¬ m.v 175 ≤ m.v 47 → False := by
  intro p1960 n365
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  exact neg_trans p1960 p546 n365

theorem c113857 (m : Model) : ¬ m.v 175 ≤ m.v 55 → m.v 175 ≤ m.v 47 → False := by
  intro n1899 p365
  have p542 : m.v 47 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107142 m tmp)
  exact neg_trans p365 p542 n1899

theorem c113897 (m : Model) : m.v 175 ≤ m.v 101 → ¬ m.v 175 ≤ m.v 111 → False := by
  intro p2587 n661
  have p804 : m.v 101 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107073 m tmp)
  exact neg_trans p2587 p804 n661

theorem c113921 (m : Model) : m.v 175 ≤ m.v 156 → m.v 156 ≤ m.v 166 → False := by
  intro p3500 p862
  have n3623 : ¬ m.v 175 ≤ m.v 166 := (fun tmp => c107171 m tmp)
  exact neg_trans p3500 p862 n3623

theorem c113927 (m : Model) : m.v 175 ≤ m.v 157 → ¬ m.v 175 ≤ m.v 21 → False := by
  intro p903 n369
  have p257 : m.v 157 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107315 m tmp)
  exact neg_trans p903 p257 n369

theorem c113933 (m : Model) : m.v 175 ≤ m.v 158 → ¬ m.v 175 ≤ m.v 159 → False := by
  intro p3586 n901
  have p920 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107256 m tmp)
  exact neg_trans p3586 p920 n901

theorem c113946 (m : Model) : m.v 183 ≤ m.v 21 → ¬ m.v 175 ≤ m.v 21 → False := by
  intro p2314 n369
  have p976 : m.v 175 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107197 m tmp)
  exact neg_trans p976 p2314 n369

theorem c113952 (m : Model) : m.v 183 ≤ m.v 47 → ¬ m.v 175 ≤ m.v 47 → False := by
  intro p1886 n365
  have p976 : m.v 175 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107197 m tmp)
  exact neg_trans p976 p1886 n365

theorem c113953 (m : Model) : m.v 183 ≤ m.v 55 → ¬ m.v 175 ≤ m.v 55 → False := by
  intro p381 n1899
  have p976 : m.v 175 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107197 m tmp)
  exact neg_trans p976 p381 n1899

theorem c113956 (m : Model) : m.v 183 ≤ m.v 85 → ¬ m.v 175 ≤ m.v 85 → False := by
  intro p3054 n665
  have p976 : m.v 175 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107197 m tmp)
  exact neg_trans p976 p3054 n665

theorem c113960 (m : Model) : m.v 183 ≤ m.v 103 → ¬ m.v 175 ≤ m.v 103 → False := by
  intro p2552 n2515
  have p976 : m.v 175 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107197 m tmp)
  exact neg_trans p976 p2552 n2515

theorem c113962 (m : Model) : m.v 183 ≤ m.v 111 → ¬ m.v 175 ≤ m.v 111 → False := by
  intro p2626 n661
  have p976 : m.v 175 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107197 m tmp)
  exact neg_trans p976 p2626 n661

theorem c113964 (m : Model) : m.v 183 ≤ m.v 156 → ¬ m.v 175 ≤ m.v 156 → False := by
  intro p3537 n3500
  have p976 : m.v 175 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107197 m tmp)
  exact neg_trans p976 p3537 n3500

theorem c113965 (m : Model) : m.v 183 ≤ m.v 157 → ¬ m.v 175 ≤ m.v 157 → False := by
  intro p3574 n903
  have p976 : m.v 175 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107197 m tmp)
  exact neg_trans p976 p3574 n903

theorem c113971 (m : Model) : m.v 175 ≤ m.v 229 → m.v 229 ≤ m.v 166 → False := by
  intro p3191 p3229
  have n3623 : ¬ m.v 175 ≤ m.v 166 := (fun tmp => c107171 m tmp)
  exact neg_trans p3191 p3229 n3623

theorem c113973 (m : Model) : m.v 175 ≤ m.v 229 → m.v 229 ≤ m.v 174 → False := by
  intro p3191 p3155
  have n979 : ¬ m.v 175 ≤ m.v 174 := (fun tmp => c107158 m tmp)
  exact neg_trans p3191 p3155 n979

theorem c113976 (m : Model) : m.v 175 ≤ m.v 231 → m.v 231 ≤ m.v 167 → False := by
  intro p3119 p867
  have n945 : ¬ m.v 175 ≤ m.v 167 := (fun tmp => c107052 m tmp)
  exact neg_trans p3119 p867 n945

theorem c113986 (m : Model) : m.v 247 ≤ m.v 23 → ¬ m.v 175 ≤ m.v 23 → False := by
  intro p1689 n367
  have p3217 : m.v 175 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107259 m tmp)
  exact neg_trans p3217 p1689 n367

theorem c113991 (m : Model) : m.v 247 ≤ m.v 47 → ¬ m.v 175 ≤ m.v 47 → False := by
  intro p2108 n365
  have p3217 : m.v 175 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107259 m tmp)
  exact neg_trans p3217 p2108 n365

theorem c113995 (m : Model) : m.v 247 ≤ m.v 87 → ¬ m.v 175 ≤ m.v 87 → False := by
  intro p2429 n663
  have p3217 : m.v 175 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107259 m tmp)
  exact neg_trans p3217 p2429 n663

theorem c113998 (m : Model) : m.v 247 ≤ m.v 103 → ¬ m.v 175 ≤ m.v 103 → False := by
  intro p2774 n2515
  have p3217 : m.v 175 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107259 m tmp)
  exact neg_trans p3217 p2774 n2515

theorem c114000 (m : Model) : m.v 247 ≤ m.v 111 → ¬ m.v 175 ≤ m.v 111 → False := by
  intro p2848 n661
  have p3217 : m.v 175 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107259 m tmp)
  exact neg_trans p3217 p2848 n661

theorem c114002 (m : Model) : m.v 247 ≤ m.v 156 → ¬ m.v 175 ≤ m.v 156 → False := by
  intro p3389 n3500
  have p3217 : m.v 175 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107259 m tmp)
  exact neg_trans p3217 p3389 n3500

theorem c114007 (m : Model) : m.v 175 ≤ m.v 302 → m.v 302 ≤ m.v 167 → False := by
  intro p3415 p3453
  have n945 : ¬ m.v 175 ≤ m.v 167 := (fun tmp => c107052 m tmp)
  exact neg_trans p3415 p3453 n945

theorem c114012 (m : Model) : m.v 303 ≤ m.v 21 → ¬ m.v 175 ≤ m.v 21 → False := by
  intro p1835 n369
  have p940 : m.v 175 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107104 m tmp)
  exact neg_trans p940 p1835 n369

theorem c114013 (m : Model) : m.v 303 ≤ m.v 23 → ¬ m.v 175 ≤ m.v 23 → False := by
  intro p1763 n367
  have p940 : m.v 175 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107104 m tmp)
  exact neg_trans p940 p1763 n367

theorem c114032 (m : Model) : m.v 311 ≤ m.v 23 → ¬ m.v 175 ≤ m.v 23 → False := by
  intro p1800 n367
  have p3328 : m.v 175 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107173 m tmp)
  exact neg_trans p3328 p1800 n367

theorem c114035 (m : Model) : m.v 311 ≤ m.v 84 → ¬ m.v 175 ≤ m.v 84 → False := by
  intro p2686 n2980
  have p3328 : m.v 175 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107173 m tmp)
  exact neg_trans p3328 p2686 n2980

theorem c114037 (m : Model) : m.v 311 ≤ m.v 87 → ¬ m.v 175 ≤ m.v 87 → False := by
  intro p2540 n663
  have p3328 : m.v 175 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107173 m tmp)
  exact neg_trans p3328 p2540 n663

theorem c114039 (m : Model) : m.v 311 ≤ m.v 156 → ¬ m.v 175 ≤ m.v 156 → False := by
  intro p3278 n3500
  have p3328 : m.v 175 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107173 m tmp)
  exact neg_trans p3328 p3278 n3500

theorem c114042 (m : Model) : m.v 375 ≤ m.v 21 → ¬ m.v 175 ≤ m.v 21 → False := by
  intro p1948 n369
  have p972 : m.v 175 ≤ m.v 375 := Classical.byContradiction (fun tmp => c107174 m tmp)
  exact neg_trans p972 p1948 n369

theorem c114044 (m : Model) : m.v 375 ≤ m.v 23 → ¬ m.v 175 ≤ m.v 23 → False := by
  intro p1874 n367
  have p972 : m.v 175 ≤ m.v 375 := Classical.byContradiction (fun tmp => c107174 m tmp)
  exact neg_trans p972 p1874 n367

theorem c114112 (m : Model) : m.v 183 ≤ m.v 38 → ¬ m.v 183 ≤ m.v 39 → False := by
  intro p1849 n1812
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p1849 p531 n1812

theorem c114119 (m : Model) : m.v 183 ≤ m.v 39 → ¬ m.v 183 ≤ m.v 55 → False := by
  intro p1812 n381
  have p527 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107085 m tmp)
  exact neg_trans p1812 p527 n381

theorem c114126 (m : Model) : m.v 183 ≤ m.v 46 → ¬ m.v 183 ≤ m.v 55 → False := by
  intro p1923 n381
  have p544 : m.v 46 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107143 m tmp)
  exact neg_trans p1923 p544 n381

theorem c114133 (m : Model) : m.v 183 ≤ m.v 47 → ¬ m.v 183 ≤ m.v 55 → False := by
  intro p1886 n381
  have p542 : m.v 47 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107142 m tmp)
  exact neg_trans p1886 p542 n381

theorem c114217 (m : Model) : m.v 183 ≤ m.v 111 → ¬ m.v 183 ≤ m.v 119 → False := by
  intro p2626 n675
  have p832 : m.v 111 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107161 m tmp)
  exact neg_trans p2626 p832 n675

theorem c114222 (m : Model) : m.v 183 ≤ m.v 111 → m.v 111 ≤ m.v 175 → False := by
  intro p2626 p662
  have n975 : ¬ m.v 183 ≤ m.v 175 := (fun tmp => c107156 m tmp)
  exact neg_trans p2626 p662 n975

theorem c114232 (m : Model) : m.v 183 ≤ m.v 156 → m.v 156 ≤ m.v 165 → False := by
  intro p3537 p848
  have n3611 : ¬ m.v 183 ≤ m.v 165 := (fun tmp => c107055 m tmp)
  exact neg_trans p3537 p848 n3611

theorem c114252 (m : Model) : m.v 183 ≤ m.v 230 → m.v 230 ≤ m.v 174 → False := by
  intro p3193 p3118
  have n977 : ¬ m.v 183 ≤ m.v 174 := (fun tmp => c107157 m tmp)
  exact neg_trans p3193 p3118 n977

theorem c114260 (m : Model) : m.v 183 ≤ m.v 231 → m.v 231 ≤ m.v 175 → False := by
  intro p3156 p3120
  have n975 : ¬ m.v 183 ≤ m.v 175 := (fun tmp => c107156 m tmp)
  exact neg_trans p3156 p3120 n975

theorem c114277 (m : Model) : m.v 247 ≤ m.v 22 → ¬ m.v 183 ≤ m.v 22 → False := by
  intro p1726 n385
  have p910 : m.v 183 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107243 m tmp)
  exact neg_trans p910 p1726 n385

theorem c114278 (m : Model) : m.v 247 ≤ m.v 23 → ¬ m.v 183 ≤ m.v 23 → False := by
  intro p1689 n383
  have p910 : m.v 183 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107243 m tmp)
  exact neg_trans p910 p1689 n383

theorem c114287 (m : Model) : m.v 247 ≤ m.v 86 → ¬ m.v 183 ≤ m.v 86 → False := by
  intro p2466 n679
  have p910 : m.v 183 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107243 m tmp)
  exact neg_trans p910 p2466 n679

theorem c114288 (m : Model) : m.v 247 ≤ m.v 87 → ¬ m.v 183 ≤ m.v 87 → False := by
  intro p2429 n677
  have p910 : m.v 183 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107243 m tmp)
  exact neg_trans p910 p2429 n677

theorem c114298 (m : Model) : m.v 247 ≤ m.v 302 → ¬ m.v 183 ≤ m.v 302 → False := by
  intro p3526 n3378
  have p910 : m.v 183 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107243 m tmp)
  exact neg_trans p910 p3526 n3378

theorem c114303 (m : Model) : m.v 183 ≤ m.v 302 → m.v 302 ≤ m.v 167 → False := by
  intro p3378 p3453
  have n960 : ¬ m.v 183 ≤ m.v 167 := (fun tmp => c107101 m tmp)
  exact neg_trans p3378 p3453 n960

theorem c114305 (m : Model) : m.v 183 ≤ m.v 302 → m.v 302 ≤ m.v 175 → False := by
  intro p3378 p3416
  have n975 : ¬ m.v 183 ≤ m.v 175 := (fun tmp => c107156 m tmp)
  exact neg_trans p3378 p3416 n975

theorem c114310 (m : Model) : m.v 311 ≤ m.v 22 → ¬ m.v 183 ≤ m.v 22 → False := by
  intro p1837 n385
  have p955 : m.v 183 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107164 m tmp)
  exact neg_trans p955 p1837 n385

theorem c114311 (m : Model) : m.v 311 ≤ m.v 23 → ¬ m.v 183 ≤ m.v 23 → False := by
  intro p1800 n383
  have p955 : m.v 183 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107164 m tmp)
  exact neg_trans p955 p1800 n383

theorem c114315 (m : Model) : m.v 311 ≤ m.v 86 → ¬ m.v 183 ≤ m.v 86 → False := by
  intro p2577 n679
  have p955 : m.v 183 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107164 m tmp)
  exact neg_trans p955 p2577 n679

theorem c114316 (m : Model) : m.v 311 ≤ m.v 87 → ¬ m.v 183 ≤ m.v 87 → False := by
  intro p2540 n677
  have p955 : m.v 183 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107164 m tmp)
  exact neg_trans p955 p2540 n677

theorem c114323 (m : Model) : m.v 375 ≤ m.v 22 → ¬ m.v 183 ≤ m.v 22 → False := by
  intro p1911 n385
  have p970 : m.v 183 ≤ m.v 375 := Classical.byContradiction (fun tmp => c107195 m tmp)
  exact neg_trans p970 p1911 n385

theorem c114324 (m : Model) : m.v 375 ≤ m.v 23 → ¬ m.v 183 ≤ m.v 23 → False := by
  intro p1874 n383
  have p970 : m.v 183 ≤ m.v 375 := Classical.byContradiction (fun tmp => c107195 m tmp)
  exact neg_trans p970 p1874 n383

theorem c114372 (m : Model) : ¬ m.v 230 ≤ m.v 39 → m.v 230 ≤ m.v 38 → False := by
  intro n2193 p411
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p411 p531 n2193

theorem c114373 (m : Model) : ¬ m.v 230 ≤ m.v 55 → m.v 230 ≤ m.v 38 → False := by
  intro n2084 p411
  have p529 : m.v 38 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107086 m tmp)
  exact neg_trans p411 p529 n2084

theorem c114374 (m : Model) : ¬ m.v 230 ≤ m.v 55 → m.v 230 ≤ m.v 39 → False := by
  intro n2084 p2193
  have p527 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107085 m tmp)
  exact neg_trans p2193 p527 n2084

theorem c114381 (m : Model) : ¬ m.v 230 ≤ m.v 103 → m.v 230 ≤ m.v 102 → False := by
  intro n2933 p705
  have p821 : m.v 102 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107123 m tmp)
  exact neg_trans p705 p821 n2933

theorem c114382 (m : Model) : ¬ m.v 230 ≤ m.v 119 → m.v 230 ≤ m.v 102 → False := by
  intro n2824 p705
  have p819 : m.v 102 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107122 m tmp)
  exact neg_trans p705 p819 n2824

theorem c114390 (m : Model) : ¬ m.v 230 ≤ m.v 183 → m.v 230 ≤ m.v 159 → False := by
  intro n3194 p3414
  have p916 : m.v 159 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107254 m tmp)
  exact neg_trans p3414 p916 n3194

theorem c114393 (m : Model) : ¬ m.v 230 ≤ m.v 167 → m.v 230 ≤ m.v 166 → False := by
  intro n3303 p853
  have p965 : m.v 166 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107170 m tmp)
  exact neg_trans p853 p965 n3303

theorem c114395 (m : Model) : ¬ m.v 230 ≤ m.v 183 → m.v 230 ≤ m.v 167 → False := by
  intro n3194 p3303
  have p961 : m.v 167 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107168 m tmp)
  exact neg_trans p3303 p961 n3194

theorem c114396 (m : Model) : ¬ m.v 230 ≤ m.v 183 → m.v 230 ≤ m.v 174 → False := by
  intro n3194 p3118
  have p978 : m.v 174 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107198 m tmp)
  exact neg_trans p3118 p978 n3194

theorem c114399 (m : Model) : m.v 231 ≤ m.v 38 → ¬ m.v 231 ≤ m.v 39 → False := by
  intro p2180 n426
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p2180 p531 n426

theorem c114401 (m : Model) : ¬ m.v 231 ≤ m.v 55 → m.v 231 ≤ m.v 39 → False := by
  intro n2047 p426
  have p527 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107085 m tmp)
  exact neg_trans p426 p527 n2047

theorem c114406 (m : Model) : ¬ m.v 231 ≤ m.v 103 → m.v 231 ≤ m.v 101 → False := by
  intro n720 p2883
  have p806 : m.v 101 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107074 m tmp)
  exact neg_trans p2883 p806 n720

theorem c114409 (m : Model) : m.v 231 ≤ m.v 102 → ¬ m.v 231 ≤ m.v 103 → False := by
  intro p2920 n720
  have p821 : m.v 102 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107123 m tmp)
  exact neg_trans p2920 p821 n720

theorem c114414 (m : Model) : ¬ m.v 231 ≤ m.v 119 → m.v 231 ≤ m.v 111 → False := by
  intro n2787 p2750
  have p832 : m.v 111 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107161 m tmp)
  exact neg_trans p2750 p832 n2787

theorem c114417 (m : Model) : m.v 231 ≤ m.v 157 → ¬ m.v 231 ≤ m.v 29 → False := by
  intro p3364 n2254
  have p255 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107314 m tmp)
  exact neg_trans p3364 p255 n2254

theorem c114421 (m : Model) : m.v 231 ≤ m.v 165 → ¬ m.v 231 ≤ m.v 167 → False := by
  intro p3253 n867
  have p950 : m.v 165 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107114 m tmp)
  exact neg_trans p3253 p950 n867

theorem c114424 (m : Model) : m.v 231 ≤ m.v 166 → ¬ m.v 231 ≤ m.v 167 → False := by
  intro p3290 n867
  have p965 : m.v 166 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107170 m tmp)
  exact neg_trans p3290 p965 n867

theorem c114429 (m : Model) : ¬ m.v 231 ≤ m.v 183 → m.v 231 ≤ m.v 175 → False := by
  intro n3157 p3120
  have p976 : m.v 175 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107197 m tmp)
  exact neg_trans p3120 p976 n3157

theorem c114434 (m : Model) : ¬ m.v 238 ≤ m.v 11 → m.v 238 ≤ m.v 29 → False := by
  intro n1500 p446
  have p108 : m.v 29 ≤ m.v 11 := Classical.byContradiction (fun tmp => c107339 m tmp)
  exact neg_trans p446 p108 n1500

theorem c114435 (m : Model) : ¬ m.v 238 ≤ m.v 13 → m.v 238 ≤ m.v 29 → False := by
  intro n1317 p446
  have p106 : m.v 29 ≤ m.v 13 := Classical.byContradiction (fun tmp => c107351 m tmp)
  exact neg_trans p446 p106 n1317

theorem c114436 (m : Model) : ¬ m.v 238 ≤ m.v 19 → m.v 238 ≤ m.v 29 → False := by
  intro n1870 p446
  have p263 : m.v 29 ≤ m.v 19 := Classical.byContradiction (fun tmp => c107320 m tmp)
  exact neg_trans p446 p263 n1870

theorem c114437 (m : Model) : ¬ m.v 238 ≤ m.v 21 → m.v 238 ≤ m.v 29 → False := by
  intro n1687 p446
  have p261 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c107319 m tmp)
  exact neg_trans p446 p261 n1687

theorem c114441 (m : Model) : ¬ m.v 238 ≤ m.v 55 → m.v 238 ≤ m.v 47 → False := by
  intro n2158 p2195
  have p542 : m.v 47 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107142 m tmp)
  exact neg_trans p2195 p542 n2158

theorem c114464 (m : Model) : ¬ m.v 238 ≤ m.v 183 → m.v 238 ≤ m.v 158 → False := by
  intro n3268 p883
  have p918 : m.v 158 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107255 m tmp)
  exact neg_trans p883 p918 n3268

theorem c114465 (m : Model) : ¬ m.v 238 ≤ m.v 183 → m.v 238 ≤ m.v 159 → False := by
  intro n3268 p3451
  have p916 : m.v 159 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107254 m tmp)
  exact neg_trans p3451 p916 n3268

theorem c114472 (m : Model) : ¬ m.v 238 ≤ m.v 183 → m.v 238 ≤ m.v 175 → False := by
  intro n3268 p3305
  have p976 : m.v 175 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107197 m tmp)
  exact neg_trans p3305 p976 n3268

theorem c114482 (m : Model) : m.v 239 ≤ m.v 46 → ¬ m.v 239 ≤ m.v 47 → False := by
  intro p2182 n458
  have p546 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107144 m tmp)
  exact neg_trans p2182 p546 n458

theorem c114495 (m : Model) : m.v 239 ≤ m.v 101 → ¬ m.v 239 ≤ m.v 111 → False := by
  intro p2809 n750
  have p804 : m.v 101 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107073 m tmp)
  exact neg_trans p2809 p804 n750

theorem c114497 (m : Model) : m.v 239 ≤ m.v 103 → ¬ m.v 239 ≤ m.v 111 → False := by
  intro p2737 n750
  have p802 : m.v 103 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107072 m tmp)
  exact neg_trans p2737 p802 n750

theorem c114499 (m : Model) : m.v 239 ≤ m.v 110 → ¬ m.v 239 ≤ m.v 111 → False := by
  intro p2922 n750
  have p836 : m.v 110 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107163 m tmp)
  exact neg_trans p2922 p836 n750

theorem c114506 (m : Model) : ¬ m.v 239 ≤ m.v 29 → m.v 239 ≤ m.v 157 → False := by
  intro n462 p899
  have p255 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107314 m tmp)
  exact neg_trans p899 p255 n462

theorem c114507 (m : Model) : m.v 239 ≤ m.v 158 → ¬ m.v 239 ≤ m.v 159 → False := by
  intro p3438 n897
  have p920 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107256 m tmp)
  exact neg_trans p3438 p920 n897

theorem c114511 (m : Model) : m.v 239 ≤ m.v 165 → ¬ m.v 239 ≤ m.v 175 → False := by
  intro p3179 n895
  have p948 : m.v 165 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107113 m tmp)
  exact neg_trans p3179 p948 n895

theorem c114513 (m : Model) : m.v 239 ≤ m.v 167 → ¬ m.v 239 ≤ m.v 175 → False := by
  intro p3107 n895
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p3107 p946 n895

theorem c114515 (m : Model) : m.v 239 ≤ m.v 174 → ¬ m.v 239 ≤ m.v 175 → False := by
  intro p3292 n895
  have p980 : m.v 174 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107199 m tmp)
  exact neg_trans p3292 p980 n895

theorem c114569 (m : Model) : m.v 247 ≤ m.v 38 → ¬ m.v 247 ≤ m.v 39 → False := by
  intro p2071 n2034
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p2071 p531 n2034

theorem c114570 (m : Model) : m.v 247 ≤ m.v 38 → ¬ m.v 247 ≤ m.v 55 → False := by
  intro p2071 n474
  have p529 : m.v 38 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107086 m tmp)
  exact neg_trans p2071 p529 n474

theorem c114576 (m : Model) : m.v 247 ≤ m.v 39 → ¬ m.v 247 ≤ m.v 55 → False := by
  intro p2034 n474
  have p527 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107085 m tmp)
  exact neg_trans p2034 p527 n474

theorem c114583 (m : Model) : m.v 247 ≤ m.v 46 → ¬ m.v 247 ≤ m.v 55 → False := by
  intro p2145 n474
  have p544 : m.v 46 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107143 m tmp)
  exact neg_trans p2145 p544 n474

theorem c114590 (m : Model) : m.v 247 ≤ m.v 47 → ¬ m.v 247 ≤ m.v 55 → False := by
  intro p2108 n474
  have p542 : m.v 47 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107142 m tmp)
  exact neg_trans p2108 p542 n474

theorem c114631 (m : Model) : m.v 247 ≤ m.v 93 → ¬ m.v 247 ≤ m.v 29 → False := by
  intro p3056 n2316
  have p100 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107345 m tmp)
  exact neg_trans p3056 p100 n2316

theorem c114646 (m : Model) : m.v 247 ≤ m.v 102 → ¬ m.v 247 ≤ m.v 103 → False := by
  intro p2811 n2774
  have p821 : m.v 102 ≤ m.v 103 := Classical.byContradiction (fun tmp => c107123 m tmp)
  exact neg_trans p2811 p821 n2774

theorem c114647 (m : Model) : m.v 247 ≤ m.v 102 → ¬ m.v 247 ≤ m.v 111 → False := by
  intro p2811 n2848
  have p3620 : m.v 102 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107137 m tmp)
  exact neg_trans p2811 p3620 n2848

theorem c114648 (m : Model) : m.v 247 ≤ m.v 102 → ¬ m.v 247 ≤ m.v 119 → False := by
  intro p2811 n765
  have p819 : m.v 102 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107122 m tmp)
  exact neg_trans p2811 p819 n765

theorem c114656 (m : Model) : m.v 247 ≤ m.v 103 → ¬ m.v 247 ≤ m.v 119 → False := by
  intro p2774 n765
  have p817 : m.v 103 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107121 m tmp)
  exact neg_trans p2774 p817 n765

theorem c114663 (m : Model) : m.v 247 ≤ m.v 110 → ¬ m.v 247 ≤ m.v 111 → False := by
  intro p2885 n2848
  have p836 : m.v 110 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107163 m tmp)
  exact neg_trans p2885 p836 n2848

theorem c114664 (m : Model) : m.v 247 ≤ m.v 110 → ¬ m.v 247 ≤ m.v 119 → False := by
  intro p2885 n765
  have p834 : m.v 110 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107162 m tmp)
  exact neg_trans p2885 p834 n765

theorem c114671 (m : Model) : m.v 247 ≤ m.v 111 → ¬ m.v 247 ≤ m.v 119 → False := by
  intro p2848 n765
  have p832 : m.v 111 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107161 m tmp)
  exact neg_trans p2848 p832 n765

theorem c114675 (m : Model) : m.v 247 ≤ m.v 111 → m.v 111 ≤ m.v 175 → False := by
  intro p2848 p662
  have n3218 : ¬ m.v 247 ≤ m.v 175 := (fun tmp => c107246 m tmp)
  exact neg_trans p2848 p662 n3218

theorem c114694 (m : Model) : m.v 247 ≤ m.v 157 → ¬ m.v 247 ≤ m.v 29 → False := by
  intro p3426 n2316
  have p255 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107314 m tmp)
  exact neg_trans p3426 p255 n2316

theorem c114704 (m : Model) : m.v 247 ≤ m.v 302 → m.v 302 ≤ m.v 167 → False := by
  intro p3526 p3453
  have n3144 : ¬ m.v 247 ≤ m.v 167 := (fun tmp => c107244 m tmp)
  exact neg_trans p3526 p3453 n3144

theorem c114709 (m : Model) : m.v 247 ≤ m.v 303 → m.v 303 ≤ m.v 183 → False := by
  intro p3489 p3342
  have n909 : ¬ m.v 247 ≤ m.v 183 := (fun tmp => c107237 m tmp)
  exact neg_trans p3489 p3342 n909

theorem c114715 (m : Model) : ¬ m.v 302 ≤ m.v 55 → m.v 302 ≤ m.v 39 → False := by
  intro n2269 p2343
  have p527 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107085 m tmp)
  exact neg_trans p2343 p527 n2269

theorem c114718 (m : Model) : ¬ m.v 302 ≤ m.v 55 → m.v 302 ≤ m.v 47 → False := by
  intro n2269 p2306
  have p542 : m.v 47 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107142 m tmp)
  exact neg_trans p2306 p542 n2269

theorem c114730 (m : Model) : m.v 302 ≤ m.v 103 → ¬ m.v 302 ≤ m.v 111 → False := by
  intro p3083 n3046
  have p802 : m.v 103 ≤ m.v 111 := Classical.byContradiction (fun tmp => c107072 m tmp)
  exact neg_trans p3083 p802 n3046

theorem c114731 (m : Model) : ¬ m.v 302 ≤ m.v 119 → m.v 302 ≤ m.v 103 → False := by
  intro n3009 p3083
  have p817 : m.v 103 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107121 m tmp)
  exact neg_trans p3083 p817 n3009

theorem c114734 (m : Model) : ¬ m.v 302 ≤ m.v 119 → m.v 302 ≤ m.v 111 → False := by
  intro n3009 p3046
  have p832 : m.v 111 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107161 m tmp)
  exact neg_trans p3046 p832 n3009

theorem c114747 (m : Model) : m.v 302 ≤ m.v 167 → ¬ m.v 302 ≤ m.v 175 → False := by
  intro p3453 n3416
  have p946 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107112 m tmp)
  exact neg_trans p3453 p946 n3416

theorem c114748 (m : Model) : ¬ m.v 302 ≤ m.v 183 → m.v 302 ≤ m.v 167 → False := by
  intro n3379 p3453
  have p961 : m.v 167 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107168 m tmp)
  exact neg_trans p3453 p961 n3379

theorem c114749 (m : Model) : ¬ m.v 302 ≤ m.v 247 → m.v 302 ≤ m.v 167 → False := by
  intro n3527 p3453
  have p3143 : m.v 167 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107258 m tmp)
  exact neg_trans p3453 p3143 n3527

theorem c114753 (m : Model) : ¬ m.v 302 ≤ m.v 183 → m.v 302 ≤ m.v 175 → False := by
  intro n3379 p3416
  have p976 : m.v 175 ≤ m.v 183 := Classical.byContradiction (fun tmp => c107197 m tmp)
  exact neg_trans p3416 p976 n3379

theorem c114754 (m : Model) : ¬ m.v 302 ≤ m.v 247 → m.v 302 ≤ m.v 175 → False := by
  intro n3527 p3416
  have p3217 : m.v 175 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107259 m tmp)
  exact neg_trans p3416 p3217 n3527

theorem c114755 (m : Model) : ¬ m.v 302 ≤ m.v 247 → m.v 302 ≤ m.v 183 → False := by
  intro n3527 p3379
  have p910 : m.v 183 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107243 m tmp)
  exact neg_trans p3379 p910 n3527

theorem c114815 (m : Model) : m.v 303 ≤ m.v 28 → m.v 28 ≤ m.v 167 → False := by
  intro p2131 p1733
  have n941 : ¬ m.v 303 ≤ m.v 167 := (fun tmp => c107050 m tmp)
  exact neg_trans p2131 p1733 n941

theorem c114841 (m : Model) : m.v 303 ≤ m.v 38 → ¬ m.v 303 ≤ m.v 39 → False := by
  intro p2330 n506
  have p531 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107087 m tmp)
  exact neg_trans p2330 p531 n506

theorem c114878 (m : Model) : m.v 303 ≤ m.v 55 → m.v 55 ≤ m.v 175 → False := by
  intro p2232 p1898
  have n939 : ¬ m.v 303 ≤ m.v 175 := (fun tmp => c107049 m tmp)
  exact neg_trans p2232 p1898 n939

theorem c114922 (m : Model) : ¬ m.v 303 ≤ m.v 29 → m.v 303 ≤ m.v 93 → False := by
  intro n2057 p2797
  have p100 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107345 m tmp)
  exact neg_trans p2797 p100 n2057

theorem c114954 (m : Model) : m.v 303 ≤ m.v 157 → ¬ m.v 303 ≤ m.v 29 → False := by
  intro p3167 n2057
  have p255 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c107314 m tmp)
  exact neg_trans p3167 p255 n2057

theorem c114956 (m : Model) : m.v 303 ≤ m.v 157 → m.v 157 ≤ m.v 101 → False := by
  intro p3167 p2376
  have n799 : ¬ m.v 303 ≤ m.v 101 := (fun tmp => c107032 m tmp)
  exact neg_trans p3167 p2376 n799

theorem c114973 (m : Model) : m.v 183 ≤ m.v 46 → m.v 303 ≤ m.v 183 → False := by
  intro p1923 p3342
  have n2293 : ¬ m.v 303 ≤ m.v 46 := (fun tmp => c107145 m tmp)
  exact neg_trans p3342 p1923 n2293

theorem c114978 (m : Model) : ¬ m.v 303 ≤ m.v 247 → m.v 303 ≤ m.v 183 → False := by
  intro n3490 p3342
  have p910 : m.v 183 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107243 m tmp)
  exact neg_trans p3342 p910 n3490

theorem c115002 (m : Model) : m.v 311 ≤ m.v 14 → m.v 14 ≤ m.v 55 → False := by
  intro p1467 p234
  have n520 : ¬ m.v 311 ≤ m.v 55 := (fun tmp => c107039 m tmp)
  exact neg_trans p1467 p234 n520

theorem c115115 (m : Model) : m.v 311 ≤ m.v 37 → m.v 37 ≤ m.v 38 → False := by
  intro p2318 p500
  have n524 : ¬ m.v 311 ≤ m.v 38 := (fun tmp => c107041 m tmp)
  exact neg_trans p2318 p500 n524

theorem c115368 (m : Model) : m.v 375 ≤ m.v 37 → m.v 37 ≤ m.v 38 → False := by
  intro p2281 p500
  have n2244 : ¬ m.v 375 ≤ m.v 38 := (fun tmp => c107084 m tmp)
  exact neg_trans p2281 p500 n2244


end RectangularCircumradii.Signed.GPEight
