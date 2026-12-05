import EightR38

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c108096 (m : Model) : m.v 23 ≤ m.v 37 → m.v 37 ≤ m.v 175 → m.v 165 ≤ m.v 23 → False := by
  intro p3231 p1706 p2125
  have p320 : m.v 23 ≤ m.v 175 := Classical.byContradiction (fun tmp => neg_trans p3231 p1706 tmp)
  have p261 : m.v 165 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_trans p2125 p3231 tmp)
  have p180 : m.hi 175 := Classical.byContradiction (fun tmp => c336 m tmp p320)
  have n126 : ¬ m.hi 165 := (fun tmp => c272 m tmp p261)
  have n327 : ¬ m.v 23 ≤ m.v 21 := (fun tmp => c343 m p180 tmp)
  have n268 : ¬ m.v 21 ≤ m.v 37 := (fun tmp => c279 m n126 tmp)
  have n267 : ¬ m.v 37 ≤ m.v 21 := (fun tmp => neg_trans p3231 tmp n327)
  exact neg_total n268 n267

theorem c108097 (m : Model) : m.v 167 = m.v 230 → m.v 229 ≤ m.v 47 → ¬ m.v 47 = m.v 229 → False := by
  intro p3167 p1942 n1946
  have p463 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107873 m tmp)
  have p866 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107315 m tmp)
  have p870 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107317 m tmp)
  have p878 : m.v 231 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107372 m tmp)
  have p882 : m.v 231 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107374 m tmp)
  have p459 : m.v 39 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107871 m tmp)
  have p476 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107939 m tmp)
  have p864 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107314 m tmp)
  have p891 : m.v 239 ≤ m.v 375 := Classical.byContradiction (fun tmp => c107423 m tmp)
  have p895 : m.v 239 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107427 m tmp)
  have p423 : m.v 30 ≤ m.v 31 := Classical.byContradiction (fun tmp => c107782 m tmp)
  have p472 : m.v 47 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107934 m tmp)
  have p786 : m.v 157 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107257 m tmp)
  have p788 : m.v 183 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107280 m tmp)
  have p3158 : m.v 30 ≤ m.v 23 := Classical.byContradiction (fun tmp => c107825 m tmp)
  have n3069 : ¬ m.v 159 = m.v 375 := (fun tmp => c107445 m tmp)
  have n3143 : ¬ m.v 157 = m.v 375 := (fun tmp => c107448 m tmp)
  have n3302 : ¬ m.v 158 = m.v 239 := (fun tmp => c107352 m tmp)
  have n3118 : ¬ m.v 174 = m.v 247 := (fun tmp => c107408 m tmp)
  have n3155 : ¬ m.v 174 = m.v 239 := (fun tmp => c107453 m tmp)
  have n3106 : ¬ m.v 158 = m.v 375 := (fun tmp => c107413 m tmp)
  have n3081 : ¬ m.v 175 = m.v 247 := (fun tmp => c107410 m tmp)
  have n3450 : ¬ m.v 158 = m.v 175 := (fun tmp => c107356 m tmp)
  have n3290 : ¬ m.v 157 = m.v 247 := (fun tmp => c107361 m tmp)
  have n3438 : ¬ m.v 157 = m.v 183 := (fun tmp => c107360 m tmp)
  have p820 : m.v 167 ≤ m.v 175 := Classical.byContradiction (fun tmp => c107277 m tmp)
  have n863 : ¬ m.v 303 ≤ m.v 239 := (fun tmp => c107261 m tmp)
  have n331 : ¬ m.v 183 ≤ m.v 55 := (fun tmp => c107698 m tmp)
  have n3266 : ¬ m.v 174 = m.v 303 := (fun tmp => c107452 m tmp)
  have n3475 : ¬ m.v 165 = m.v 183 := (fun tmp => c107403 m tmp)
  have n3303 : ¬ m.v 166 = m.v 303 := (fun tmp => c107354 m tmp)
  have n3291 : ¬ m.v 165 = m.v 311 := (fun tmp => c107363 m tmp)
  have n3487 : ¬ m.v 166 = m.v 175 := (fun tmp => c107406 m tmp)
  have n3254 : ¬ m.v 165 = m.v 375 := (fun tmp => c107449 m tmp)
  have n3192 : ¬ m.v 175 = m.v 311 := (fun tmp => c107455 m tmp)
  have n3229 : ¬ m.v 174 = m.v 311 := (fun tmp => c107454 m tmp)
  have n3217 : ¬ m.v 166 = m.v 375 := (fun tmp => c107446 m tmp)
  have n3180 : ¬ m.v 167 = m.v 375 := (fun tmp => c107447 m tmp)
  have n1996 : ¬ m.v 30 = m.v 375 := (fun tmp => c107887 m tmp)
  have n2008 : ¬ m.v 46 = m.v 247 := (fun tmp => c107948 m tmp)
  have n1971 : ¬ m.v 47 = m.v 247 := (fun tmp => c107945 m tmp)
  have n1959 : ¬ m.v 31 = m.v 375 := (fun tmp => c107883 m tmp)
  have n1934 : ¬ m.v 38 = m.v 247 := (fun tmp => c107947 m tmp)
  have n1922 : ¬ m.v 30 = m.v 311 := (fun tmp => c107886 m tmp)
  have n1897 : ¬ m.v 39 = m.v 247 := (fun tmp => c107944 m tmp)
  have n1885 : ¬ m.v 31 = m.v 311 := (fun tmp => c107882 m tmp)
  have n471 : ¬ m.v 55 ≤ m.v 47 := (fun tmp => c107864 m tmp)
  have p3389 : m.v 159 = m.v 165 := Classical.byContradiction (fun tmp => c108093 m tmp p1942 n1946)
  have n189 : ¬ m.v 15 ≤ m.v 47 := (fun tmp => c108054 m tmp p1942 n1946)
  have p188 : m.v 47 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n189 tmp)
  have n154 : ¬ m.hi 111 := (fun tmp => c192 m tmp p188)
  have n634 : ¬ m.v 95 ≤ m.v 92 := (fun tmp => c107610 m n154 tmp)
  have p635 : m.v 92 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n634)
  have p3239 : m.v 302 ≤ m.v 183 := Classical.byContradiction (fun tmp => c108092 m tmp p635)
  have p3387 : m.v 302 ≤ m.v 247 := Classical.byContradiction (fun tmp => neg_trans p3239 p788 tmp)
  have n3380 : ¬ m.v 37 ≤ m.v 31 := (fun tmp => c108053 m p3389 tmp p3387)
  have p3379 : m.v 31 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total tmp n3380)
  have p288 : m.hi 231 := Classical.byContradiction (fun tmp => c108059 m tmp n154)
  have p316 : m.hi 239 := Classical.byContradiction (fun tmp => c389 m p288 tmp)
  have n408 : ¬ m.v 31 ≤ m.v 29 := (fun tmp => c430 m p316 tmp)
  have p409 : m.v 29 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total tmp n408)
  have p351 : m.v 29 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_trans p409 p3379 tmp)
  have p260 : m.hi 229 := Classical.byContradiction (fun tmp => c368 m tmp p351)
  have p274 : m.hi 230 := Classical.byContradiction (fun tmp => c360 m p260 tmp)
  have p302 : m.hi 238 := Classical.byContradiction (fun tmp => c374 m p274 tmp)
  have p383 : m.hi 302 := Classical.byContradiction (fun tmp => c403 m p302 tmp)
  have n435 : ¬ m.v 38 ≤ m.v 37 := (fun tmp => c458 m p383 tmp)
  have n3417 : ¬ m.v 38 ≤ m.v 31 := (fun tmp => neg_trans tmp p3379 n435)
  have n3415 : ¬ m.v 31 = m.v 38 := (fun tmp => neg_eq_right tmp n3417)
  have n433 : ¬ m.v 46 ≤ m.v 37 := (fun tmp => c456 m p383 tmp)
  have n3454 : ¬ m.v 46 ≤ m.v 31 := (fun tmp => neg_trans tmp p3379 n433)
  have n3452 : ¬ m.v 31 = m.v 46 := (fun tmp => neg_eq_right tmp n3454)
  have p3384 : m.v 159 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_eq_left p3389 tmp)
  have p734 : m.v 157 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_trans p786 p3384 tmp)
  have p597 : m.hi 1253 := Classical.byContradiction (fun tmp => c789 m tmp p734)
  have p610 : m.hi 1254 := Classical.byContradiction (fun tmp => c781 m p597 tmp)
  have p636 : m.hi 1262 := Classical.byContradiction (fun tmp => c794 m p610 tmp)
  have p675 : m.hi 1326 := Classical.byContradiction (fun tmp => c821 m p636 tmp)
  have p799 : m.hi 1838 := Classical.byContradiction (fun tmp => c862 m p675 tmp)
  have n861 : ¬ m.v 230 ≤ m.v 229 := (fun tmp => c928 m p799 tmp)
  have p862 : m.v 229 ≤ m.v 230 := Classical.byContradiction (fun tmp => neg_total tmp n861)
  have n344 : ¬ m.v 229 ≤ m.v 37 := (fun tmp => c361 m p260 tmp)
  have n2127 : ¬ m.v 229 ≤ m.v 31 := (fun tmp => neg_trans tmp p3379 n344)
  have n2164 : ¬ m.v 230 ≤ m.v 31 := (fun tmp => neg_trans p862 tmp n2127)
  have n2168 : ¬ m.v 31 = m.v 230 := (fun tmp => neg_eq_right tmp n2164)
  have n859 : ¬ m.v 238 ≤ m.v 229 := (fun tmp => c926 m p799 tmp)
  have p860 : m.v 229 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_total tmp n859)
  have n2201 : ¬ m.v 238 ≤ m.v 31 := (fun tmp => neg_trans p860 tmp n2127)
  have n2205 : ¬ m.v 31 = m.v 238 := (fun tmp => neg_eq_right tmp n2201)
  have n2131 : ¬ m.v 31 = m.v 229 := (fun tmp => neg_eq_right tmp n2127)
  have p345 : m.v 37 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_total tmp n344)
  have p1965 : m.v 37 ≤ m.v 230 := Classical.byContradiction (fun tmp => neg_trans p345 p862 tmp)
  have n727 : ¬ m.v 229 ≤ m.v 165 := (fun tmp => c782 m p597 tmp)
  have p728 : m.v 165 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_total tmp n727)
  have p3236 : m.v 159 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_trans p3384 p728 tmp)
  have n3311 : ¬ m.v 238 ≤ m.v 159 := (fun tmp => neg_trans tmp p3236 n859)
  have n3315 : ¬ m.v 159 = m.v 238 := (fun tmp => neg_eq_right tmp n3311)
  have n851 : ¬ m.v 302 ≤ m.v 238 := (fun tmp => c918 m p799 tmp)
  have n3127 : ¬ m.v 183 ≤ m.v 238 := (fun tmp => neg_trans p3239 tmp n851)
  have n3131 : ¬ m.v 183 = m.v 238 := (fun tmp => neg_eq_left tmp n3127)
  have n808 : ¬ m.v 174 ≤ m.v 165 := (fun tmp => c872 m p675 tmp)
  have n3459 : ¬ m.v 174 ≤ m.v 159 := (fun tmp => neg_trans tmp p3384 n808)
  have n3463 : ¬ m.v 159 = m.v 174 := (fun tmp => neg_eq_right tmp n3459)
  have p852 : m.v 238 ≤ m.v 302 := Classical.byContradiction (fun tmp => neg_total tmp n851)
  have n853 : ¬ m.v 302 ≤ m.v 230 := (fun tmp => c920 m p799 tmp)
  have p397 : m.hi 303 := Classical.byContradiction (fun tmp => c418 m p316 tmp)
  have n446 : ¬ m.v 47 ≤ m.v 37 := (fun tmp => c470 m p397 tmp)
  have n398 : ¬ m.v 239 ≤ m.v 47 := (fun tmp => c420 m p316 tmp)
  have p399 : m.v 47 ≤ m.v 239 := Classical.byContradiction (fun tmp => neg_total tmp n398)
  have n1929 : ¬ m.v 239 ≤ m.v 37 := (fun tmp => neg_trans p399 tmp n446)
  have n1933 : ¬ m.v 37 = m.v 239 := (fun tmp => neg_eq_right tmp n1929)
  have n185 : ¬ m.v 15 ≤ m.v 111 := (fun tmp => c189 m n154 tmp)
  have p184 : m.v 111 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n185 tmp)
  have p369 : m.hi 743 := Classical.byContradiction (fun tmp => c388 m p288 tmp)
  have p396 : m.hi 751 := Classical.byContradiction (fun tmp => c669 m p369 tmp)
  have n658 : ¬ m.v 111 ≤ m.v 93 := (fun tmp => c708 m p396 tmp)
  have p659 : m.v 93 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total tmp n658)
  have p2011 : m.v 93 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p659 p184 tmp)
  have n444 : ¬ m.v 47 ≤ m.v 39 := (fun tmp => c468 m p397 tmp)
  have n378 : ¬ m.v 39 ≤ m.v 28 := (fun tmp => c398 m p288 tmp)
  have p379 : m.v 28 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total tmp n378)
  have n3356 : ¬ m.v 47 ≤ m.v 28 := (fun tmp => neg_trans tmp p379 n444)
  have n3354 : ¬ m.v 28 = m.v 47 := (fun tmp => neg_eq_right tmp n3356)
  have n376 : ¬ m.v 39 ≤ m.v 31 := (fun tmp => c396 m p288 tmp)
  have p377 : m.v 31 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total tmp n376)
  have n3368 : ¬ m.v 39 ≤ m.v 29 := (fun tmp => neg_trans p377 tmp n408)
  have n3366 : ¬ m.v 29 = m.v 39 := (fun tmp => neg_eq_right tmp n3368)
  have n372 : ¬ m.v 231 ≤ m.v 31 := (fun tmp => c392 m p288 tmp)
  have p373 : m.v 31 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_total tmp n372)
  have n2114 : ¬ m.v 231 ≤ m.v 29 := (fun tmp => neg_trans p373 tmp n408)
  have n2118 : ¬ m.v 29 = m.v 231 := (fun tmp => neg_eq_right tmp n2114)
  have n448 : ¬ m.v 39 ≤ m.v 37 := (fun tmp => c472 m p397 tmp)
  have n370 : ¬ m.v 231 ≤ m.v 39 := (fun tmp => c390 m p288 tmp)
  have p371 : m.v 39 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_total tmp n370)
  have n2003 : ¬ m.v 231 ≤ m.v 37 := (fun tmp => neg_trans p371 tmp n448)
  have n2007 : ¬ m.v 37 = m.v 231 := (fun tmp => neg_eq_right tmp n2003)
  have n406 : ¬ m.v 47 ≤ m.v 29 := (fun tmp => c428 m p316 tmp)
  have n3430 : ¬ m.v 55 ≤ m.v 29 := (fun tmp => neg_trans p472 tmp n406)
  have n3428 : ¬ m.v 29 = m.v 55 := (fun tmp => neg_eq_right tmp n3430)
  have n404 : ¬ m.v 47 ≤ m.v 31 := (fun tmp => c426 m p316 tmp)
  have n3442 : ¬ m.v 47 ≤ m.v 30 := (fun tmp => neg_trans tmp p423 n404)
  have n3440 : ¬ m.v 30 = m.v 47 := (fun tmp => neg_eq_right tmp n3442)
  have n402 : ¬ m.v 239 ≤ m.v 29 := (fun tmp => c424 m p316 tmp)
  have n2176 : ¬ m.v 247 ≤ m.v 29 := (fun tmp => neg_trans p895 tmp n402)
  have n2180 : ¬ m.v 29 = m.v 247 := (fun tmp => neg_eq_right tmp n2176)
  have n2030 : ¬ m.v 375 ≤ m.v 29 := (fun tmp => neg_trans p891 tmp n402)
  have n2033 : ¬ m.v 29 = m.v 375 := (fun tmp => neg_eq_right tmp n2030)
  have n1917 : ¬ m.v 303 ≤ m.v 29 := (fun tmp => neg_trans p864 tmp n402)
  have n1921 : ¬ m.v 29 = m.v 303 := (fun tmp => neg_eq_right tmp n1917)
  have n400 : ¬ m.v 239 ≤ m.v 31 := (fun tmp => c422 m p316 tmp)
  have n2188 : ¬ m.v 239 ≤ m.v 30 := (fun tmp => neg_trans tmp p423 n400)
  have n2192 : ¬ m.v 30 = m.v 239 := (fun tmp => neg_eq_right tmp n2188)
  have n2042 : ¬ m.v 239 ≤ m.v 46 := (fun tmp => neg_trans tmp p476 n398)
  have n2045 : ¬ m.v 46 = m.v 239 := (fun tmp => neg_eq_right tmp n2042)
  have n3393 : ¬ m.v 55 ≤ m.v 28 := (fun tmp => neg_trans p459 tmp n378)
  have n3391 : ¬ m.v 28 = m.v 55 := (fun tmp => neg_eq_right tmp n3393)
  have n3405 : ¬ m.v 39 ≤ m.v 30 := (fun tmp => neg_trans tmp p423 n376)
  have n3403 : ¬ m.v 30 = m.v 39 := (fun tmp => neg_eq_right tmp n3405)
  have n374 : ¬ m.v 231 ≤ m.v 28 := (fun tmp => c394 m p288 tmp)
  have n2139 : ¬ m.v 247 ≤ m.v 28 := (fun tmp => neg_trans p882 tmp n374)
  have n2143 : ¬ m.v 28 = m.v 247 := (fun tmp => neg_eq_right tmp n2139)
  have n2028 : ¬ m.v 311 ≤ m.v 28 := (fun tmp => neg_trans p878 tmp n374)
  have n2032 : ¬ m.v 28 = m.v 311 := (fun tmp => neg_eq_right tmp n2028)
  have n2102 : ¬ m.v 239 ≤ m.v 28 := (fun tmp => neg_trans p870 tmp n374)
  have n2106 : ¬ m.v 28 = m.v 239 := (fun tmp => neg_eq_right tmp n2102)
  have n1991 : ¬ m.v 303 ≤ m.v 28 := (fun tmp => neg_trans p866 tmp n374)
  have n1995 : ¬ m.v 28 = m.v 303 := (fun tmp => neg_eq_right tmp n1991)
  have n2151 : ¬ m.v 231 ≤ m.v 30 := (fun tmp => neg_trans tmp p423 n372)
  have n2155 : ¬ m.v 30 = m.v 231 := (fun tmp => neg_eq_right tmp n2151)
  have n1845 : ¬ m.v 303 ≤ m.v 31 := (fun tmp => neg_trans p866 tmp n372)
  have n1848 : ¬ m.v 31 = m.v 303 := (fun tmp => neg_eq_right tmp n1845)
  have n2040 : ¬ m.v 231 ≤ m.v 38 := (fun tmp => neg_trans tmp p463 n370)
  have n2044 : ¬ m.v 38 = m.v 231 := (fun tmp => neg_eq_right tmp n2040)
  have n1857 : ¬ m.v 239 ≤ m.v 39 := (fun tmp => neg_trans p870 tmp n370)
  have n1860 : ¬ m.v 39 = m.v 239 := (fun tmp => neg_eq_right tmp n1857)
  have p3385 : m.v 165 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_eq_right p3389 tmp)
  have p2125 : m.v 165 ≤ m.v 23 := Classical.byContradiction (fun tmp => c106251 m tmp p3385)
  have n3378 : ¬ m.v 31 = m.v 37 := (fun tmp => c7006 m tmp p3389)
  have p3162 : m.v 167 ≤ m.v 230 := Classical.byContradiction (fun tmp => neg_eq_left p3167 tmp)
  have p3163 : m.v 230 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_eq_right p3167 tmp)
  have n3168 : ¬ m.v 175 = m.v 238 := (fun tmp => c6470 m p3167 tmp)
  have n3159 : ¬ m.outer 1271 := (fun tmp => c6451 m p3167 tmp p3158)
  have n3313 : ¬ m.v 302 ≤ m.v 167 := (fun tmp => neg_trans tmp p3162 n853)
  have p1780 : m.v 37 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_trans p1965 p3163 tmp)
  have p3094 : m.v 183 = m.v 239 := Classical.byContradiction (fun tmp => c7334 m n3069 n3081 tmp n3106 n3118 n3131 n3143 n3155 n3168 n3290 n3302 n3315 n3438 n3450 n3463)
  have n3165 : ¬ m.v 238 ≤ m.v 175 := (fun tmp => c6456 m p3167 n3159 tmp)
  have n3316 : ¬ m.v 167 = m.v 302 := (fun tmp => neg_eq_right tmp n3313)
  have p1706 : m.v 37 ≤ m.v 175 := Classical.byContradiction (fun tmp => neg_trans p1780 p820 tmp)
  have p3090 : m.v 183 ≤ m.v 239 := Classical.byContradiction (fun tmp => neg_eq_left p3094 tmp)
  have n3276 : ¬ m.v 302 ≤ m.v 175 := (fun tmp => neg_trans p852 tmp n3165)
  have n3202 : ¬ m.v 303 ≤ m.v 183 := (fun tmp => neg_trans tmp p3090 n863)
  have n1981 : ¬ m.v 239 ≤ m.v 55 := (fun tmp => neg_trans p3090 tmp n331)
  have n3279 : ¬ m.v 175 = m.v 302 := (fun tmp => neg_eq_right tmp n3276)
  have n3205 : ¬ m.v 183 = m.v 303 := (fun tmp => neg_eq_right tmp n3202)
  have n1984 : ¬ m.v 55 = m.v 239 := (fun tmp => neg_eq_right tmp n1981)
  have n3231 : ¬ m.v 23 ≤ m.v 37 := (fun tmp => c108096 m tmp p1706 p2125)
  have p3232 : m.v 37 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_total n3231 tmp)
  have n3242 : ¬ m.v 183 = m.v 302 := (fun tmp => c108063 m tmp p3236 p3232)
  have p3500 : m.v 167 = m.v 174 := Classical.byContradiction (fun tmp => c7335 m n3180 n3192 n3205 n3217 n3229 n3242 n3254 n3266 n3279 n3291 n3303 n3316 n3475 n3487 tmp)
  have n3489 : ¬ m.v 39 = m.v 46 := (fun tmp => c7276 m tmp p3500)
  have p2129 : m.v 302 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107507 m tmp n3489 p316)
  have n2017 : ¬ m.v 55 ≤ m.v 238 := (fun tmp => neg_trans p2129 tmp n851)
  have p2018 : m.v 238 ≤ m.v 55 := Classical.byContradiction (fun tmp => neg_trans p852 p2129 tmp)
  have n1943 : ¬ m.v 55 ≤ m.v 230 := (fun tmp => neg_trans p2129 tmp n853)
  have n2021 : ¬ m.v 55 = m.v 238 := (fun tmp => neg_eq_left tmp n2017)
  have n2020 : ¬ m.v 39 = m.v 229 := (fun tmp => c108037 m tmp p2018 p2011)
  have n1947 : ¬ m.v 55 = m.v 230 := (fun tmp => neg_eq_left tmp n1943)
  have p2058 : m.v 47 = m.v 238 := Classical.byContradiction (fun tmp => c7314 m n1959 n1971 n1984 n1996 n2008 n2021 n2033 n2045 tmp n2180 n2192 n2205 n3428 n3440 n3452)
  have p1873 : m.v 47 = m.v 231 := Classical.byContradiction (fun tmp => c7312 m n1848 n1860 tmp n1921 n1933 n1946 n1995 n2007 n2020 n2106 n2118 n2131 n3354 n3366 n3378)
  have n2057 : ¬ m.v 39 = m.v 230 := (fun tmp => c3770 m tmp p2058)
  have p1870 : m.v 231 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_eq_right p1873 tmp)
  have p1910 : m.v 55 = m.v 231 := Classical.byContradiction (fun tmp => c7313 m n1885 n1897 tmp n1922 n1934 n1947 n2032 n2044 n2057 n2143 n2155 n2168 n3391 n3403 n3415)
  have n1906 : ¬ m.v 55 ≤ m.v 231 := (fun tmp => neg_trans tmp p1870 n471)
  exact neg_eq_left p1910 n1906

theorem c108098 (m : Model) : m.v 229 ≤ m.v 47 → ¬ m.v 47 = m.v 229 → False := by
  intro p1942 n1946
  have p472 : m.v 47 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107934 m tmp)
  have n1959 : ¬ m.v 31 = m.v 375 := (fun tmp => c107883 m tmp)
  have n1971 : ¬ m.v 47 = m.v 247 := (fun tmp => c107945 m tmp)
  have n2008 : ¬ m.v 46 = m.v 247 := (fun tmp => c107948 m tmp)
  have n1996 : ¬ m.v 30 = m.v 375 := (fun tmp => c107887 m tmp)
  have n331 : ¬ m.v 183 ≤ m.v 55 := (fun tmp => c107698 m tmp)
  have n1746 : ¬ m.v 183 ≤ m.v 47 := (fun tmp => c107935 m tmp)
  have p870 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107317 m tmp)
  have n3007 : ¬ m.v 167 = m.v 247 := (fun tmp => c107407 m tmp)
  have n3044 : ¬ m.v 166 = m.v 247 := (fun tmp => c107351 m tmp)
  have n2995 : ¬ m.v 159 = m.v 311 := (fun tmp => c107412 m tmp)
  have n3032 : ¬ m.v 158 = m.v 311 := (fun tmp => c107359 m tmp)
  have p423 : m.v 30 ≤ m.v 31 := Classical.byContradiction (fun tmp => c107782 m tmp)
  have p895 : m.v 239 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107427 m tmp)
  have p891 : m.v 239 ≤ m.v 375 := Classical.byContradiction (fun tmp => c107423 m tmp)
  have p864 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107314 m tmp)
  have p476 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107939 m tmp)
  have p788 : m.v 183 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107280 m tmp)
  have p837 : m.v 166 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107333 m tmp)
  have p3472 : m.v 229 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107435 m tmp)
  have p3435 : m.v 229 ≤ m.v 311 := Classical.byContradiction (fun tmp => c107381 m tmp)
  have p866 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107315 m tmp)
  have p670 : m.v 95 ≤ m.v 119 := Classical.byContradiction (fun tmp => c107841 m tmp)
  have p798 : m.v 158 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107285 m tmp)
  have n797 : ¬ m.v 159 ≤ m.v 158 := (fun tmp => c107251 m tmp)
  have p824 : m.v 165 ≤ m.v 167 := Classical.byContradiction (fun tmp => c107279 m tmp)
  have p786 : m.v 157 ≤ m.v 159 := Classical.byContradiction (fun tmp => c107257 m tmp)
  have n189 : ¬ m.v 15 ≤ m.v 47 := (fun tmp => c108054 m tmp p1942 n1946)
  have p3389 : m.v 159 = m.v 165 := Classical.byContradiction (fun tmp => c108093 m tmp p1942 n1946)
  have p188 : m.v 47 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n189 tmp)
  have p3384 : m.v 159 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_eq_left p3389 tmp)
  have n3378 : ¬ m.v 31 = m.v 37 := (fun tmp => c7006 m tmp p3389)
  have n154 : ¬ m.hi 111 := (fun tmp => c192 m tmp p188)
  have p734 : m.v 157 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_trans p786 p3384 tmp)
  have p758 : m.v 159 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_trans p3384 p824 tmp)
  have n185 : ¬ m.v 15 ≤ m.v 111 := (fun tmp => c189 m n154 tmp)
  have n634 : ¬ m.v 95 ≤ m.v 92 := (fun tmp => c107610 m n154 tmp)
  have p288 : m.hi 231 := Classical.byContradiction (fun tmp => c108059 m tmp n154)
  have p597 : m.hi 1253 := Classical.byContradiction (fun tmp => c789 m tmp p734)
  have p623 : m.hi 1255 := Classical.byContradiction (fun tmp => c816 m tmp p758)
  have n3409 : ¬ m.v 167 ≤ m.v 158 := (fun tmp => neg_trans p758 tmp n797)
  have p3408 : m.v 158 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_trans p798 p758 tmp)
  have p184 : m.v 111 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_total n185 tmp)
  have p635 : m.v 92 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total tmp n634)
  have p369 : m.hi 743 := Classical.byContradiction (fun tmp => c388 m p288 tmp)
  have p316 : m.hi 239 := Classical.byContradiction (fun tmp => c389 m p288 tmp)
  have n370 : ¬ m.v 231 ≤ m.v 39 := (fun tmp => c390 m p288 tmp)
  have n372 : ¬ m.v 231 ≤ m.v 31 := (fun tmp => c392 m p288 tmp)
  have n374 : ¬ m.v 231 ≤ m.v 28 := (fun tmp => c394 m p288 tmp)
  have n376 : ¬ m.v 39 ≤ m.v 31 := (fun tmp => c396 m p288 tmp)
  have n378 : ¬ m.v 39 ≤ m.v 28 := (fun tmp => c398 m p288 tmp)
  have p610 : m.hi 1254 := Classical.byContradiction (fun tmp => c781 m p597 tmp)
  have n731 : ¬ m.v 229 ≤ m.v 156 := (fun tmp => c786 m p597 tmp)
  have n751 : ¬ m.v 231 ≤ m.v 167 := (fun tmp => c809 m p623 tmp)
  have n3413 : ¬ m.v 158 = m.v 167 := (fun tmp => neg_eq_right tmp n3409)
  have n3261 : ¬ m.v 231 ≤ m.v 158 := (fun tmp => neg_trans tmp p3408 n751)
  have p3394 : m.v 92 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_trans p635 p670 tmp)
  have p3239 : m.v 302 ≤ m.v 183 := Classical.byContradiction (fun tmp => c108092 m tmp p635)
  have p396 : m.hi 751 := Classical.byContradiction (fun tmp => c669 m p369 tmp)
  have p397 : m.hi 303 := Classical.byContradiction (fun tmp => c418 m p316 tmp)
  have n398 : ¬ m.v 239 ≤ m.v 47 := (fun tmp => c420 m p316 tmp)
  have n400 : ¬ m.v 239 ≤ m.v 31 := (fun tmp => c422 m p316 tmp)
  have n402 : ¬ m.v 239 ≤ m.v 29 := (fun tmp => c424 m p316 tmp)
  have n404 : ¬ m.v 47 ≤ m.v 31 := (fun tmp => c426 m p316 tmp)
  have n406 : ¬ m.v 47 ≤ m.v 29 := (fun tmp => c428 m p316 tmp)
  have n408 : ¬ m.v 31 ≤ m.v 29 := (fun tmp => c430 m p316 tmp)
  have p371 : m.v 39 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_total tmp n370)
  have n1857 : ¬ m.v 239 ≤ m.v 39 := (fun tmp => neg_trans p870 tmp n370)
  have p373 : m.v 31 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_total tmp n372)
  have n1845 : ¬ m.v 303 ≤ m.v 31 := (fun tmp => neg_trans p866 tmp n372)
  have n1991 : ¬ m.v 303 ≤ m.v 28 := (fun tmp => neg_trans p866 tmp n374)
  have n2102 : ¬ m.v 239 ≤ m.v 28 := (fun tmp => neg_trans p870 tmp n374)
  have p377 : m.v 31 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total tmp n376)
  have p379 : m.v 28 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total tmp n378)
  have p636 : m.hi 1262 := Classical.byContradiction (fun tmp => c794 m p610 tmp)
  have n739 : ¬ m.v 230 ≤ m.v 166 := (fun tmp => c796 m p610 tmp)
  have n3138 : ¬ m.v 311 ≤ m.v 156 := (fun tmp => neg_trans p3435 tmp n731)
  have n3249 : ¬ m.v 247 ≤ m.v 156 := (fun tmp => neg_trans p3472 tmp n731)
  have n3150 : ¬ m.v 231 ≤ m.v 166 := (fun tmp => neg_trans tmp p837 n751)
  have n3265 : ¬ m.v 158 = m.v 231 := (fun tmp => neg_eq_right tmp n3261)
  have n3401 : ¬ m.v 156 = m.v 183 := (fun tmp => c7024 m tmp p3394)
  have p3387 : m.v 302 ≤ m.v 247 := Classical.byContradiction (fun tmp => neg_trans p3239 p788 tmp)
  have n658 : ¬ m.v 111 ≤ m.v 93 := (fun tmp => c708 m p396 tmp)
  have n444 : ¬ m.v 47 ≤ m.v 39 := (fun tmp => c468 m p397 tmp)
  have n446 : ¬ m.v 47 ≤ m.v 37 := (fun tmp => c470 m p397 tmp)
  have n448 : ¬ m.v 39 ≤ m.v 37 := (fun tmp => c472 m p397 tmp)
  have p399 : m.v 47 ≤ m.v 239 := Classical.byContradiction (fun tmp => neg_total tmp n398)
  have n2042 : ¬ m.v 239 ≤ m.v 46 := (fun tmp => neg_trans tmp p476 n398)
  have n2188 : ¬ m.v 239 ≤ m.v 30 := (fun tmp => neg_trans tmp p423 n400)
  have n1917 : ¬ m.v 303 ≤ m.v 29 := (fun tmp => neg_trans p864 tmp n402)
  have n2030 : ¬ m.v 375 ≤ m.v 29 := (fun tmp => neg_trans p891 tmp n402)
  have n2176 : ¬ m.v 247 ≤ m.v 29 := (fun tmp => neg_trans p895 tmp n402)
  have n3442 : ¬ m.v 47 ≤ m.v 30 := (fun tmp => neg_trans tmp p423 n404)
  have n3430 : ¬ m.v 55 ≤ m.v 29 := (fun tmp => neg_trans p472 tmp n406)
  have p409 : m.v 29 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total tmp n408)
  have n2003 : ¬ m.v 231 ≤ m.v 37 := (fun tmp => neg_trans p371 tmp n448)
  have n1860 : ¬ m.v 39 = m.v 239 := (fun tmp => neg_eq_right tmp n1857)
  have n2114 : ¬ m.v 231 ≤ m.v 29 := (fun tmp => neg_trans p373 tmp n408)
  have n1848 : ¬ m.v 31 = m.v 303 := (fun tmp => neg_eq_right tmp n1845)
  have n1995 : ¬ m.v 28 = m.v 303 := (fun tmp => neg_eq_right tmp n1991)
  have n2106 : ¬ m.v 28 = m.v 239 := (fun tmp => neg_eq_right tmp n2102)
  have n3368 : ¬ m.v 39 ≤ m.v 29 := (fun tmp => neg_trans p377 tmp n408)
  have n3356 : ¬ m.v 47 ≤ m.v 28 := (fun tmp => neg_trans tmp p379 n444)
  have p675 : m.hi 1326 := Classical.byContradiction (fun tmp => c821 m p636 tmp)
  have p740 : m.v 166 ≤ m.v 230 := Classical.byContradiction (fun tmp => neg_total tmp n739)
  have n3142 : ¬ m.v 156 = m.v 311 := (fun tmp => neg_eq_right tmp n3138)
  have n3253 : ¬ m.v 156 = m.v 247 := (fun tmp => neg_eq_right tmp n3249)
  have n3154 : ¬ m.v 166 = m.v 231 := (fun tmp => neg_eq_right tmp n3150)
  have n3380 : ¬ m.v 37 ≤ m.v 31 := (fun tmp => c108053 m p3389 tmp p3387)
  have p659 : m.v 93 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total tmp n658)
  have n1929 : ¬ m.v 239 ≤ m.v 37 := (fun tmp => neg_trans p399 tmp n446)
  have n2045 : ¬ m.v 46 = m.v 239 := (fun tmp => neg_eq_right tmp n2042)
  have n2192 : ¬ m.v 30 = m.v 239 := (fun tmp => neg_eq_right tmp n2188)
  have n1921 : ¬ m.v 29 = m.v 303 := (fun tmp => neg_eq_right tmp n1917)
  have n2033 : ¬ m.v 29 = m.v 375 := (fun tmp => neg_eq_right tmp n2030)
  have n2180 : ¬ m.v 29 = m.v 247 := (fun tmp => neg_eq_right tmp n2176)
  have n3440 : ¬ m.v 30 = m.v 47 := (fun tmp => neg_eq_right tmp n3442)
  have n3428 : ¬ m.v 29 = m.v 55 := (fun tmp => neg_eq_right tmp n3430)
  have n2007 : ¬ m.v 37 = m.v 231 := (fun tmp => neg_eq_right tmp n2003)
  have n2118 : ¬ m.v 29 = m.v 231 := (fun tmp => neg_eq_right tmp n2114)
  have n3366 : ¬ m.v 29 = m.v 39 := (fun tmp => neg_eq_right tmp n3368)
  have n3354 : ¬ m.v 28 = m.v 47 := (fun tmp => neg_eq_right tmp n3356)
  have p799 : m.hi 1838 := Classical.byContradiction (fun tmp => c862 m p675 tmp)
  have n810 : ¬ m.v 166 ≤ m.v 165 := (fun tmp => c874 m p675 tmp)
  have n3076 : ¬ m.v 230 ≤ m.v 165 := (fun tmp => neg_trans p740 tmp n810)
  have p3379 : m.v 31 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total tmp n3380)
  have p2011 : m.v 93 ≤ m.v 15 := Classical.byContradiction (fun tmp => neg_trans p659 p184 tmp)
  have n1933 : ¬ m.v 37 = m.v 239 := (fun tmp => neg_eq_right tmp n1929)
  have n853 : ¬ m.v 302 ≤ m.v 230 := (fun tmp => c920 m p799 tmp)
  have n859 : ¬ m.v 238 ≤ m.v 229 := (fun tmp => c926 m p799 tmp)
  have n3422 : ¬ m.v 166 ≤ m.v 159 := (fun tmp => neg_trans tmp p3384 n810)
  have n3274 : ¬ m.v 230 ≤ m.v 159 := (fun tmp => neg_trans tmp p3384 n3076)
  have p351 : m.v 29 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_trans p409 p3379 tmp)
  have n3053 : ¬ m.v 183 ≤ m.v 230 := (fun tmp => neg_trans p3239 tmp n853)
  have p860 : m.v 229 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_total tmp n859)
  have n3426 : ¬ m.v 159 = m.v 166 := (fun tmp => neg_eq_right tmp n3422)
  have n3278 : ¬ m.v 159 = m.v 230 := (fun tmp => neg_eq_right tmp n3274)
  have p260 : m.hi 229 := Classical.byContradiction (fun tmp => c368 m tmp p351)
  have n3057 : ¬ m.v 183 = m.v 230 := (fun tmp => neg_eq_left tmp n3053)
  have p274 : m.hi 230 := Classical.byContradiction (fun tmp => c360 m p260 tmp)
  have n344 : ¬ m.v 229 ≤ m.v 37 := (fun tmp => c361 m p260 tmp)
  have p302 : m.hi 238 := Classical.byContradiction (fun tmp => c374 m p274 tmp)
  have n2127 : ¬ m.v 229 ≤ m.v 31 := (fun tmp => neg_trans tmp p3379 n344)
  have p383 : m.hi 302 := Classical.byContradiction (fun tmp => c403 m p302 tmp)
  have n2131 : ¬ m.v 31 = m.v 229 := (fun tmp => neg_eq_right tmp n2127)
  have n2201 : ¬ m.v 238 ≤ m.v 31 := (fun tmp => neg_trans p860 tmp n2127)
  have n433 : ¬ m.v 46 ≤ m.v 37 := (fun tmp => c456 m p383 tmp)
  have n2205 : ¬ m.v 31 = m.v 238 := (fun tmp => neg_eq_right tmp n2201)
  have n3454 : ¬ m.v 46 ≤ m.v 31 := (fun tmp => neg_trans tmp p3379 n433)
  have n3452 : ¬ m.v 31 = m.v 46 := (fun tmp => neg_eq_right tmp n3454)
  have n3167 : ¬ m.v 167 = m.v 230 := (fun tmp => c108097 m tmp p1942 n1946)
  have p3020 : m.v 183 = m.v 231 := Classical.byContradiction (fun tmp => c7333 m n2995 n3007 tmp n3032 n3044 n3057 n3142 n3154 n3167 n3253 n3265 n3278 n3401 n3413 n3426)
  have p3016 : m.v 183 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_eq_left p3020 tmp)
  have p3090 : m.v 183 ≤ m.v 239 := Classical.byContradiction (fun tmp => neg_trans p3016 p870 tmp)
  have n1870 : ¬ m.v 231 ≤ m.v 47 := (fun tmp => neg_trans p3016 tmp n1746)
  have n1981 : ¬ m.v 239 ≤ m.v 55 := (fun tmp => neg_trans p3090 tmp n331)
  have n1873 : ¬ m.v 47 = m.v 231 := (fun tmp => neg_eq_right tmp n1870)
  have n1984 : ¬ m.v 55 = m.v 239 := (fun tmp => neg_eq_right tmp n1981)
  have p2020 : m.v 39 = m.v 229 := Classical.byContradiction (fun tmp => c7312 m n1848 n1860 n1873 n1921 n1933 n1946 n1995 n2007 tmp n2106 n2118 n2131 n3354 n3366 n3378)
  have n2021 : ¬ m.v 55 = m.v 238 := (fun tmp => c3680 m p2020 tmp)
  have n2018 : ¬ m.v 238 ≤ m.v 55 := (fun tmp => c108037 m p2020 tmp p2011)
  have p2058 : m.v 47 = m.v 238 := Classical.byContradiction (fun tmp => c7314 m n1959 n1971 n1984 n1996 n2008 n2021 n2033 n2045 tmp n2180 n2192 n2205 n3428 n3440 n3452)
  have n2055 : ¬ m.v 238 ≤ m.v 47 := (fun tmp => neg_trans tmp p472 n2018)
  exact neg_eq_right p2058 n2055

theorem c108099 (m : Model) : ¬ m.v 47 = m.v 229 → False := by
  intro n1946
  have p874 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c107319 m tmp)
  have p872 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107318 m tmp)
  have p868 : m.v 229 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107316 m tmp)
  have p1609 : m.v 157 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107547 m tmp)
  have p476 : m.v 46 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107939 m tmp)
  have p864 : m.v 239 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107314 m tmp)
  have p423 : m.v 30 ≤ m.v 31 := Classical.byContradiction (fun tmp => c107782 m tmp)
  have p463 : m.v 38 ≤ m.v 39 := Classical.byContradiction (fun tmp => c107873 m tmp)
  have p866 : m.v 231 ≤ m.v 303 := Classical.byContradiction (fun tmp => c107315 m tmp)
  have p870 : m.v 231 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107317 m tmp)
  have n422 : ¬ m.v 31 ≤ m.v 30 := (fun tmp => c107717 m tmp)
  have n1942 : ¬ m.v 229 ≤ m.v 47 := (fun tmp => c108098 m tmp n1946)
  have p1941 : m.v 47 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_total tmp n1942)
  have n1870 : ¬ m.v 231 ≤ m.v 47 := (fun tmp => neg_trans p874 tmp n1942)
  have n1905 : ¬ m.v 229 ≤ m.v 46 := (fun tmp => neg_trans tmp p476 n1942)
  have p1869 : m.v 47 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_trans p1941 p874 tmp)
  have p399 : m.v 47 ≤ m.v 239 := Classical.byContradiction (fun tmp => neg_trans p1941 p872 tmp)
  have p439 : m.v 47 ≤ m.v 303 := Classical.byContradiction (fun tmp => neg_trans p1941 p868 tmp)
  have p730 : m.v 157 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_trans p1609 p1941 tmp)
  have p1904 : m.v 46 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_trans p476 p1941 tmp)
  have n1873 : ¬ m.v 47 = m.v 231 := (fun tmp => neg_eq_right tmp n1870)
  have n1909 : ¬ m.v 46 = m.v 229 := (fun tmp => neg_eq_right tmp n1905)
  have p316 : m.hi 239 := Classical.byContradiction (fun tmp => c421 m tmp p399)
  have p397 : m.hi 303 := Classical.byContradiction (fun tmp => c463 m tmp p439)
  have p597 : m.hi 1253 := Classical.byContradiction (fun tmp => c785 m tmp p730)
  have n400 : ¬ m.v 239 ≤ m.v 31 := (fun tmp => c422 m p316 tmp)
  have n402 : ¬ m.v 239 ≤ m.v 29 := (fun tmp => c424 m p316 tmp)
  have n404 : ¬ m.v 47 ≤ m.v 31 := (fun tmp => c426 m p316 tmp)
  have n406 : ¬ m.v 47 ≤ m.v 29 := (fun tmp => c428 m p316 tmp)
  have n408 : ¬ m.v 31 ≤ m.v 29 := (fun tmp => c430 m p316 tmp)
  have n444 : ¬ m.v 47 ≤ m.v 39 := (fun tmp => c468 m p397 tmp)
  have n446 : ¬ m.v 47 ≤ m.v 37 := (fun tmp => c470 m p397 tmp)
  have p610 : m.hi 1254 := Classical.byContradiction (fun tmp => c781 m p597 tmp)
  have n1845 : ¬ m.v 303 ≤ m.v 31 := (fun tmp => neg_trans p864 tmp n400)
  have n1917 : ¬ m.v 303 ≤ m.v 29 := (fun tmp => neg_trans p864 tmp n402)
  have p405 : m.v 31 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n404)
  have n3442 : ¬ m.v 47 ≤ m.v 30 := (fun tmp => neg_trans tmp p423 n404)
  have n2127 : ¬ m.v 229 ≤ m.v 31 := (fun tmp => neg_trans p1941 tmp n404)
  have p407 : m.v 29 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n406)
  have n2114 : ¬ m.v 231 ≤ m.v 29 := (fun tmp => neg_trans p1869 tmp n406)
  have p409 : m.v 29 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total tmp n408)
  have p445 : m.v 39 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n444)
  have n3479 : ¬ m.v 47 ≤ m.v 38 := (fun tmp => neg_trans tmp p463 n444)
  have n2016 : ¬ m.v 229 ≤ m.v 39 := (fun tmp => neg_trans p1941 tmp n444)
  have n1857 : ¬ m.v 239 ≤ m.v 39 := (fun tmp => neg_trans p399 tmp n444)
  have p447 : m.v 37 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total tmp n446)
  have n2003 : ¬ m.v 231 ≤ m.v 37 := (fun tmp => neg_trans p1869 tmp n446)
  have n1929 : ¬ m.v 239 ≤ m.v 37 := (fun tmp => neg_trans p399 tmp n446)
  have p636 : m.hi 1262 := Classical.byContradiction (fun tmp => c794 m p610 tmp)
  have n1848 : ¬ m.v 31 = m.v 303 := (fun tmp => neg_eq_right tmp n1845)
  have n1921 : ¬ m.v 29 = m.v 303 := (fun tmp => neg_eq_right tmp n1917)
  have p3441 : m.v 30 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p423 p405 tmp)
  have p373 : m.v 31 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_trans p405 p1869 tmp)
  have n2090 : ¬ m.v 229 ≤ m.v 30 := (fun tmp => neg_trans p1941 tmp n3442)
  have n2131 : ¬ m.v 31 = m.v 229 := (fun tmp => neg_eq_right tmp n2127)
  have p347 : m.v 29 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_trans p407 p1941 tmp)
  have n2118 : ¬ m.v 29 = m.v 231 := (fun tmp => neg_eq_right tmp n2114)
  have p3478 : m.v 38 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_trans p463 p445 tmp)
  have n1979 : ¬ m.v 229 ≤ m.v 38 := (fun tmp => neg_trans p1941 tmp n3479)
  have n2020 : ¬ m.v 39 = m.v 229 := (fun tmp => neg_eq_right tmp n2016)
  have n1860 : ¬ m.v 39 = m.v 239 := (fun tmp => neg_eq_right tmp n1857)
  have p345 : m.v 37 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_trans p447 p1941 tmp)
  have n2007 : ¬ m.v 37 = m.v 231 := (fun tmp => neg_eq_right tmp n2003)
  have n1933 : ¬ m.v 37 = m.v 239 := (fun tmp => neg_eq_right tmp n1929)
  have p675 : m.hi 1326 := Classical.byContradiction (fun tmp => c821 m p636 tmp)
  have p2089 : m.v 30 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_trans p3441 p1941 tmp)
  have p288 : m.hi 231 := Classical.byContradiction (fun tmp => c393 m tmp p373)
  have n2094 : ¬ m.v 30 = m.v 229 := (fun tmp => neg_eq_right tmp n2090)
  have p260 : m.hi 229 := Classical.byContradiction (fun tmp => c364 m tmp p347)
  have p1978 : m.v 38 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_trans p3478 p1941 tmp)
  have n1983 : ¬ m.v 38 = m.v 229 := (fun tmp => neg_eq_right tmp n1979)
  have p799 : m.hi 1838 := Classical.byContradiction (fun tmp => c862 m p675 tmp)
  have n374 : ¬ m.v 231 ≤ m.v 28 := (fun tmp => c394 m p288 tmp)
  have n376 : ¬ m.v 39 ≤ m.v 31 := (fun tmp => c396 m p288 tmp)
  have n378 : ¬ m.v 39 ≤ m.v 28 := (fun tmp => c398 m p288 tmp)
  have p274 : m.hi 230 := Classical.byContradiction (fun tmp => c360 m p260 tmp)
  have n354 : ¬ m.v 29 ≤ m.v 28 := (fun tmp => c371 m p260 tmp)
  have n853 : ¬ m.v 302 ≤ m.v 230 := (fun tmp => c920 m p799 tmp)
  have n855 : ¬ m.v 302 ≤ m.v 229 := (fun tmp => c922 m p799 tmp)
  have n857 : ¬ m.v 238 ≤ m.v 230 := (fun tmp => c924 m p799 tmp)
  have n859 : ¬ m.v 238 ≤ m.v 229 := (fun tmp => c926 m p799 tmp)
  have n861 : ¬ m.v 230 ≤ m.v 229 := (fun tmp => c928 m p799 tmp)
  have n1991 : ¬ m.v 303 ≤ m.v 28 := (fun tmp => neg_trans p866 tmp n374)
  have n2102 : ¬ m.v 239 ≤ m.v 28 := (fun tmp => neg_trans p870 tmp n374)
  have n3368 : ¬ m.v 39 ≤ m.v 29 := (fun tmp => neg_trans tmp p409 n376)
  have n3356 : ¬ m.v 47 ≤ m.v 28 := (fun tmp => neg_trans p445 tmp n378)
  have p302 : m.hi 238 := Classical.byContradiction (fun tmp => c374 m p274 tmp)
  have n361 : ¬ m.v 230 ≤ m.v 28 := (fun tmp => c380 m p274 tmp)
  have n363 : ¬ m.v 38 ≤ m.v 30 := (fun tmp => c382 m p274 tmp)
  have p355 : m.v 28 ≤ m.v 29 := Classical.byContradiction (fun tmp => neg_total tmp n354)
  have p854 : m.v 230 ≤ m.v 302 := Classical.byContradiction (fun tmp => neg_total tmp n853)
  have n1880 : ¬ m.v 302 ≤ m.v 29 := (fun tmp => neg_trans tmp p347 n855)
  have n1843 : ¬ m.v 302 ≤ m.v 30 := (fun tmp => neg_trans tmp p2089 n855)
  have p858 : m.v 230 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_total tmp n857)
  have n1892 : ¬ m.v 238 ≤ m.v 37 := (fun tmp => neg_trans tmp p345 n859)
  have n1855 : ¬ m.v 238 ≤ m.v 38 := (fun tmp => neg_trans tmp p1978 n859)
  have n1868 : ¬ m.v 230 ≤ m.v 46 := (fun tmp => neg_trans tmp p1904 n861)
  have n2077 : ¬ m.v 230 ≤ m.v 29 := (fun tmp => neg_trans tmp p347 n861)
  have n1966 : ¬ m.v 230 ≤ m.v 37 := (fun tmp => neg_trans tmp p345 n861)
  have n1995 : ¬ m.v 28 = m.v 303 := (fun tmp => neg_eq_right tmp n1991)
  have n2106 : ¬ m.v 28 = m.v 239 := (fun tmp => neg_eq_right tmp n2102)
  have n3366 : ¬ m.v 29 = m.v 39 := (fun tmp => neg_eq_right tmp n3368)
  have n3354 : ¬ m.v 28 = m.v 47 := (fun tmp => neg_eq_right tmp n3356)
  have n392 : ¬ m.v 46 ≤ m.v 29 := (fun tmp => c413 m p302 tmp)
  have n394 : ¬ m.v 30 ≤ m.v 29 := (fun tmp => c415 m p302 tmp)
  have n1954 : ¬ m.v 302 ≤ m.v 28 := (fun tmp => neg_trans p854 tmp n361)
  have n2065 : ¬ m.v 238 ≤ m.v 28 := (fun tmp => neg_trans p858 tmp n361)
  have p364 : m.v 30 ≤ m.v 38 := Classical.byContradiction (fun tmp => neg_total tmp n363)
  have n3319 : ¬ m.v 46 ≤ m.v 28 := (fun tmp => neg_trans tmp p355 n392)
  have n1884 : ¬ m.v 29 = m.v 302 := (fun tmp => neg_eq_right tmp n1880)
  have n1847 : ¬ m.v 30 = m.v 302 := (fun tmp => neg_eq_right tmp n1843)
  have n1896 : ¬ m.v 37 = m.v 238 := (fun tmp => neg_eq_right tmp n1892)
  have n1859 : ¬ m.v 38 = m.v 238 := (fun tmp => neg_eq_right tmp n1855)
  have n1872 : ¬ m.v 46 = m.v 230 := (fun tmp => neg_eq_right tmp n1868)
  have n2081 : ¬ m.v 29 = m.v 230 := (fun tmp => neg_eq_right tmp n2077)
  have n1970 : ¬ m.v 37 = m.v 230 := (fun tmp => neg_eq_right tmp n1966)
  have p3378 : m.v 31 = m.v 37 := Classical.byContradiction (fun tmp => c7312 m n1848 n1860 n1873 n1921 n1933 n1946 n1995 n2007 n2020 n2106 n2118 n2131 n3354 n3366 tmp)
  have n1958 : ¬ m.v 28 = m.v 302 := (fun tmp => neg_eq_right tmp n1954)
  have n2069 : ¬ m.v 28 = m.v 238 := (fun tmp => neg_eq_right tmp n2065)
  have n3331 : ¬ m.v 38 ≤ m.v 29 := (fun tmp => neg_trans p364 tmp n394)
  have n3317 : ¬ m.v 28 = m.v 46 := (fun tmp => neg_eq_right tmp n3319)
  have p3379 : m.v 31 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_eq_left p3378 tmp)
  have n3329 : ¬ m.v 29 = m.v 38 := (fun tmp => neg_eq_right tmp n3331)
  have n3343 : ¬ m.v 37 ≤ m.v 30 := (fun tmp => neg_trans p3379 tmp n422)
  have p3341 : m.v 30 = m.v 37 := Classical.byContradiction (fun tmp => c7311 m n1847 n1859 n1872 n1884 n1896 n1909 n1958 n1970 n1983 n2069 n2081 n2094 n3317 n3329 tmp)
  exact neg_eq_right p3341 n3343

theorem c108100 (m : Model) : ¬ m.v 47 ≤ m.v 229 → False := by
  intro n1941
  have p1946 : m.v 47 = m.v 229 := Classical.byContradiction (fun tmp => c108099 m tmp)
  exact neg_eq_left p1946 n1941

theorem c108106 (m : Model) : ¬ m.v 47 ≤ m.v 231 → False := by
  intro n1869
  have p1941 : m.v 47 ≤ m.v 229 := Classical.byContradiction (fun tmp => c108100 m tmp)
  have p874 : m.v 229 ≤ m.v 231 := Classical.byContradiction (fun tmp => c107319 m tmp)
  exact neg_trans p1941 p874 n1869

theorem c108107 (m : Model) : ¬ m.v 47 ≤ m.v 239 → False := by
  intro n399
  have p1941 : m.v 47 ≤ m.v 229 := Classical.byContradiction (fun tmp => c108100 m tmp)
  have p872 : m.v 229 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107318 m tmp)
  exact neg_trans p1941 p872 n399

theorem c108109 (m : Model) : ¬ m.v 157 ≤ m.v 229 → False := by
  intro n730
  have p1941 : m.v 47 ≤ m.v 229 := Classical.byContradiction (fun tmp => c108100 m tmp)
  have p1609 : m.v 157 ≤ m.v 47 := Classical.byContradiction (fun tmp => c107547 m tmp)
  exact neg_trans p1609 p1941 n730

theorem c108121 (m : Model) : ¬ m.hi 239 → False := by
  intro n316
  have p399 : m.v 47 ≤ m.v 239 := Classical.byContradiction (fun tmp => c108107 m tmp)
  exact c421 m n316 p399

theorem c108122 (m : Model) : m.v 239 ≤ m.v 46 → False := by
  intro p2042
  have p399 : m.v 47 ≤ m.v 239 := Classical.byContradiction (fun tmp => c108107 m tmp)
  have n475 : ¬ m.v 47 ≤ m.v 46 := (fun tmp => c107866 m tmp)
  exact neg_trans p399 p2042 n475

theorem c108127 (m : Model) : ¬ m.hi 1253 → False := by
  intro n597
  have p730 : m.v 157 ≤ m.v 229 := Classical.byContradiction (fun tmp => c108109 m tmp)
  exact c785 m n597 p730

theorem c108139 (m : Model) : m.v 239 ≤ m.v 31 → False := by
  intro p400
  have p316 : m.hi 239 := Classical.byContradiction (fun tmp => c108121 m tmp)
  exact c422 m p316 p400

theorem c108140 (m : Model) : m.v 239 ≤ m.v 29 → False := by
  intro p402
  have p316 : m.hi 239 := Classical.byContradiction (fun tmp => c108121 m tmp)
  exact c424 m p316 p402

theorem c108141 (m : Model) : m.v 47 ≤ m.v 31 → False := by
  intro p404
  have p316 : m.hi 239 := Classical.byContradiction (fun tmp => c108121 m tmp)
  exact c426 m p316 p404

theorem c108142 (m : Model) : m.v 47 ≤ m.v 29 → False := by
  intro p406
  have p316 : m.hi 239 := Classical.byContradiction (fun tmp => c108121 m tmp)
  exact c428 m p316 p406

theorem c108144 (m : Model) : m.v 46 = m.v 239 → False := by
  intro p2045
  have n2042 : ¬ m.v 239 ≤ m.v 46 := (fun tmp => c108122 m tmp)
  exact neg_eq_right p2045 n2042

theorem c108152 (m : Model) : ¬ m.hi 1254 → False := by
  intro n610
  have p597 : m.hi 1253 := Classical.byContradiction (fun tmp => c108127 m tmp)
  exact c781 m p597 n610

theorem c108157 (m : Model) : m.v 157 ≤ m.v 156 → False := by
  intro p737
  have p597 : m.hi 1253 := Classical.byContradiction (fun tmp => c108127 m tmp)
  exact c792 m p597 p737

theorem c108175 (m : Model) : m.v 239 ≤ m.v 30 → False := by
  intro p2188
  have n400 : ¬ m.v 239 ≤ m.v 31 := (fun tmp => c108139 m tmp)
  have p423 : m.v 30 ≤ m.v 31 := Classical.byContradiction (fun tmp => c107782 m tmp)
  exact neg_trans p2188 p423 n400

theorem c108179 (m : Model) : m.v 375 ≤ m.v 29 → False := by
  intro p2030
  have n402 : ¬ m.v 239 ≤ m.v 29 := (fun tmp => c108140 m tmp)
  have p891 : m.v 239 ≤ m.v 375 := Classical.byContradiction (fun tmp => c107423 m tmp)
  exact neg_trans p891 p2030 n402

theorem c108180 (m : Model) : m.v 247 ≤ m.v 29 → False := by
  intro p2176
  have n402 : ¬ m.v 239 ≤ m.v 29 := (fun tmp => c108140 m tmp)
  have p895 : m.v 239 ≤ m.v 247 := Classical.byContradiction (fun tmp => c107427 m tmp)
  exact neg_trans p895 p2176 n402

theorem c108181 (m : Model) : ¬ m.v 31 ≤ m.v 47 → False := by
  intro n405
  have n404 : ¬ m.v 47 ≤ m.v 31 := (fun tmp => c108141 m tmp)
  exact neg_total n405 n404

theorem c108183 (m : Model) : m.v 47 ≤ m.v 30 → False := by
  intro p3442
  have n404 : ¬ m.v 47 ≤ m.v 31 := (fun tmp => c108141 m tmp)
  have p423 : m.v 30 ≤ m.v 31 := Classical.byContradiction (fun tmp => c107782 m tmp)
  exact neg_trans p3442 p423 n404

theorem c108188 (m : Model) : m.v 55 ≤ m.v 29 → False := by
  intro p3430
  have n406 : ¬ m.v 47 ≤ m.v 29 := (fun tmp => c108142 m tmp)
  have p472 : m.v 47 ≤ m.v 55 := Classical.byContradiction (fun tmp => c107934 m tmp)
  exact neg_trans p472 p3430 n406

theorem c108217 (m : Model) : ¬ m.hi 1262 → False := by
  intro n636
  have p610 : m.hi 1254 := Classical.byContradiction (fun tmp => c108152 m tmp)
  exact c794 m p610 n636

theorem c108237 (m : Model) : ¬ m.v 156 ≤ m.v 157 → False := by
  intro n738
  have n737 : ¬ m.v 157 ≤ m.v 156 := (fun tmp => c108157 m tmp)
  exact neg_total n738 n737

theorem c108269 (m : Model) : m.v 30 = m.v 239 → False := by
  intro p2192
  have n2188 : ¬ m.v 239 ≤ m.v 30 := (fun tmp => c108175 m tmp)
  exact neg_eq_right p2192 n2188

theorem c108275 (m : Model) : m.v 29 = m.v 375 → False := by
  intro p2033
  have n2030 : ¬ m.v 375 ≤ m.v 29 := (fun tmp => c108179 m tmp)
  exact neg_eq_right p2033 n2030

theorem c108276 (m : Model) : m.v 29 = m.v 247 → False := by
  intro p2180
  have n2176 : ¬ m.v 247 ≤ m.v 29 := (fun tmp => c108180 m tmp)
  exact neg_eq_right p2180 n2176

theorem c108279 (m : Model) : ¬ m.v 31 ≤ m.v 229 → False := by
  intro n2126
  have p405 : m.v 31 ≤ m.v 47 := Classical.byContradiction (fun tmp => c108181 m tmp)
  have p1941 : m.v 47 ≤ m.v 229 := Classical.byContradiction (fun tmp => c108100 m tmp)
  exact neg_trans p405 p1941 n2126

theorem c108280 (m : Model) : ¬ m.v 31 ≤ m.v 231 → False := by
  intro n373
  have p405 : m.v 31 ≤ m.v 47 := Classical.byContradiction (fun tmp => c108181 m tmp)
  have p1869 : m.v 47 ≤ m.v 231 := Classical.byContradiction (fun tmp => c108106 m tmp)
  exact neg_trans p405 p1869 n373

theorem c108284 (m : Model) : m.v 30 = m.v 47 → False := by
  intro p3440
  have n3442 : ¬ m.v 47 ≤ m.v 30 := (fun tmp => c108183 m tmp)
  exact neg_eq_right p3440 n3442

theorem c108297 (m : Model) : m.v 29 = m.v 55 → False := by
  intro p3428
  have n3430 : ¬ m.v 55 ≤ m.v 29 := (fun tmp => c108188 m tmp)
  exact neg_eq_right p3428 n3430

theorem c108339 (m : Model) : ¬ m.hi 1326 → False := by
  intro n675
  have p636 : m.hi 1262 := Classical.byContradiction (fun tmp => c108217 m tmp)
  exact c821 m p636 n675

theorem c108374 (m : Model) : ¬ m.v 156 ≤ m.v 23 → False := by
  intro n1940
  have p738 : m.v 156 ≤ m.v 157 := Classical.byContradiction (fun tmp => c108237 m tmp)
  have p2014 : m.v 157 ≤ m.v 23 := Classical.byContradiction (fun tmp => c107300 m tmp)
  exact neg_trans p738 p2014 n1940

theorem c108411 (m : Model) : ¬ m.hi 231 → False := by
  intro n288
  have p373 : m.v 31 ≤ m.v 231 := Classical.byContradiction (fun tmp => c108280 m tmp)
  exact c393 m n288 p373

theorem c108436 (m : Model) : ¬ m.hi 1838 → False := by
  intro n799
  have p675 : m.hi 1326 := Classical.byContradiction (fun tmp => c108339 m tmp)
  exact c862 m p675 n799

theorem c108461 (m : Model) : m.outer 231 → False := by
  intro p1938
  have p1940 : m.v 156 ≤ m.v 23 := Classical.byContradiction (fun tmp => c108374 m tmp)
  have p1946 : m.v 47 = m.v 229 := Classical.byContradiction (fun tmp => c108099 m tmp)
  exact c3483 m p1946 p1938 p1940

theorem c108470 (m : Model) : m.v 39 ≤ m.v 31 → False := by
  intro p376
  have p288 : m.hi 231 := Classical.byContradiction (fun tmp => c108411 m tmp)
  exact c396 m p288 p376

theorem c108479 (m : Model) : m.v 302 ≤ m.v 230 → False := by
  intro p853
  have p799 : m.hi 1838 := Classical.byContradiction (fun tmp => c108436 m tmp)
  exact c920 m p799 p853

theorem c108481 (m : Model) : m.v 238 ≤ m.v 230 → False := by
  intro p857
  have p799 : m.hi 1838 := Classical.byContradiction (fun tmp => c108436 m tmp)
  exact c924 m p799 p857

theorem c108482 (m : Model) : m.v 238 ≤ m.v 229 → False := by
  intro p859
  have p799 : m.hi 1838 := Classical.byContradiction (fun tmp => c108436 m tmp)
  exact c926 m p799 p859

theorem c108511 (m : Model) : m.v 230 ≤ m.v 55 → False := by
  intro p1944
  have n1938 : ¬ m.outer 231 := (fun tmp => c108461 m tmp)
  have p1946 : m.v 47 = m.v 229 := Classical.byContradiction (fun tmp => c108099 m tmp)
  exact c3486 m p1946 n1938 p1944

theorem c108559 (m : Model) : ¬ m.v 230 ≤ m.v 302 → False := by
  intro n854
  have n853 : ¬ m.v 302 ≤ m.v 230 := (fun tmp => c108479 m tmp)
  exact neg_total n854 n853

theorem c108570 (m : Model) : ¬ m.v 230 ≤ m.v 238 → False := by
  intro n858
  have n857 : ¬ m.v 238 ≤ m.v 230 := (fun tmp => c108481 m tmp)
  exact neg_total n858 n857

theorem c108573 (m : Model) : m.v 238 ≤ m.v 47 → False := by
  intro p2055
  have n859 : ¬ m.v 238 ≤ m.v 229 := (fun tmp => c108482 m tmp)
  have p1941 : m.v 47 ≤ m.v 229 := Classical.byContradiction (fun tmp => c108100 m tmp)
  exact neg_trans p2055 p1941 n859

theorem c108575 (m : Model) : m.v 238 ≤ m.v 31 → False := by
  intro p2201
  have n859 : ¬ m.v 238 ≤ m.v 229 := (fun tmp => c108482 m tmp)
  have p2126 : m.v 31 ≤ m.v 229 := Classical.byContradiction (fun tmp => c108279 m tmp)
  exact neg_trans p2201 p2126 n859

theorem c108601 (m : Model) : m.v 239 ≤ m.v 55 → False := by
  intro p1981
  have n1944 : ¬ m.v 230 ≤ m.v 55 := (fun tmp => c108511 m tmp)
  have p3484 : m.v 230 ≤ m.v 239 := Classical.byContradiction (fun tmp => c107436 m tmp)
  exact neg_trans p3484 p1981 n1944

theorem c108603 (m : Model) : m.v 302 ≤ m.v 55 → False := by
  intro p2129
  have n1944 : ¬ m.v 230 ≤ m.v 55 := (fun tmp => c108511 m tmp)
  have p854 : m.v 230 ≤ m.v 302 := Classical.byContradiction (fun tmp => c108559 m tmp)
  exact neg_trans p854 p2129 n1944

theorem c108604 (m : Model) : m.v 238 ≤ m.v 55 → False := by
  intro p2018
  have n1944 : ¬ m.v 230 ≤ m.v 55 := (fun tmp => c108511 m tmp)
  have p858 : m.v 230 ≤ m.v 238 := Classical.byContradiction (fun tmp => c108570 m tmp)
  exact neg_trans p858 p2018 n1944

theorem c108726 (m : Model) : m.v 47 = m.v 238 → False := by
  intro p2058
  have n2055 : ¬ m.v 238 ≤ m.v 47 := (fun tmp => c108573 m tmp)
  exact neg_eq_right p2058 n2055

theorem c108727 (m : Model) : m.v 31 = m.v 238 → False := by
  intro p2205
  have n2201 : ¬ m.v 238 ≤ m.v 31 := (fun tmp => c108575 m tmp)
  exact neg_eq_right p2205 n2201

theorem c108764 (m : Model) : m.v 55 = m.v 239 → False := by
  intro p1984
  have n1981 : ¬ m.v 239 ≤ m.v 55 := (fun tmp => c108601 m tmp)
  exact neg_eq_right p1984 n1981

theorem c108771 (m : Model) : ¬ m.v 39 = m.v 46 → False := by
  intro n3489
  have n2129 : ¬ m.v 302 ≤ m.v 55 := (fun tmp => c108603 m tmp)
  have p316 : m.hi 239 := Classical.byContradiction (fun tmp => c108121 m tmp)
  exact c107507 m n2129 n3489 p316

theorem c108772 (m : Model) : m.v 55 = m.v 238 → False := by
  intro p2021
  have n2018 : ¬ m.v 238 ≤ m.v 55 := (fun tmp => c108604 m tmp)
  exact neg_eq_right p2021 n2018

theorem c108875 (m : Model) : ¬ m.v 39 ≤ m.v 46 → False := by
  intro n3490
  have p3489 : m.v 39 = m.v 46 := Classical.byContradiction (fun tmp => c108771 m tmp)
  exact neg_eq_left p3489 n3490

theorem c108880 (m : Model) : ¬ m.v 31 = m.v 46 → False := by
  intro n3452
  have n2021 : ¬ m.v 55 = m.v 238 := (fun tmp => c108772 m tmp)
  have n2205 : ¬ m.v 31 = m.v 238 := (fun tmp => c108727 m tmp)
  have n2045 : ¬ m.v 46 = m.v 239 := (fun tmp => c108144 m tmp)
  have n3440 : ¬ m.v 30 = m.v 47 := (fun tmp => c108284 m tmp)
  have n2058 : ¬ m.v 47 = m.v 238 := (fun tmp => c108726 m tmp)
  have n2180 : ¬ m.v 29 = m.v 247 := (fun tmp => c108276 m tmp)
  have n1959 : ¬ m.v 31 = m.v 375 := (fun tmp => c107883 m tmp)
  have n2192 : ¬ m.v 30 = m.v 239 := (fun tmp => c108269 m tmp)
  have n2033 : ¬ m.v 29 = m.v 375 := (fun tmp => c108275 m tmp)
  have n3428 : ¬ m.v 29 = m.v 55 := (fun tmp => c108297 m tmp)
  have n1971 : ¬ m.v 47 = m.v 247 := (fun tmp => c107945 m tmp)
  have n2008 : ¬ m.v 46 = m.v 247 := (fun tmp => c107948 m tmp)
  have n1996 : ¬ m.v 30 = m.v 375 := (fun tmp => c107887 m tmp)
  have n1984 : ¬ m.v 55 = m.v 239 := (fun tmp => c108764 m tmp)
  exact c7314 m n1959 n1971 n1984 n1996 n2008 n2021 n2033 n2045 n2058 n2180 n2192 n2205 n3428 n3440 n3452

theorem c108940 (m : Model) : m.v 46 ≤ m.v 31 → False := by
  intro p3454
  have p3490 : m.v 39 ≤ m.v 46 := Classical.byContradiction (fun tmp => c108875 m tmp)
  have n376 : ¬ m.v 39 ≤ m.v 31 := (fun tmp => c108470 m tmp)
  exact neg_trans p3490 p3454 n376

theorem c108945 (m : Model) : False := by
  have p3452 : m.v 31 = m.v 46 := Classical.byContradiction (fun tmp => c108880 m tmp)
  have n3454 : ¬ m.v 46 ≤ m.v 31 := (fun tmp => c108940 m tmp)
  exact neg_eq_right p3452 n3454


end RectangularCircumradii.Signed.Eight
