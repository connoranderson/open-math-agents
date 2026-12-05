import EightR17

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c99867 (m : Model) : m.v 111 ≤ m.v 119 → m.v 111 = m.v 231 → m.v 87 = m.v 101 → False := by
  intro p722 p2613 p3240
  have p3234 : m.v 87 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_eq_left p3240 tmp)
  have n259 : ¬ m.hi 677 := (fun tmp => c99843 m tmp p3240)
  have n532 : ¬ m.v 85 ≤ m.v 101 := (fun tmp => c564 m n259 tmp)
  have p531 : m.v 101 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n532 tmp)
  have p583 : m.v 87 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p3234 p531 tmp)
  have n315 : ¬ m.hi 687 := (fun tmp => c624 m tmp p583)
  have n580 : ¬ m.v 87 ≤ m.v 111 := (fun tmp => c621 m n315 tmp)
  have p579 : m.v 111 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n580 tmp)
  have p697 : m.v 111 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p579 p3234 tmp)
  have n437 : ¬ m.hi 815 := (fun tmp => c750 m tmp p697)
  have n396 : ¬ m.hi 751 := (fun tmp => c698 m tmp n437)
  have n651 : ¬ m.v 111 ≤ m.v 239 := (fun tmp => c701 m n396 tmp)
  have p650 : m.v 239 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n651 tmp)
  have p2609 : m.v 111 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_eq_left p2613 tmp)
  have p869 : m.v 239 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_trans p650 p2609 tmp)
  have n812 : ¬ m.hi 1839 := (fun tmp => c937 m tmp p869)
  have n688 : ¬ m.hi 1327 := (fun tmp => c876 m tmp n812)
  have n649 : ¬ m.hi 1263 := (fun tmp => c835 m tmp n688)
  have n623 : ¬ m.hi 1255 := (fun tmp => c808 m tmp n649)
  have n610 : ¬ m.hi 1254 := (fun tmp => c795 m tmp n623)
  have n742 : ¬ m.v 158 ≤ m.v 230 := (fun tmp => c799 m n610 tmp)
  have n636 : ¬ m.hi 1262 := (fun tmp => c822 m tmp n649)
  have n774 : ¬ m.v 157 ≤ m.v 158 := (fun tmp => c834 m n636 tmp)
  have p773 : m.v 158 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_total n774 tmp)
  have n3186 : ¬ m.v 157 ≤ m.v 230 := (fun tmp => neg_trans p773 tmp n742)
  have n3191 : ¬ m.v 157 = m.v 230 := (fun tmp => neg_eq_left tmp n3186)
  have n746 : ¬ m.v 158 ≤ m.v 166 := (fun tmp => c803 m n610 tmp)
  have n3334 : ¬ m.v 157 ≤ m.v 166 := (fun tmp => neg_trans p773 tmp n746)
  have n3339 : ¬ m.v 157 = m.v 166 := (fun tmp => neg_eq_left tmp n3334)
  have n799 : ¬ m.hi 1838 := (fun tmp => c917 m tmp n812)
  have n858 : ¬ m.v 230 ≤ m.v 238 := (fun tmp => c925 m n799 tmp)
  have p857 : m.v 238 ≤ m.v 230 := Classical.byContradiction (fun tmp => neg_total n858 tmp)
  have n744 : ¬ m.v 156 ≤ m.v 230 := (fun tmp => c801 m n610 tmp)
  have n3174 : ¬ m.v 156 ≤ m.v 238 := (fun tmp => neg_trans tmp p857 n744)
  have n3179 : ¬ m.v 156 = m.v 238 := (fun tmp => neg_eq_left tmp n3174)
  have n597 : ¬ m.hi 1253 := (fun tmp => c781 m tmp n610)
  have n738 : ¬ m.v 156 ≤ m.v 157 := (fun tmp => c793 m n597 tmp)
  have p737 : m.v 157 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n738 tmp)
  have n752 : ¬ m.v 167 ≤ m.v 231 := (fun tmp => c810 m n623 tmp)
  have n824 : ¬ m.v 165 ≤ m.v 167 := (fun tmp => c889 m n688 tmp)
  have p823 : m.v 167 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_total n824 tmp)
  have n3112 : ¬ m.v 165 ≤ m.v 231 := (fun tmp => neg_trans p823 tmp n752)
  have p3113 : m.v 231 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_total n3112 tmp)
  have p2459 : m.v 111 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_trans p2609 p3113 tmp)
  have n740 : ¬ m.v 166 ≤ m.v 230 := (fun tmp => c797 m n610 tmp)
  have n675 : ¬ m.hi 1326 := (fun tmp => c863 m tmp n688)
  have n811 : ¬ m.v 165 ≤ m.v 166 := (fun tmp => c875 m n675 tmp)
  have p810 : m.v 166 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_total n811 tmp)
  have n3075 : ¬ m.v 165 ≤ m.v 230 := (fun tmp => neg_trans p810 tmp n740)
  have n3080 : ¬ m.v 165 = m.v 230 := (fun tmp => neg_eq_left tmp n3075)
  have n764 : ¬ m.v 174 ≤ m.v 238 := (fun tmp => c824 m n636 tmp)
  have n809 : ¬ m.v 165 ≤ m.v 174 := (fun tmp => c873 m n675 tmp)
  have p808 : m.v 174 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_total n809 tmp)
  have n3001 : ¬ m.v 165 ≤ m.v 238 := (fun tmp => neg_trans p808 tmp n764)
  have n3006 : ¬ m.v 165 = m.v 238 := (fun tmp => neg_eq_left tmp n3001)
  have n748 : ¬ m.v 156 ≤ m.v 166 := (fun tmp => c805 m n610 tmp)
  have n807 : ¬ m.v 166 ≤ m.v 174 := (fun tmp => c871 m n675 tmp)
  have p806 : m.v 174 ≤ m.v 166 := Classical.byContradiction (fun tmp => neg_total n807 tmp)
  have n3322 : ¬ m.v 156 ≤ m.v 174 := (fun tmp => neg_trans tmp p806 n748)
  have n3327 : ¬ m.v 156 = m.v 174 := (fun tmp => neg_eq_left tmp n3322)
  have n803 : ¬ m.v 166 ≤ m.v 302 := (fun tmp => c867 m n675 tmp)
  have p802 : m.v 302 ≤ m.v 166 := Classical.byContradiction (fun tmp => neg_total n803 tmp)
  have n3063 : ¬ m.v 156 ≤ m.v 302 := (fun tmp => neg_trans tmp p802 n748)
  have n3068 : ¬ m.v 156 = m.v 302 := (fun tmp => neg_eq_left tmp n3063)
  have n754 : ¬ m.v 159 ≤ m.v 231 := (fun tmp => c812 m n623 tmp)
  have p753 : m.v 231 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total n754 tmp)
  have p2276 : m.v 111 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_trans p2609 p753 tmp)
  have n768 : ¬ m.v 157 ≤ m.v 238 := (fun tmp => c828 m n636 tmp)
  have n852 : ¬ m.v 238 ≤ m.v 302 := (fun tmp => c919 m n799 tmp)
  have p851 : m.v 302 ≤ m.v 238 := Classical.byContradiction (fun tmp => neg_total n852 tmp)
  have n2989 : ¬ m.v 157 ≤ m.v 302 := (fun tmp => neg_trans tmp p851 n768)
  have n2994 : ¬ m.v 157 = m.v 302 := (fun tmp => neg_eq_left tmp n2989)
  have n766 : ¬ m.v 158 ≤ m.v 238 := (fun tmp => c826 m n636 tmp)
  have n2952 : ¬ m.v 158 ≤ m.v 302 := (fun tmp => neg_trans tmp p851 n766)
  have n2957 : ¬ m.v 158 = m.v 302 := (fun tmp => neg_eq_left tmp n2952)
  have n776 : ¬ m.v 175 ≤ m.v 239 := (fun tmp => c838 m n649 tmp)
  have p775 : m.v 239 ≤ m.v 175 := Classical.byContradiction (fun tmp => neg_total n776 tmp)
  have n820 : ¬ m.v 167 ≤ m.v 175 := (fun tmp => c885 m n688 tmp)
  have p819 : m.v 175 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total n820 tmp)
  have p2967 : m.v 239 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_trans p775 p819 tmp)
  have n2969 : ¬ m.v 166 = m.v 238 := (fun tmp => c5971 m tmp p2967)
  have n574 : ¬ m.v 111 ≤ m.v 175 := (fun tmp => c615 m n315 tmp)
  have p573 : m.v 175 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n574 tmp)
  have p2979 : m.v 175 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_trans p573 p2609 tmp)
  have n874 : ¬ m.v 229 ≤ m.v 231 := (fun tmp => c942 m n812 tmp)
  have p873 : m.v 231 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_total n874 tmp)
  have p3051 : m.v 175 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_trans p2979 p873 tmp)
  have p2681 : m.v 111 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_trans p2609 p873 tmp)
  have n2611 : ¬ m.v 85 = m.v 156 := (fun tmp => c5119 m tmp p2613)
  have n534 : ¬ m.v 84 ≤ m.v 101 := (fun tmp => c566 m n259 tmp)
  have p533 : m.v 101 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n534 tmp)
  have p559 : m.v 87 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3234 p533 tmp)
  have n287 : ¬ m.hi 679 := (fun tmp => c596 m tmp p559)
  have n550 : ¬ m.v 103 ≤ m.v 167 := (fun tmp => c587 m n287 tmp)
  have p549 : m.v 167 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n550 tmp)
  have n369 : ¬ m.hi 743 := (fun tmp => c669 m tmp n396)
  have n631 : ¬ m.v 95 ≤ m.v 103 := (fun tmp => c677 m n369 tmp)
  have p630 : m.v 103 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n631 tmp)
  have p2227 : m.v 167 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_trans p549 p630 tmp)
  have n2228 : ¬ m.v 93 = m.v 165 := (fun tmp => c4166 m tmp p2227)
  have n556 : ¬ m.v 87 ≤ m.v 103 := (fun tmp => c593 m n287 tmp)
  have p555 : m.v 103 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n556 tmp)
  have n625 : ¬ m.v 103 ≤ m.v 231 := (fun tmp => c671 m n369 tmp)
  have p624 : m.v 231 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n625 tmp)
  have p2215 : m.v 231 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_trans p624 p555 tmp)
  have n2216 : ¬ m.v 85 = m.v 229 := (fun tmp => c4140 m tmp p2215)
  have n356 : ¬ m.hi 742 := (fun tmp => c655 m tmp n369)
  have n343 : ¬ m.hi 741 := (fun tmp => c640 m tmp n356)
  have n605 : ¬ m.v 93 ≤ m.v 101 := (fun tmp => c648 m n343 tmp)
  have p604 : m.v 101 ≤ m.v 93 := Classical.byContradiction (fun tmp => neg_total n605 tmp)
  have n657 : ¬ m.v 95 ≤ m.v 111 := (fun tmp => c707 m n396 tmp)
  have p656 : m.v 111 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n657 tmp)
  have p2264 : m.v 175 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_trans p573 p656 tmp)
  have n2265 : ¬ m.v 92 = m.v 165 := (fun tmp => c4256 m tmp p2264)
  have p2252 : m.v 239 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_trans p650 p579 tmp)
  have n2253 : ¬ m.v 84 = m.v 229 := (fun tmp => c4230 m tmp p2252)
  have n696 : ¬ m.v 103 ≤ m.v 111 := (fun tmp => c749 m n437 tmp)
  have p695 : m.v 111 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n696 tmp)
  have p2375 : m.v 175 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_trans p573 p695 tmp)
  have n2376 : ¬ m.v 92 = m.v 157 := (fun tmp => c4526 m tmp p2375)
  have n690 : ¬ m.v 111 ≤ m.v 303 := (fun tmp => c743 m n437 tmp)
  have p689 : m.v 303 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n690 tmp)
  have p2363 : m.v 303 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_trans p689 p579 tmp)
  have n2364 : ¬ m.v 83 = m.v 229 := (fun tmp => c4500 m tmp p2363)
  have n220 : ¬ m.hi 669 := (fun tmp => c514 m tmp n259)
  have n492 : ¬ m.v 85 ≤ m.v 157 := (fun tmp => c519 m n220 tmp)
  have n536 : ¬ m.v 84 ≤ m.v 85 := (fun tmp => c568 m n259 tmp)
  have p535 : m.v 85 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n536 tmp)
  have n2592 : ¬ m.v 84 ≤ m.v 157 := (fun tmp => neg_trans p535 tmp n492)
  have n2598 : ¬ m.v 84 = m.v 157 := (fun tmp => neg_eq_left tmp n2592)
  have n496 : ¬ m.v 85 ≤ m.v 93 := (fun tmp => c523 m n220 tmp)
  have n2962 : ¬ m.v 84 ≤ m.v 93 := (fun tmp => neg_trans p535 tmp n496)
  have n2968 : ¬ m.v 84 = m.v 93 := (fun tmp => neg_eq_left tmp n2962)
  have n500 : ¬ m.v 83 ≤ m.v 85 := (fun tmp => c527 m n220 tmp)
  have n2950 : ¬ m.v 83 ≤ m.v 101 := (fun tmp => neg_trans tmp p531 n500)
  have n2956 : ¬ m.v 83 = m.v 101 := (fun tmp => neg_eq_left tmp n2950)
  have n528 : ¬ m.v 85 ≤ m.v 165 := (fun tmp => c560 m n259 tmp)
  have p527 : m.v 165 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n528 tmp)
  have n2580 : ¬ m.v 83 ≤ m.v 165 := (fun tmp => neg_trans tmp p527 n500)
  have n2586 : ¬ m.v 83 = m.v 165 := (fun tmp => neg_eq_left tmp n2580)
  have p464 : m.hi 887 := Classical.byContradiction (fun tmp => c776 m tmp p722)
  have p714 : m.hi 1399 := Classical.byContradiction (fun tmp => c768 m p464 tmp)
  have n725 : ¬ m.v 111 ≤ m.v 110 := (fun tmp => c779 m p464 tmp)
  have n849 : ¬ m.v 175 ≤ m.v 174 := (fun tmp => c915 m p714 tmp)
  have p726 : m.v 110 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total tmp n725)
  have n2645 : ¬ m.v 229 ≤ m.v 110 := (fun tmp => neg_trans p2681 tmp n725)
  have n2423 : ¬ m.v 165 ≤ m.v 110 := (fun tmp => neg_trans p2459 tmp n725)
  have n3015 : ¬ m.v 229 ≤ m.v 174 := (fun tmp => neg_trans p3051 tmp n849)
  have p2644 : m.v 110 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_trans p726 p2681 tmp)
  have n3019 : ¬ m.v 174 = m.v 229 := (fun tmp => neg_eq_right tmp n3015)
  have p2279 : m.v 110 = m.v 158 := Classical.byContradiction (fun tmp => c99866 m tmp p722 p2613 p3240)
  have p2275 : m.v 158 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_eq_right p2279 tmp)
  have n2278 : ¬ m.v 101 = m.v 156 := (fun tmp => c4308 m tmp p2279)
  have n2271 : ¬ m.outer 669 := (fun tmp => c4295 m p2279 tmp p2276)
  have n2385 : ¬ m.v 110 ≤ m.v 166 := (fun tmp => neg_trans p2275 tmp n746)
  have n3200 : ¬ m.v 229 ≤ m.v 158 := (fun tmp => neg_trans tmp p2275 n2645)
  have n3348 : ¬ m.v 165 ≤ m.v 158 := (fun tmp => neg_trans tmp p2275 n2423)
  have n2272 : ¬ m.v 101 ≤ m.v 156 := (fun tmp => c4294 m p2279 n2271 tmp)
  have n3089 : ¬ m.v 229 ≤ m.v 166 := (fun tmp => neg_trans p2644 tmp n2385)
  have n3204 : ¬ m.v 158 = m.v 229 := (fun tmp => neg_eq_right tmp n3200)
  have n3352 : ¬ m.v 158 = m.v 165 := (fun tmp => neg_eq_right tmp n3348)
  have n2383 : ¬ m.v 93 ≤ m.v 156 := (fun tmp => neg_trans p604 tmp n2272)
  have n2235 : ¬ m.v 101 ≤ m.v 157 := (fun tmp => neg_trans tmp p737 n2272)
  have n3093 : ¬ m.v 166 = m.v 229 := (fun tmp => neg_eq_right tmp n3089)
  have n2389 : ¬ m.v 93 = m.v 156 := (fun tmp => neg_eq_left tmp n2383)
  have n2241 : ¬ m.v 101 = m.v 157 := (fun tmp => neg_eq_left tmp n2235)
  have p2982 : m.v 174 = m.v 230 := Classical.byContradiction (fun tmp => c7331 m n2957 n2969 tmp n2994 n3006 n3019 n3068 n3080 n3093 n3179 n3191 n3204 n3327 n3339 n3352)
  have p2981 : m.v 85 = m.v 92 := Classical.byContradiction (fun tmp => c7316 m n2216 n2228 n2241 n2253 n2265 n2278 n2364 n2376 n2389 n2586 n2598 n2611 n2956 n2968 tmp)
  exact c6018 m p2981 p2982

theorem c99869 (m : Model) : m.v 159 ≤ m.v 230 → ¬ m.v 157 = m.v 231 → ¬ m.v 157 = m.v 167 → ¬ m.v 156 = m.v 175 → ¬ m.v 156 = m.v 239 → ¬ m.v 156 = m.v 303 → ¬ m.v 165 = m.v 231 → ¬ m.v 165 = m.v 239 → ¬ m.v 167 = m.v 239 → ¬ m.v 165 ≤ m.v 230 → ¬ m.v 159 = m.v 303 → ¬ m.v 157 = m.v 303 → ¬ m.v 159 ≤ m.v 167 → ¬ m.v 175 = m.v 229 → m.v 230 ≤ m.v 229 → ¬ m.v 175 = m.v 231 → ¬ m.v 159 = m.v 229 → False := by
  intro p3273 n3228 n3376 n3364 n3216 n3105 n3117 n3043 n2970 n3075 n2958 n3031 n758 n3056 p861 n2983 n3241
  have n3163 : ¬ m.v 230 ≤ m.v 167 := (fun tmp => neg_trans p3273 tmp n758)
  have n3385 : ¬ m.v 165 ≤ m.v 159 := (fun tmp => neg_trans tmp p3273 n3075)
  have n3126 : ¬ m.v 229 ≤ m.v 167 := (fun tmp => neg_trans p861 tmp n3163)
  have n3389 : ¬ m.v 159 = m.v 165 := (fun tmp => neg_eq_right tmp n3385)
  have n3130 : ¬ m.v 167 = m.v 229 := (fun tmp => neg_eq_right tmp n3126)
  exact c7332 m n2958 n2970 n2983 n3031 n3043 n3056 n3105 n3117 n3130 n3216 n3228 n3241 n3364 n3376 n3389

theorem c99870 (m : Model) : m.v 111 = m.v 231 → m.v 87 = m.v 101 → False := by
  intro p2613 p3240
  have p3234 : m.v 87 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_eq_left p3240 tmp)
  have n259 : ¬ m.hi 677 := (fun tmp => c99843 m tmp p3240)
  have n534 : ¬ m.v 84 ≤ m.v 101 := (fun tmp => c566 m n259 tmp)
  have p533 : m.v 101 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n534 tmp)
  have p559 : m.v 87 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3234 p533 tmp)
  have n287 : ¬ m.hi 679 := (fun tmp => c596 m tmp p559)
  have n556 : ¬ m.v 87 ≤ m.v 103 := (fun tmp => c593 m n287 tmp)
  have p555 : m.v 103 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n556 tmp)
  have n329 : ¬ m.hi 695 := (fun tmp => c99857 m tmp p3240)
  have n596 : ¬ m.v 86 ≤ m.v 87 := (fun tmp => c638 m n329 tmp)
  have n3258 : ¬ m.v 86 ≤ m.v 103 := (fun tmp => neg_trans tmp p555 n596)
  have n3264 : ¬ m.v 86 = m.v 103 := (fun tmp => neg_eq_left tmp n3258)
  have n552 : ¬ m.v 87 ≤ m.v 167 := (fun tmp => c589 m n287 tmp)
  have p551 : m.v 167 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n552 tmp)
  have n2888 : ¬ m.v 86 ≤ m.v 167 := (fun tmp => neg_trans tmp p551 n596)
  have n2894 : ¬ m.v 86 = m.v 167 := (fun tmp => neg_eq_left tmp n2888)
  have n220 : ¬ m.hi 669 := (fun tmp => c514 m tmp n259)
  have n500 : ¬ m.v 83 ≤ m.v 85 := (fun tmp => c527 m n220 tmp)
  have p499 : m.v 85 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total n500 tmp)
  have n532 : ¬ m.v 85 ≤ m.v 101 := (fun tmp => c564 m n259 tmp)
  have p531 : m.v 101 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n532 tmp)
  have p2951 : m.v 101 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p531 p499 tmp)
  have p523 : m.v 87 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p3234 p2951 tmp)
  have n246 : ¬ m.hi 671 := (fun tmp => c553 m tmp p523)
  have n520 : ¬ m.v 87 ≤ m.v 95 := (fun tmp => c550 m n246 tmp)
  have p519 : m.v 95 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n520 tmp)
  have n3147 : ¬ m.v 86 ≤ m.v 95 := (fun tmp => neg_trans tmp p519 n596)
  have n3153 : ¬ m.v 86 = m.v 95 := (fun tmp => neg_eq_left tmp n3147)
  have n516 : ¬ m.v 87 ≤ m.v 159 := (fun tmp => c546 m n246 tmp)
  have p515 : m.v 159 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n516 tmp)
  have n2777 : ¬ m.v 86 ≤ m.v 159 := (fun tmp => neg_trans tmp p515 n596)
  have n2783 : ¬ m.v 86 = m.v 159 := (fun tmp => neg_eq_left tmp n2777)
  have p583 : m.v 87 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p3234 p531 tmp)
  have n315 : ¬ m.hi 687 := (fun tmp => c624 m tmp p583)
  have n580 : ¬ m.v 87 ≤ m.v 111 := (fun tmp => c621 m n315 tmp)
  have p579 : m.v 111 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n580 tmp)
  have p697 : m.v 111 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p579 p3234 tmp)
  have n437 : ¬ m.hi 815 := (fun tmp => c750 m tmp p697)
  have n396 : ¬ m.hi 751 := (fun tmp => c698 m tmp n437)
  have n369 : ¬ m.hi 743 := (fun tmp => c669 m tmp n396)
  have n356 : ¬ m.hi 742 := (fun tmp => c655 m tmp n369)
  have n343 : ¬ m.hi 741 := (fun tmp => c640 m tmp n356)
  have n607 : ¬ m.v 92 ≤ m.v 101 := (fun tmp => c650 m n343 tmp)
  have p606 : m.v 101 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_total n607 tmp)
  have p3049 : m.v 87 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_trans p3234 p606 tmp)
  have n592 : ¬ m.v 87 ≤ m.v 119 := (fun tmp => c634 m n329 tmp)
  have n3394 : ¬ m.v 92 ≤ m.v 119 := (fun tmp => neg_trans p3049 tmp n592)
  have n3400 : ¬ m.v 92 = m.v 119 := (fun tmp => neg_eq_left tmp n3394)
  have n3246 : ¬ m.v 84 ≤ m.v 119 := (fun tmp => neg_trans p559 tmp n592)
  have n3252 : ¬ m.v 84 = m.v 119 := (fun tmp => neg_eq_left tmp n3246)
  have n3135 : ¬ m.v 83 ≤ m.v 119 := (fun tmp => neg_trans p523 tmp n592)
  have n3141 : ¬ m.v 83 = m.v 119 := (fun tmp => neg_eq_left tmp n3135)
  have p591 : m.v 119 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n592 tmp)
  have p3469 : m.v 119 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p591 p3234 tmp)
  have p3395 : m.v 119 ≤ m.v 92 := Classical.byContradiction (fun tmp => neg_trans p591 p3049 tmp)
  have p3284 : m.v 119 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p591 p583 tmp)
  have p3247 : m.v 119 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p591 p559 tmp)
  have n588 : ¬ m.v 87 ≤ m.v 183 := (fun tmp => c630 m n329 tmp)
  have n2876 : ¬ m.v 84 ≤ m.v 183 := (fun tmp => neg_trans p559 tmp n588)
  have n2882 : ¬ m.v 84 = m.v 183 := (fun tmp => neg_eq_left tmp n2876)
  have n2765 : ¬ m.v 83 ≤ m.v 183 := (fun tmp => neg_trans p523 tmp n588)
  have n2771 : ¬ m.v 83 = m.v 183 := (fun tmp => neg_eq_left tmp n2765)
  have n594 : ¬ m.v 86 ≤ m.v 119 := (fun tmp => c636 m n329 tmp)
  have p593 : m.v 119 ≤ m.v 86 := Classical.byContradiction (fun tmp => neg_total n594 tmp)
  have n586 : ¬ m.v 119 ≤ m.v 183 := (fun tmp => c628 m n329 tmp)
  have p585 : m.v 183 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_total n586 tmp)
  have n605 : ¬ m.v 93 ≤ m.v 101 := (fun tmp => c648 m n343 tmp)
  have n3124 : ¬ m.v 93 ≤ m.v 87 := (fun tmp => neg_trans tmp p3234 n605)
  have n3129 : ¬ m.v 87 = m.v 93 := (fun tmp => neg_eq_right tmp n3124)
  have p3235 : m.v 101 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_eq_right p3240 tmp)
  have n273 : ¬ m.hi 678 := (fun tmp => c571 m tmp n287)
  have n538 : ¬ m.v 102 ≤ m.v 166 := (fun tmp => c573 m n273 tmp)
  have p537 : m.v 166 ≤ m.v 102 := Classical.byContradiction (fun tmp => neg_total n538 tmp)
  have n424 : ¬ m.hi 814 := (fun tmp => c727 m tmp n437)
  have n687 : ¬ m.v 101 ≤ m.v 102 := (fun tmp => c739 m n424 tmp)
  have n2483 : ¬ m.v 101 ≤ m.v 166 := (fun tmp => neg_trans tmp p537 n687)
  have n2901 : ¬ m.v 87 ≤ m.v 166 := (fun tmp => neg_trans p3235 tmp n2483)
  have n2907 : ¬ m.v 87 = m.v 166 := (fun tmp => neg_eq_left tmp n2901)
  have n618 : ¬ m.v 94 ≤ m.v 102 := (fun tmp => c663 m n356 tmp)
  have p617 : m.v 102 ≤ m.v 94 := Classical.byContradiction (fun tmp => neg_total n618 tmp)
  have n3271 : ¬ m.v 87 ≤ m.v 102 := (fun tmp => neg_trans p3235 tmp n687)
  have n3277 : ¬ m.v 87 = m.v 102 := (fun tmp => neg_eq_left tmp n3271)
  have n574 : ¬ m.v 111 ≤ m.v 175 := (fun tmp => c615 m n315 tmp)
  have p573 : m.v 175 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n574 tmp)
  have n659 : ¬ m.v 93 ≤ m.v 111 := (fun tmp => c709 m n396 tmp)
  have n2335 : ¬ m.v 93 ≤ m.v 175 := (fun tmp => neg_trans tmp p573 n659)
  have n2340 : ¬ m.v 93 = m.v 175 := (fun tmp => neg_eq_left tmp n2335)
  have n657 : ¬ m.v 95 ≤ m.v 111 := (fun tmp => c707 m n396 tmp)
  have n2263 : ¬ m.v 95 ≤ m.v 175 := (fun tmp => neg_trans tmp p573 n657)
  have n2267 : ¬ m.v 95 = m.v 175 := (fun tmp => neg_eq_left tmp n2263)
  have n651 : ¬ m.v 111 ≤ m.v 239 := (fun tmp => c701 m n396 tmp)
  have n2251 : ¬ m.v 87 ≤ m.v 239 := (fun tmp => neg_trans p579 tmp n651)
  have n2255 : ¬ m.v 87 = m.v 239 := (fun tmp => neg_eq_left tmp n2251)
  have p3099 : m.v 111 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p579 p523 tmp)
  have n2506 : ¬ m.v 83 ≤ m.v 239 := (fun tmp => neg_trans p3099 tmp n651)
  have n2512 : ¬ m.v 83 = m.v 239 := (fun tmp => neg_eq_left tmp n2506)
  have n582 : ¬ m.v 85 ≤ m.v 111 := (fun tmp => c623 m n315 tmp)
  have p581 : m.v 111 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n582 tmp)
  have n2323 : ¬ m.v 85 ≤ m.v 239 := (fun tmp => neg_trans p581 tmp n651)
  have n2328 : ¬ m.v 85 = m.v 239 := (fun tmp => neg_eq_left tmp n2323)
  have n631 : ¬ m.v 95 ≤ m.v 103 := (fun tmp => c677 m n369 tmp)
  have p630 : m.v 103 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n631 tmp)
  have p656 : m.v 111 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n657 tmp)
  have p650 : m.v 239 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n651 tmp)
  have n696 : ¬ m.v 103 ≤ m.v 111 := (fun tmp => c749 m n437 tmp)
  have p695 : m.v 111 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n696 tmp)
  have n690 : ¬ m.v 111 ≤ m.v 303 := (fun tmp => c743 m n437 tmp)
  have p689 : m.v 303 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n690 tmp)
  have p2521 : m.v 167 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p551 p3234 tmp)
  have n2524 : ¬ m.v 93 = m.v 159 := (fun tmp => c4885 m tmp p2521)
  have n3110 : ¬ m.v 85 ≤ m.v 95 := (fun tmp => neg_trans p583 tmp n520)
  have n3116 : ¬ m.v 85 = m.v 95 := (fun tmp => neg_eq_left tmp n3110)
  have n2740 : ¬ m.v 85 ≤ m.v 159 := (fun tmp => neg_trans p583 tmp n516)
  have n2746 : ¬ m.v 85 = m.v 159 := (fun tmp => neg_eq_left tmp n2740)
  have n3098 : ¬ m.v 83 ≤ m.v 111 := (fun tmp => neg_trans p523 tmp n580)
  have n3104 : ¬ m.v 83 = m.v 111 := (fun tmp => neg_eq_left tmp n3098)
  have n576 : ¬ m.v 87 ≤ m.v 175 := (fun tmp => c617 m n315 tmp)
  have n2728 : ¬ m.v 83 ≤ m.v 175 := (fun tmp => neg_trans p523 tmp n576)
  have n2734 : ¬ m.v 83 = m.v 175 := (fun tmp => neg_eq_left tmp n2728)
  have n550 : ¬ m.v 103 ≤ m.v 167 := (fun tmp => c587 m n287 tmp)
  have p549 : m.v 167 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n550 tmp)
  have n3241 : ¬ m.v 159 = m.v 229 := (fun tmp => c6648 m p3240 tmp)
  have p2609 : m.v 111 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_eq_left p2613 tmp)
  have p2610 : m.v 231 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_eq_right p2613 tmp)
  have p869 : m.v 239 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_trans p650 p2609 tmp)
  have p865 : m.v 303 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_trans p689 p2609 tmp)
  have n2980 : ¬ m.v 231 ≤ m.v 175 := (fun tmp => neg_trans p2609 tmp n574)
  have p2979 : m.v 175 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_trans p573 p2609 tmp)
  have n812 : ¬ m.hi 1839 := (fun tmp => c937 m tmp p869)
  have n2983 : ¬ m.v 175 = m.v 231 := (fun tmp => neg_eq_right tmp n2980)
  have n688 : ¬ m.hi 1327 := (fun tmp => c876 m tmp n812)
  have n799 : ¬ m.hi 1838 := (fun tmp => c917 m tmp n812)
  have n864 : ¬ m.v 239 ≤ m.v 303 := (fun tmp => c932 m n812 tmp)
  have n874 : ¬ m.v 229 ≤ m.v 231 := (fun tmp => c942 m n812 tmp)
  have n649 : ¬ m.hi 1263 := (fun tmp => c835 m tmp n688)
  have n675 : ¬ m.hi 1326 := (fun tmp => c863 m tmp n688)
  have n820 : ¬ m.v 167 ≤ m.v 175 := (fun tmp => c885 m n688 tmp)
  have n822 : ¬ m.v 165 ≤ m.v 175 := (fun tmp => c887 m n688 tmp)
  have n824 : ¬ m.v 165 ≤ m.v 167 := (fun tmp => c889 m n688 tmp)
  have n862 : ¬ m.v 229 ≤ m.v 230 := (fun tmp => c929 m n799 tmp)
  have p863 : m.v 303 ≤ m.v 239 := Classical.byContradiction (fun tmp => neg_total n864 tmp)
  have n3052 : ¬ m.v 229 ≤ m.v 175 := (fun tmp => neg_trans tmp p2979 n874)
  have n623 : ¬ m.hi 1255 := (fun tmp => c808 m tmp n649)
  have n636 : ¬ m.hi 1262 := (fun tmp => c822 m tmp n649)
  have n776 : ¬ m.v 175 ≤ m.v 239 := (fun tmp => c838 m n649 tmp)
  have n778 : ¬ m.v 159 ≤ m.v 239 := (fun tmp => c840 m n649 tmp)
  have n780 : ¬ m.v 157 ≤ m.v 239 := (fun tmp => c842 m n649 tmp)
  have n786 : ¬ m.v 157 ≤ m.v 159 := (fun tmp => c848 m n649 tmp)
  have n811 : ¬ m.v 165 ≤ m.v 166 := (fun tmp => c875 m n675 tmp)
  have p819 : m.v 175 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total n820 tmp)
  have p821 : m.v 175 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_total n822 tmp)
  have p823 : m.v 167 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_total n824 tmp)
  have p861 : m.v 230 ≤ m.v 229 := Classical.byContradiction (fun tmp => neg_total n862 tmp)
  have n3026 : ¬ m.v 157 ≤ m.v 303 := (fun tmp => neg_trans tmp p863 n780)
  have n2954 : ¬ m.v 159 ≤ m.v 303 := (fun tmp => neg_trans tmp p863 n778)
  have n3056 : ¬ m.v 175 = m.v 229 := (fun tmp => neg_eq_right tmp n3052)
  have n610 : ¬ m.hi 1254 := (fun tmp => c795 m tmp n623)
  have n752 : ¬ m.v 167 ≤ m.v 231 := (fun tmp => c810 m n623 tmp)
  have n754 : ¬ m.v 159 ≤ m.v 231 := (fun tmp => c812 m n623 tmp)
  have n756 : ¬ m.v 156 ≤ m.v 231 := (fun tmp => c814 m n623 tmp)
  have n758 : ¬ m.v 159 ≤ m.v 167 := (fun tmp => c816 m n623 tmp)
  have n760 : ¬ m.v 156 ≤ m.v 167 := (fun tmp => c818 m n623 tmp)
  have n774 : ¬ m.v 157 ≤ m.v 158 := (fun tmp => c834 m n636 tmp)
  have p785 : m.v 159 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_total n786 tmp)
  have p810 : m.v 166 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_total n811 tmp)
  have n2966 : ¬ m.v 167 ≤ m.v 239 := (fun tmp => neg_trans p819 tmp n776)
  have n3038 : ¬ m.v 165 ≤ m.v 239 := (fun tmp => neg_trans p821 tmp n776)
  have n3112 : ¬ m.v 165 ≤ m.v 231 := (fun tmp => neg_trans p823 tmp n752)
  have n3031 : ¬ m.v 157 = m.v 303 := (fun tmp => neg_eq_left tmp n3026)
  have n2958 : ¬ m.v 159 = m.v 303 := (fun tmp => neg_eq_left tmp n2954)
  have n740 : ¬ m.v 166 ≤ m.v 230 := (fun tmp => c797 m n610 tmp)
  have n746 : ¬ m.v 158 ≤ m.v 166 := (fun tmp => c803 m n610 tmp)
  have p751 : m.v 231 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_total n752 tmp)
  have n2388 : ¬ m.v 167 ≤ m.v 111 := (fun tmp => neg_trans tmp p2609 n752)
  have p753 : m.v 231 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total n754 tmp)
  have n2277 : ¬ m.v 159 ≤ m.v 111 := (fun tmp => neg_trans tmp p2609 n754)
  have n3100 : ¬ m.v 156 ≤ m.v 303 := (fun tmp => neg_trans tmp p865 n756)
  have n3211 : ¬ m.v 156 ≤ m.v 239 := (fun tmp => neg_trans tmp p869 n756)
  have n3359 : ¬ m.v 156 ≤ m.v 175 := (fun tmp => neg_trans tmp p2979 n756)
  have p757 : m.v 167 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_total n758 tmp)
  have p759 : m.v 167 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n760 tmp)
  have p773 : m.v 158 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_total n774 tmp)
  have n3371 : ¬ m.v 157 ≤ m.v 167 := (fun tmp => neg_trans p785 tmp n758)
  have n3223 : ¬ m.v 157 ≤ m.v 231 := (fun tmp => neg_trans p785 tmp n754)
  have p3224 : m.v 231 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_trans p753 p785 tmp)
  have p3372 : m.v 167 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_trans p757 p785 tmp)
  have n3075 : ¬ m.v 165 ≤ m.v 230 := (fun tmp => neg_trans p810 tmp n740)
  have n2970 : ¬ m.v 167 = m.v 239 := (fun tmp => neg_eq_left tmp n2966)
  have n3043 : ¬ m.v 165 = m.v 239 := (fun tmp => neg_eq_left tmp n3038)
  have n3117 : ¬ m.v 165 = m.v 231 := (fun tmp => neg_eq_left tmp n3112)
  have p3113 : m.v 231 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_total n3112 tmp)
  have p745 : m.v 166 ≤ m.v 158 := Classical.byContradiction (fun tmp => neg_total n746 tmp)
  have p2387 : m.v 111 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_trans p2609 p751 tmp)
  have n2349 : ¬ m.v 157 ≤ m.v 111 := (fun tmp => neg_trans p3372 tmp n2388)
  have p2276 : m.v 111 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_trans p2609 p753 tmp)
  have n2280 : ¬ m.v 111 = m.v 159 := (fun tmp => neg_eq_right tmp n2277)
  have n3105 : ¬ m.v 156 = m.v 303 := (fun tmp => neg_eq_left tmp n3100)
  have n3216 : ¬ m.v 156 = m.v 239 := (fun tmp => neg_eq_left tmp n3211)
  have n3364 : ¬ m.v 156 = m.v 175 := (fun tmp => neg_eq_left tmp n3359)
  have n3376 : ¬ m.v 157 = m.v 167 := (fun tmp => neg_eq_left tmp n3371)
  have n3228 : ¬ m.v 157 = m.v 231 := (fun tmp => neg_eq_left tmp n3223)
  have p2348 : m.v 111 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_trans p2609 p3224 tmp)
  have p2459 : m.v 111 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_trans p2609 p3113 tmp)
  have n2353 : ¬ m.v 111 = m.v 157 := (fun tmp => neg_eq_right tmp n2349)
  have n3480 : ¬ m.v 102 ≤ m.v 111 := (fun tmp => c99861 m tmp p2609 p3240)
  have p3481 : m.v 111 ≤ m.v 102 := Classical.byContradiction (fun tmp => neg_total n3480 tmp)
  have n3443 : ¬ m.v 94 ≤ m.v 111 := (fun tmp => neg_trans p617 tmp n3480)
  have n2779 : ¬ m.v 102 ≤ m.v 231 := (fun tmp => neg_trans tmp p2610 n3480)
  have p3444 : m.v 111 ≤ m.v 94 := Classical.byContradiction (fun tmp => neg_trans p3481 p617 tmp)
  have n2890 : ¬ m.v 94 ≤ m.v 231 := (fun tmp => neg_trans tmp p2610 n3443)
  have n2784 : ¬ m.v 102 = m.v 231 := (fun tmp => neg_eq_left tmp n2779)
  have n2895 : ¬ m.v 94 = m.v 231 := (fun tmp => neg_eq_left tmp n2890)
  have n722 : ¬ m.v 111 ≤ m.v 119 := (fun tmp => c99867 m tmp p2613 p3240)
  have p721 : m.v 119 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n722 tmp)
  have n2485 : ¬ m.v 111 ≤ m.v 183 := (fun tmp => neg_trans tmp p585 n722)
  have n2425 : ¬ m.v 167 ≤ m.v 119 := (fun tmp => neg_trans p2387 tmp n722)
  have n2314 : ¬ m.v 159 ≤ m.v 119 := (fun tmp => neg_trans p2276 tmp n722)
  have n2647 : ¬ m.v 231 ≤ m.v 119 := (fun tmp => neg_trans p2609 tmp n722)
  have n464 : ¬ m.hi 887 := (fun tmp => c775 m tmp p721)
  have p671 : m.v 119 ≤ m.v 94 := Classical.byContradiction (fun tmp => neg_trans p721 p3444 tmp)
  have p669 : m.v 119 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_trans p721 p656 tmp)
  have p710 : m.v 119 ≤ m.v 102 := Classical.byContradiction (fun tmp => neg_trans p721 p3481 tmp)
  have p708 : m.v 119 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_trans p721 p695 tmp)
  have p2486 : m.v 183 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_trans p585 p721 tmp)
  have p2424 : m.v 119 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_trans p721 p2387 tmp)
  have p2313 : m.v 119 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_trans p721 p2276 tmp)
  have p2646 : m.v 119 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_trans p721 p2609 tmp)
  have n2300 : ¬ m.v 95 ≤ m.v 183 := (fun tmp => neg_trans p656 tmp n2485)
  have n2411 : ¬ m.v 103 ≤ m.v 183 := (fun tmp => neg_trans p695 tmp n2485)
  have n2448 : ¬ m.v 102 ≤ m.v 183 := (fun tmp => neg_trans p3481 tmp n2485)
  have n833 : ¬ m.v 167 ≤ m.v 183 := (fun tmp => neg_trans p2387 tmp n2485)
  have n3017 : ¬ m.v 231 ≤ m.v 183 := (fun tmp => neg_trans p2609 tmp n2485)
  have n2337 : ¬ m.v 94 ≤ m.v 183 := (fun tmp => neg_trans p3444 tmp n2485)
  have n2428 : ¬ m.v 119 = m.v 167 := (fun tmp => neg_eq_right tmp n2425)
  have n2317 : ¬ m.v 119 = m.v 159 := (fun tmp => neg_eq_right tmp n2314)
  have n2650 : ¬ m.v 119 = m.v 231 := (fun tmp => neg_eq_right tmp n2647)
  have n450 : ¬ m.hi 823 := (fun tmp => c755 m tmp n464)
  have n716 : ¬ m.v 119 ≤ m.v 375 := (fun tmp => c770 m n464 tmp)
  have n718 : ¬ m.v 111 ≤ m.v 375 := (fun tmp => c772 m n464 tmp)
  have n726 : ¬ m.v 110 ≤ m.v 111 := (fun tmp => c780 m n464 tmp)
  have n410 : ¬ m.hi 759 := (fun tmp => c722 m tmp p671)
  have p832 : m.v 183 ≤ m.v 167 := Classical.byContradiction (fun tmp => neg_trans p2486 p2387 tmp)
  have p3016 : m.v 183 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_trans p2486 p2609 tmp)
  have p793 : m.v 183 ≤ m.v 159 := Classical.byContradiction (fun tmp => neg_trans p2486 p2276 tmp)
  have n2304 : ¬ m.v 95 = m.v 183 := (fun tmp => neg_eq_left tmp n2300)
  have n2415 : ¬ m.v 103 = m.v 183 := (fun tmp => neg_eq_left tmp n2411)
  have n2452 : ¬ m.v 102 = m.v 183 := (fun tmp => neg_eq_left tmp n2448)
  have n3396 : ¬ m.v 156 ≤ m.v 183 := (fun tmp => neg_trans p759 tmp n833)
  have n3020 : ¬ m.v 183 = m.v 231 := (fun tmp => neg_eq_right tmp n3017)
  have n2341 : ¬ m.v 94 = m.v 183 := (fun tmp => neg_eq_left tmp n2337)
  have n703 : ¬ m.v 119 ≤ m.v 311 := (fun tmp => c757 m n450 tmp)
  have n713 : ¬ m.v 102 ≤ m.v 103 := (fun tmp => c767 m n450 tmp)
  have p715 : m.v 375 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_total n716 tmp)
  have p717 : m.v 375 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n718 tmp)
  have p725 : m.v 111 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_total n726 tmp)
  have n664 : ¬ m.v 119 ≤ m.v 247 := (fun tmp => c715 m n410 tmp)
  have n701 : ¬ m.hi 1335 := (fun tmp => c898 m tmp p832)
  have n662 : ¬ m.hi 1271 := (fun tmp => c856 m tmp p793)
  have n3401 : ¬ m.v 156 = m.v 183 := (fun tmp => neg_eq_left tmp n3396)
  have p702 : m.v 311 ≤ m.v 119 := Classical.byContradiction (fun tmp => neg_total n703 tmp)
  have n2436 : ¬ m.v 86 ≤ m.v 311 := (fun tmp => neg_trans p593 tmp n703)
  have n2545 : ¬ m.v 84 ≤ m.v 311 := (fun tmp => neg_trans p3247 tmp n703)
  have n2658 : ¬ m.v 94 ≤ m.v 311 := (fun tmp => neg_trans p671 tmp n703)
  have n2767 : ¬ m.v 92 ≤ m.v 311 := (fun tmp => neg_trans p3395 tmp n703)
  have n2991 : ¬ m.v 159 ≤ m.v 311 := (fun tmp => neg_trans p2313 tmp n703)
  have n2399 : ¬ m.v 87 ≤ m.v 311 := (fun tmp => neg_trans p591 tmp n703)
  have n2621 : ¬ m.v 95 ≤ m.v 311 := (fun tmp => neg_trans p669 tmp n703)
  have n2557 : ¬ m.v 102 ≤ m.v 167 := (fun tmp => neg_trans tmp p549 n713)
  have n3406 : ¬ m.v 94 ≤ m.v 103 := (fun tmp => neg_trans p617 tmp n713)
  have p2548 : m.v 375 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p715 p3284 tmp)
  have p2881 : m.v 375 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p715 p3469 tmp)
  have p3251 : m.v 375 ≤ m.v 165 := Classical.byContradiction (fun tmp => neg_trans p717 p2459 tmp)
  have p3140 : m.v 375 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_trans p717 p2348 tmp)
  have p2560 : m.v 175 ≤ m.v 110 := Classical.byContradiction (fun tmp => neg_trans p573 p725 tmp)
  have n2325 : ¬ m.v 86 ≤ m.v 247 := (fun tmp => neg_trans p593 tmp n664)
  have n2288 : ¬ m.v 87 ≤ m.v 247 := (fun tmp => neg_trans p591 tmp n664)
  have n2670 : ¬ m.v 102 ≤ m.v 247 := (fun tmp => neg_trans p710 tmp n664)
  have n2633 : ¬ m.v 103 ≤ m.v 247 := (fun tmp => neg_trans p708 tmp n664)
  have n3003 : ¬ m.v 167 ≤ m.v 247 := (fun tmp => neg_trans p2424 tmp n664)
  have n831 : ¬ m.v 166 ≤ m.v 311 := (fun tmp => c897 m n701 tmp)
  have n835 : ¬ m.v 166 ≤ m.v 183 := (fun tmp => c901 m n701 tmp)
  have n837 : ¬ m.v 166 ≤ m.v 167 := (fun tmp => c903 m n701 tmp)
  have n788 : ¬ m.v 183 ≤ m.v 247 := (fun tmp => c851 m n662 tmp)
  have n798 : ¬ m.v 158 ≤ m.v 159 := (fun tmp => c861 m n662 tmp)
  have p877 : m.v 311 ≤ m.v 231 := Classical.byContradiction (fun tmp => neg_trans p702 p2646 tmp)
  have n2440 : ¬ m.v 86 = m.v 311 := (fun tmp => neg_eq_left tmp n2436)
  have n2550 : ¬ m.v 84 = m.v 311 := (fun tmp => neg_eq_left tmp n2545)
  have n2662 : ¬ m.v 94 = m.v 311 := (fun tmp => neg_eq_left tmp n2658)
  have n2772 : ¬ m.v 92 = m.v 311 := (fun tmp => neg_eq_left tmp n2767)
  have n2995 : ¬ m.v 159 = m.v 311 := (fun tmp => neg_eq_left tmp n2991)
  have n2403 : ¬ m.v 87 = m.v 311 := (fun tmp => neg_eq_left tmp n2399)
  have n2625 : ¬ m.v 95 = m.v 311 := (fun tmp => neg_eq_left tmp n2621)
  have n2562 : ¬ m.v 102 = m.v 167 := (fun tmp => neg_eq_left tmp n2557)
  have n3412 : ¬ m.v 94 = m.v 103 := (fun tmp => neg_eq_left tmp n3406)
  have n2549 : ¬ m.v 83 = m.v 247 := (fun tmp => c4950 m tmp p2548)
  have n2883 : ¬ m.v 92 = m.v 247 := (fun tmp => c5765 m tmp p2881)
  have n3253 : ¬ m.v 156 = m.v 247 := (fun tmp => c6665 m tmp p3251)
  have n3142 : ¬ m.v 156 = m.v 311 := (fun tmp => c6395 m tmp p3140)
  have n2561 : ¬ m.v 94 = m.v 159 := (fun tmp => c4976 m tmp p2560)
  have n2329 : ¬ m.v 86 = m.v 247 := (fun tmp => neg_eq_left tmp n2325)
  have n2292 : ¬ m.v 87 = m.v 247 := (fun tmp => neg_eq_left tmp n2288)
  have n2674 : ¬ m.v 102 = m.v 247 := (fun tmp => neg_eq_left tmp n2670)
  have n2637 : ¬ m.v 103 = m.v 247 := (fun tmp => neg_eq_left tmp n2633)
  have n3007 : ¬ m.v 167 = m.v 247 := (fun tmp => neg_eq_left tmp n3003)
  have n3028 : ¬ m.v 158 ≤ m.v 311 := (fun tmp => neg_trans p745 tmp n831)
  have p834 : m.v 183 ≤ m.v 166 := Classical.byContradiction (fun tmp => neg_total n835 tmp)
  have n3408 : ¬ m.v 158 ≤ m.v 167 := (fun tmp => neg_trans p745 tmp n837)
  have n3149 : ¬ m.v 166 ≤ m.v 231 := (fun tmp => neg_trans tmp p751 n837)
  have n2462 : ¬ m.v 166 ≤ m.v 119 := (fun tmp => neg_trans tmp p2424 n837)
  have n3040 : ¬ m.v 166 ≤ m.v 247 := (fun tmp => neg_trans p834 tmp n788)
  have n3260 : ¬ m.v 158 ≤ m.v 231 := (fun tmp => neg_trans tmp p753 n798)
  have n2351 : ¬ m.v 158 ≤ m.v 119 := (fun tmp => neg_trans tmp p2313 n798)
  have n825 : ¬ m.hi 1847 := (fun tmp => c946 m tmp p877)
  have n3032 : ¬ m.v 158 = m.v 311 := (fun tmp => neg_eq_left tmp n3028)
  have n3413 : ¬ m.v 158 = m.v 167 := (fun tmp => neg_eq_left tmp n3408)
  have n3154 : ¬ m.v 166 = m.v 231 := (fun tmp => neg_eq_left tmp n3149)
  have n2465 : ¬ m.v 119 = m.v 166 := (fun tmp => neg_eq_right tmp n2462)
  have n3044 : ¬ m.v 166 = m.v 247 := (fun tmp => neg_eq_left tmp n3040)
  have n3265 : ¬ m.v 158 = m.v 231 := (fun tmp => neg_eq_left tmp n3260)
  have n2354 : ¬ m.v 119 = m.v 158 := (fun tmp => neg_eq_right tmp n2351)
  have n886 : ¬ m.v 230 ≤ m.v 231 := (fun tmp => c955 m n825 tmp)
  have p2575 : m.v 103 = m.v 166 := Classical.byContradiction (fun tmp => c7324 m n2403 n2415 n2428 n2440 n2452 n2465 n2550 n2562 tmp n2882 n2894 n2907 n3252 n3264 n3277)
  have n3054 : ¬ m.v 230 ≤ m.v 183 := (fun tmp => neg_trans tmp p3016 n886)
  have n2684 : ¬ m.v 230 ≤ m.v 119 := (fun tmp => neg_trans tmp p2646 n886)
  have p2571 : m.v 166 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_eq_right p2575 tmp)
  have n2574 : ¬ m.v 95 = m.v 158 := (fun tmp => c5028 m tmp p2575)
  have n3057 : ¬ m.v 183 = m.v 230 := (fun tmp => neg_eq_right tmp n3054)
  have n2687 : ¬ m.v 119 = m.v 230 := (fun tmp => neg_eq_right tmp n2684)
  have n2792 : ¬ m.v 103 ≤ m.v 230 := (fun tmp => neg_trans p2571 tmp n740)
  have n2797 : ¬ m.v 103 = m.v 230 := (fun tmp => neg_eq_left tmp n2792)
  have n2903 : ¬ m.v 95 ≤ m.v 230 := (fun tmp => neg_trans p630 tmp n2792)
  have n2908 : ¬ m.v 95 = m.v 230 := (fun tmp => neg_eq_left tmp n2903)
  have p3425 : m.v 95 = m.v 102 := Classical.byContradiction (fun tmp => c7328 m n2625 n2637 n2650 n2662 n2674 n2687 n2772 n2784 n2797 n2883 n2895 n2908 n3400 n3412 tmp)
  have n3426 : ¬ m.v 159 = m.v 166 := (fun tmp => c7098 m p3425 tmp)
  have n3273 : ¬ m.v 159 ≤ m.v 230 := (fun tmp => c99869 m tmp n3228 n3376 n3364 n3216 n3105 n3117 n3043 n2970 n3075 n2958 n3031 n758 n3056 p861 n2983 n3241)
  have n3278 : ¬ m.v 159 = m.v 230 := (fun tmp => neg_eq_left tmp n3273)
  have p3167 : m.v 167 = m.v 230 := Classical.byContradiction (fun tmp => c7333 m n2995 n3007 n3020 n3032 n3044 n3057 n3142 n3154 tmp n3253 n3265 n3278 n3401 n3413 n3426)
  have n3166 : ¬ m.v 87 = m.v 94 := (fun tmp => c6468 m tmp p3167)
  have p2796 : m.v 87 = m.v 158 := Classical.byContradiction (fun tmp => c7321 m n2292 n2304 n2317 n2329 n2341 n2354 n2549 n2561 n2574 n2771 n2783 tmp n3141 n3153 n3166)
  have p2790 : m.v 87 ≤ m.v 158 := Classical.byContradiction (fun tmp => neg_eq_left p2796 tmp)
  have n2569 : ¬ m.v 158 ≤ m.v 95 := (fun tmp => neg_trans p2790 tmp n520)
  have n2754 : ¬ m.v 157 ≤ m.v 87 := (fun tmp => neg_trans tmp p2790 n774)
  have n2532 : ¬ m.v 157 ≤ m.v 95 := (fun tmp => neg_trans p773 tmp n2569)
  have n2759 : ¬ m.v 87 = m.v 157 := (fun tmp => neg_eq_right tmp n2754)
  have n2537 : ¬ m.v 95 = m.v 157 := (fun tmp => neg_eq_right tmp n2532)
  exact c7320 m n2255 n2267 n2280 n2328 n2340 n2353 n2512 n2524 n2537 n2734 n2746 n2759 n3104 n3116 n3129

theorem c99872 (m : Model) : m.v 111 = m.v 159 → ¬ m.v 156 ≤ m.v 95 → m.v 87 = m.v 101 → False := by
  intro p2280 n2458 p3240
  have p3234 : m.v 87 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_eq_left p3240 tmp)
  have n259 : ¬ m.hi 677 := (fun tmp => c99843 m tmp p3240)
  have n532 : ¬ m.v 85 ≤ m.v 101 := (fun tmp => c564 m n259 tmp)
  have p531 : m.v 101 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n532 tmp)
  have p583 : m.v 87 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p3234 p531 tmp)
  have n315 : ¬ m.hi 687 := (fun tmp => c624 m tmp p583)
  have n580 : ¬ m.v 87 ≤ m.v 111 := (fun tmp => c621 m n315 tmp)
  have p579 : m.v 111 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n580 tmp)
  have p697 : m.v 111 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p579 p3234 tmp)
  have n437 : ¬ m.hi 815 := (fun tmp => c750 m tmp p697)
  have n396 : ¬ m.hi 751 := (fun tmp => c698 m tmp n437)
  have n369 : ¬ m.hi 743 := (fun tmp => c669 m tmp n396)
  have n631 : ¬ m.v 95 ≤ m.v 103 := (fun tmp => c677 m n369 tmp)
  have p630 : m.v 103 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n631 tmp)
  have n2347 : ¬ m.v 156 ≤ m.v 103 := (fun tmp => neg_trans tmp p630 n2458)
  have n2352 : ¬ m.v 103 = m.v 156 := (fun tmp => neg_eq_right tmp n2347)
  have n2463 : ¬ m.v 95 = m.v 156 := (fun tmp => neg_eq_right tmp n2458)
  have n356 : ¬ m.hi 742 := (fun tmp => c655 m tmp n369)
  have n343 : ¬ m.hi 741 := (fun tmp => c640 m tmp n356)
  have n607 : ¬ m.v 92 ≤ m.v 101 := (fun tmp => c650 m n343 tmp)
  have n3050 : ¬ m.v 92 ≤ m.v 87 := (fun tmp => neg_trans tmp p3234 n607)
  have n3055 : ¬ m.v 87 = m.v 92 := (fun tmp => neg_eq_right tmp n3050)
  have n534 : ¬ m.v 84 ≤ m.v 101 := (fun tmp => c566 m n259 tmp)
  have p533 : m.v 101 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n534 tmp)
  have p559 : m.v 87 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3234 p533 tmp)
  have n287 : ¬ m.hi 679 := (fun tmp => c596 m tmp p559)
  have n550 : ¬ m.v 103 ≤ m.v 167 := (fun tmp => c587 m n287 tmp)
  have p549 : m.v 167 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n550 tmp)
  have n633 : ¬ m.v 92 ≤ m.v 103 := (fun tmp => c679 m n369 tmp)
  have n2333 : ¬ m.v 92 ≤ m.v 167 := (fun tmp => neg_trans tmp p549 n633)
  have n2339 : ¬ m.v 92 = m.v 167 := (fun tmp => neg_eq_left tmp n2333)
  have n2226 : ¬ m.v 95 ≤ m.v 167 := (fun tmp => neg_trans tmp p549 n631)
  have n2230 : ¬ m.v 95 = m.v 167 := (fun tmp => neg_eq_left tmp n2226)
  have n558 : ¬ m.v 84 ≤ m.v 103 := (fun tmp => c595 m n287 tmp)
  have p557 : m.v 103 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n558 tmp)
  have n625 : ¬ m.v 103 ≤ m.v 231 := (fun tmp => c671 m n369 tmp)
  have n2321 : ¬ m.v 84 ≤ m.v 231 := (fun tmp => neg_trans p557 tmp n625)
  have n2327 : ¬ m.v 84 = m.v 231 := (fun tmp => neg_eq_left tmp n2321)
  have n556 : ¬ m.v 87 ≤ m.v 103 := (fun tmp => c593 m n287 tmp)
  have p555 : m.v 103 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n556 tmp)
  have n2214 : ¬ m.v 87 ≤ m.v 231 := (fun tmp => neg_trans p555 tmp n625)
  have n2218 : ¬ m.v 87 = m.v 231 := (fun tmp => neg_eq_left tmp n2214)
  have n582 : ¬ m.v 85 ≤ m.v 111 := (fun tmp => c623 m n315 tmp)
  have p581 : m.v 111 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n582 tmp)
  have n690 : ¬ m.v 111 ≤ m.v 303 := (fun tmp => c743 m n437 tmp)
  have p689 : m.v 303 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n690 tmp)
  have p2435 : m.v 303 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p689 p581 tmp)
  have n2438 : ¬ m.v 83 = m.v 231 := (fun tmp => c4679 m tmp p2435)
  have n696 : ¬ m.v 103 ≤ m.v 111 := (fun tmp => c749 m n437 tmp)
  have n576 : ¬ m.v 87 ≤ m.v 175 := (fun tmp => c617 m n315 tmp)
  have p575 : m.v 175 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n576 tmp)
  have p2447 : m.v 175 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p575 p3234 tmp)
  have n2450 : ¬ m.v 92 = m.v 159 := (fun tmp => c4705 m tmp p2447)
  have n220 : ¬ m.hi 669 := (fun tmp => c514 m tmp n259)
  have n500 : ¬ m.v 83 ≤ m.v 85 := (fun tmp => c527 m n220 tmp)
  have p499 : m.v 85 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total n500 tmp)
  have p2951 : m.v 101 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p531 p499 tmp)
  have p523 : m.v 87 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p3234 p2951 tmp)
  have n246 : ¬ m.hi 671 := (fun tmp => c553 m tmp p523)
  have n520 : ¬ m.v 87 ≤ m.v 95 := (fun tmp => c550 m n246 tmp)
  have n3036 : ¬ m.v 84 ≤ m.v 95 := (fun tmp => neg_trans p559 tmp n520)
  have n3042 : ¬ m.v 84 = m.v 95 := (fun tmp => neg_eq_left tmp n3036)
  have n516 : ¬ m.v 87 ≤ m.v 159 := (fun tmp => c546 m n246 tmp)
  have n2666 : ¬ m.v 84 ≤ m.v 159 := (fun tmp => neg_trans p559 tmp n516)
  have n2672 : ¬ m.v 84 = m.v 159 := (fun tmp => neg_eq_left tmp n2666)
  have n3024 : ¬ m.v 83 ≤ m.v 103 := (fun tmp => neg_trans p523 tmp n556)
  have n3030 : ¬ m.v 83 = m.v 103 := (fun tmp => neg_eq_left tmp n3024)
  have n552 : ¬ m.v 87 ≤ m.v 167 := (fun tmp => c589 m n287 tmp)
  have n2654 : ¬ m.v 83 ≤ m.v 167 := (fun tmp => neg_trans p523 tmp n552)
  have n2660 : ¬ m.v 83 = m.v 167 := (fun tmp => neg_eq_left tmp n2654)
  have p3235 : m.v 101 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_eq_right p3240 tmp)
  have p2277 : m.v 159 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_eq_right p2280 tmp)
  have n2239 : ¬ m.v 103 ≤ m.v 159 := (fun tmp => neg_trans tmp p2277 n696)
  have n2243 : ¬ m.v 103 = m.v 159 := (fun tmp => neg_eq_left tmp n2239)
  have p2685 : m.v 87 = m.v 156 := Classical.byContradiction (fun tmp => c7318 m n2218 n2230 n2243 n2327 n2339 n2352 n2438 n2450 n2463 n2660 n2672 tmp n3030 n3042 n3055)
  have p2679 : m.v 87 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_eq_left p2685 tmp)
  have p2680 : m.v 156 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_eq_right p2685 tmp)
  have p2272 : m.v 101 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_trans p3235 p2679 tmp)
  have p2273 : m.v 156 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p2680 p3234 tmp)
  have p2271 : m.outer 669 := Classical.byContradiction (fun tmp => c4302 m p2280 tmp p2272)
  exact c4301 m p2280 p2271 p2273

theorem c99873 (m : Model) : ¬ m.v 157 ≤ m.v 95 → ¬ m.v 111 = m.v 157 → ¬ m.v 156 ≤ m.v 157 → m.v 87 = m.v 101 → False := by
  intro n2532 n2353 n738 p3240
  have p737 : m.v 157 ≤ m.v 156 := Classical.byContradiction (fun tmp => neg_total n738 tmp)
  have p3234 : m.v 87 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_eq_left p3240 tmp)
  have n259 : ¬ m.hi 677 := (fun tmp => c99843 m tmp p3240)
  have n532 : ¬ m.v 85 ≤ m.v 101 := (fun tmp => c564 m n259 tmp)
  have p531 : m.v 101 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n532 tmp)
  have p583 : m.v 87 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p3234 p531 tmp)
  have n315 : ¬ m.hi 687 := (fun tmp => c624 m tmp p583)
  have n580 : ¬ m.v 87 ≤ m.v 111 := (fun tmp => c621 m n315 tmp)
  have p579 : m.v 111 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n580 tmp)
  have p697 : m.v 111 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p579 p3234 tmp)
  have n437 : ¬ m.hi 815 := (fun tmp => c750 m tmp p697)
  have n396 : ¬ m.hi 751 := (fun tmp => c698 m tmp n437)
  have n369 : ¬ m.hi 743 := (fun tmp => c669 m tmp n396)
  have n356 : ¬ m.hi 742 := (fun tmp => c655 m tmp n369)
  have n343 : ¬ m.hi 741 := (fun tmp => c640 m tmp n356)
  have n607 : ¬ m.v 92 ≤ m.v 101 := (fun tmp => c650 m n343 tmp)
  have n3050 : ¬ m.v 92 ≤ m.v 87 := (fun tmp => neg_trans tmp p3234 n607)
  have n3055 : ¬ m.v 87 = m.v 92 := (fun tmp => neg_eq_right tmp n3050)
  have n605 : ¬ m.v 93 ≤ m.v 101 := (fun tmp => c648 m n343 tmp)
  have n3124 : ¬ m.v 93 ≤ m.v 87 := (fun tmp => neg_trans tmp p3234 n605)
  have n3129 : ¬ m.v 87 = m.v 93 := (fun tmp => neg_eq_right tmp n3124)
  have n534 : ¬ m.v 84 ≤ m.v 101 := (fun tmp => c566 m n259 tmp)
  have p533 : m.v 101 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n534 tmp)
  have p559 : m.v 87 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3234 p533 tmp)
  have n287 : ¬ m.hi 679 := (fun tmp => c596 m tmp p559)
  have n550 : ¬ m.v 103 ≤ m.v 167 := (fun tmp => c587 m n287 tmp)
  have p549 : m.v 167 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n550 tmp)
  have n633 : ¬ m.v 92 ≤ m.v 103 := (fun tmp => c679 m n369 tmp)
  have n2333 : ¬ m.v 92 ≤ m.v 167 := (fun tmp => neg_trans tmp p549 n633)
  have n2339 : ¬ m.v 92 = m.v 167 := (fun tmp => neg_eq_left tmp n2333)
  have n631 : ¬ m.v 95 ≤ m.v 103 := (fun tmp => c677 m n369 tmp)
  have n2226 : ¬ m.v 95 ≤ m.v 167 := (fun tmp => neg_trans tmp p549 n631)
  have n2230 : ¬ m.v 95 = m.v 167 := (fun tmp => neg_eq_left tmp n2226)
  have n558 : ¬ m.v 84 ≤ m.v 103 := (fun tmp => c595 m n287 tmp)
  have p557 : m.v 103 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n558 tmp)
  have n625 : ¬ m.v 103 ≤ m.v 231 := (fun tmp => c671 m n369 tmp)
  have n2321 : ¬ m.v 84 ≤ m.v 231 := (fun tmp => neg_trans p557 tmp n625)
  have n2327 : ¬ m.v 84 = m.v 231 := (fun tmp => neg_eq_left tmp n2321)
  have n556 : ¬ m.v 87 ≤ m.v 103 := (fun tmp => c593 m n287 tmp)
  have p555 : m.v 103 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n556 tmp)
  have n2214 : ¬ m.v 87 ≤ m.v 231 := (fun tmp => neg_trans p555 tmp n625)
  have n2218 : ¬ m.v 87 = m.v 231 := (fun tmp => neg_eq_left tmp n2214)
  have n582 : ¬ m.v 85 ≤ m.v 111 := (fun tmp => c623 m n315 tmp)
  have p581 : m.v 111 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n582 tmp)
  have n690 : ¬ m.v 111 ≤ m.v 303 := (fun tmp => c743 m n437 tmp)
  have p689 : m.v 303 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n690 tmp)
  have p2435 : m.v 303 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p689 p581 tmp)
  have n2438 : ¬ m.v 83 = m.v 231 := (fun tmp => c4679 m tmp p2435)
  have n574 : ¬ m.v 111 ≤ m.v 175 := (fun tmp => c615 m n315 tmp)
  have p573 : m.v 175 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n574 tmp)
  have n659 : ¬ m.v 93 ≤ m.v 111 := (fun tmp => c709 m n396 tmp)
  have n2335 : ¬ m.v 93 ≤ m.v 175 := (fun tmp => neg_trans tmp p573 n659)
  have n2340 : ¬ m.v 93 = m.v 175 := (fun tmp => neg_eq_left tmp n2335)
  have n657 : ¬ m.v 95 ≤ m.v 111 := (fun tmp => c707 m n396 tmp)
  have n2263 : ¬ m.v 95 ≤ m.v 175 := (fun tmp => neg_trans tmp p573 n657)
  have n2267 : ¬ m.v 95 = m.v 175 := (fun tmp => neg_eq_left tmp n2263)
  have n651 : ¬ m.v 111 ≤ m.v 239 := (fun tmp => c701 m n396 tmp)
  have n2251 : ¬ m.v 87 ≤ m.v 239 := (fun tmp => neg_trans p579 tmp n651)
  have n2255 : ¬ m.v 87 = m.v 239 := (fun tmp => neg_eq_left tmp n2251)
  have n220 : ¬ m.hi 669 := (fun tmp => c514 m tmp n259)
  have n500 : ¬ m.v 83 ≤ m.v 85 := (fun tmp => c527 m n220 tmp)
  have p499 : m.v 85 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total n500 tmp)
  have p2951 : m.v 101 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p531 p499 tmp)
  have p523 : m.v 87 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p3234 p2951 tmp)
  have p3099 : m.v 111 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p579 p523 tmp)
  have n2506 : ¬ m.v 83 ≤ m.v 239 := (fun tmp => neg_trans p3099 tmp n651)
  have n2512 : ¬ m.v 83 = m.v 239 := (fun tmp => neg_eq_left tmp n2506)
  have n2323 : ¬ m.v 85 ≤ m.v 239 := (fun tmp => neg_trans p581 tmp n651)
  have n2328 : ¬ m.v 85 = m.v 239 := (fun tmp => neg_eq_left tmp n2323)
  have p630 : m.v 103 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n631 tmp)
  have n552 : ¬ m.v 87 ≤ m.v 167 := (fun tmp => c589 m n287 tmp)
  have p551 : m.v 167 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n552 tmp)
  have p2521 : m.v 167 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p551 p3234 tmp)
  have n2524 : ¬ m.v 93 = m.v 159 := (fun tmp => c4885 m tmp p2521)
  have n576 : ¬ m.v 87 ≤ m.v 175 := (fun tmp => c617 m n315 tmp)
  have p575 : m.v 175 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n576 tmp)
  have p2447 : m.v 175 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p575 p3234 tmp)
  have n2450 : ¬ m.v 92 = m.v 159 := (fun tmp => c4705 m tmp p2447)
  have n246 : ¬ m.hi 671 := (fun tmp => c553 m tmp p523)
  have n520 : ¬ m.v 87 ≤ m.v 95 := (fun tmp => c550 m n246 tmp)
  have n3036 : ¬ m.v 84 ≤ m.v 95 := (fun tmp => neg_trans p559 tmp n520)
  have n3042 : ¬ m.v 84 = m.v 95 := (fun tmp => neg_eq_left tmp n3036)
  have n3110 : ¬ m.v 85 ≤ m.v 95 := (fun tmp => neg_trans p583 tmp n520)
  have n3116 : ¬ m.v 85 = m.v 95 := (fun tmp => neg_eq_left tmp n3110)
  have n516 : ¬ m.v 87 ≤ m.v 159 := (fun tmp => c546 m n246 tmp)
  have n2666 : ¬ m.v 84 ≤ m.v 159 := (fun tmp => neg_trans p559 tmp n516)
  have n2672 : ¬ m.v 84 = m.v 159 := (fun tmp => neg_eq_left tmp n2666)
  have n2740 : ¬ m.v 85 ≤ m.v 159 := (fun tmp => neg_trans p583 tmp n516)
  have n2746 : ¬ m.v 85 = m.v 159 := (fun tmp => neg_eq_left tmp n2740)
  have n3024 : ¬ m.v 83 ≤ m.v 103 := (fun tmp => neg_trans p523 tmp n556)
  have n3030 : ¬ m.v 83 = m.v 103 := (fun tmp => neg_eq_left tmp n3024)
  have n2654 : ¬ m.v 83 ≤ m.v 167 := (fun tmp => neg_trans p523 tmp n552)
  have n2660 : ¬ m.v 83 = m.v 167 := (fun tmp => neg_eq_left tmp n2654)
  have n3098 : ¬ m.v 83 ≤ m.v 111 := (fun tmp => neg_trans p523 tmp n580)
  have n3104 : ¬ m.v 83 = m.v 111 := (fun tmp => neg_eq_left tmp n3098)
  have n2728 : ¬ m.v 83 ≤ m.v 175 := (fun tmp => neg_trans p523 tmp n576)
  have n2734 : ¬ m.v 83 = m.v 175 := (fun tmp => neg_eq_left tmp n2728)
  have p3235 : m.v 101 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_eq_right p3240 tmp)
  have n2537 : ¬ m.v 95 = m.v 157 := (fun tmp => neg_eq_right tmp n2532)
  have n2458 : ¬ m.v 156 ≤ m.v 95 := (fun tmp => neg_trans p737 tmp n2532)
  have n2463 : ¬ m.v 95 = m.v 156 := (fun tmp => neg_eq_right tmp n2458)
  have n2347 : ¬ m.v 156 ≤ m.v 103 := (fun tmp => neg_trans tmp p630 n2458)
  have n2352 : ¬ m.v 103 = m.v 156 := (fun tmp => neg_eq_right tmp n2347)
  have n2280 : ¬ m.v 111 = m.v 159 := (fun tmp => c99872 m tmp n2458 p3240)
  have p2759 : m.v 87 = m.v 157 := Classical.byContradiction (fun tmp => c7320 m n2255 n2267 n2280 n2328 n2340 n2353 n2512 n2524 n2537 n2734 n2746 tmp n3104 n3116 n3129)
  have p2753 : m.v 87 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_eq_left p2759 tmp)
  have p2754 : m.v 157 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_eq_right p2759 tmp)
  have p2235 : m.v 101 ≤ m.v 157 := Classical.byContradiction (fun tmp => neg_trans p3235 p2753 tmp)
  have n2680 : ¬ m.v 156 ≤ m.v 87 := (fun tmp => neg_trans tmp p2753 n738)
  have p2236 : m.v 157 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p2754 p3234 tmp)
  have n2685 : ¬ m.v 87 = m.v 156 := (fun tmp => neg_eq_right tmp n2680)
  have p2243 : m.v 103 = m.v 159 := Classical.byContradiction (fun tmp => c7318 m n2218 n2230 tmp n2327 n2339 n2352 n2438 n2450 n2463 n2660 n2672 n2685 n3030 n3042 n3055)
  have p2234 : m.outer 668 := Classical.byContradiction (fun tmp => c4212 m p2243 tmp p2235)
  exact c4211 m p2243 p2234 p2236

theorem c99874 (m : Model) : m.v 111 = m.v 159 → ¬ m.v 101 ≤ m.v 157 → m.v 87 = m.v 101 → False := by
  intro p2280 n2235 p3240
  have p1148 : m.v 85 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99799 m tmp)
  have p32 : m.v 85 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99761 m tmp)
  have p231 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99673 m tmp)
  have p223 : m.v 157 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99669 m tmp)
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  have p86 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99717 m tmp)
  have p59 : m.v 87 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99638 m tmp)
  have n259 : ¬ m.hi 677 := (fun tmp => c99843 m tmp p3240)
  have n126 : ¬ m.hi 165 := (fun tmp => c269 m tmp n259)
  have n85 : ¬ m.hi 101 := (fun tmp => c127 m tmp n126)
  have n128 : ¬ m.v 37 ≤ m.v 101 := (fun tmp => c130 m n85 tmp)
  have p127 : m.v 101 ≤ m.v 37 := Classical.byContradiction (fun tmp => neg_total n128 tmp)
  have n1495 : ¬ m.v 37 ≤ m.v 157 := (fun tmp => neg_trans p127 tmp n2235)
  have n1501 : ¬ m.v 37 = m.v 157 := (fun tmp => neg_eq_left tmp n1495)
  have n2241 : ¬ m.v 101 = m.v 157 := (fun tmp => neg_eq_left tmp n2235)
  have p3234 : m.v 87 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_eq_left p3240 tmp)
  have n534 : ¬ m.v 84 ≤ m.v 101 := (fun tmp => c566 m n259 tmp)
  have p533 : m.v 101 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n534 tmp)
  have p559 : m.v 87 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_trans p3234 p533 tmp)
  have n287 : ¬ m.hi 679 := (fun tmp => c596 m tmp p559)
  have n153 : ¬ m.hi 167 := (fun tmp => c300 m tmp n287)
  have n290 : ¬ m.v 39 ≤ m.v 167 := (fun tmp => c304 m n153 tmp)
  have p289 : m.v 167 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n290 tmp)
  have n532 : ¬ m.v 85 ≤ m.v 101 := (fun tmp => c564 m n259 tmp)
  have p531 : m.v 101 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n532 tmp)
  have p583 : m.v 87 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_trans p3234 p531 tmp)
  have n315 : ¬ m.hi 687 := (fun tmp => c624 m tmp p583)
  have n580 : ¬ m.v 87 ≤ m.v 111 := (fun tmp => c621 m n315 tmp)
  have p579 : m.v 111 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n580 tmp)
  have p697 : m.v 111 ≤ m.v 101 := Classical.byContradiction (fun tmp => neg_trans p579 p3234 tmp)
  have n437 : ¬ m.hi 815 := (fun tmp => c750 m tmp p697)
  have n397 : ¬ m.hi 303 := (fun tmp => c460 m tmp n437)
  have n316 : ¬ m.hi 239 := (fun tmp => c418 m tmp n397)
  have n288 : ¬ m.hi 231 := (fun tmp => c389 m tmp n316)
  have n377 : ¬ m.v 31 ≤ m.v 39 := (fun tmp => c397 m n288 tmp)
  have p376 : m.v 39 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n377 tmp)
  have p1487 : m.v 167 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_trans p289 p376 tmp)
  have n1488 : ¬ m.v 29 = m.v 165 := (fun tmp => c2366 m tmp p1487)
  have n550 : ¬ m.v 103 ≤ m.v 167 := (fun tmp => c587 m n287 tmp)
  have p549 : m.v 167 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n550 tmp)
  have n396 : ¬ m.hi 751 := (fun tmp => c698 m tmp n437)
  have n369 : ¬ m.hi 743 := (fun tmp => c669 m tmp n396)
  have n631 : ¬ m.v 95 ≤ m.v 103 := (fun tmp => c677 m n369 tmp)
  have p630 : m.v 103 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n631 tmp)
  have p2227 : m.v 167 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_trans p549 p630 tmp)
  have n2228 : ¬ m.v 93 = m.v 165 := (fun tmp => c4166 m tmp p2227)
  have n556 : ¬ m.v 87 ≤ m.v 103 := (fun tmp => c593 m n287 tmp)
  have p555 : m.v 103 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n556 tmp)
  have p969 : m.v 103 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p555 p59 tmp)
  have n625 : ¬ m.v 103 ≤ m.v 231 := (fun tmp => c671 m n369 tmp)
  have p624 : m.v 231 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n625 tmp)
  have p1475 : m.v 231 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p624 p969 tmp)
  have n1476 : ¬ m.v 21 = m.v 229 := (fun tmp => c2340 m tmp p1475)
  have p2215 : m.v 231 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_trans p624 p555 tmp)
  have n2216 : ¬ m.v 85 = m.v 229 := (fun tmp => c4140 m tmp p2215)
  have n180 : ¬ m.hi 175 := (fun tmp => c330 m tmp n315)
  have n318 : ¬ m.v 47 ≤ m.v 175 := (fun tmp => c334 m n180 tmp)
  have p317 : m.v 175 ≤ m.v 47 := Classical.byContradiction (fun tmp => neg_total n318 tmp)
  have n405 : ¬ m.v 31 ≤ m.v 47 := (fun tmp => c427 m n316 tmp)
  have p404 : m.v 47 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_total n405 tmp)
  have p1524 : m.v 175 ≤ m.v 31 := Classical.byContradiction (fun tmp => neg_trans p317 p404 tmp)
  have n1525 : ¬ m.v 28 = m.v 165 := (fun tmp => c2456 m tmp p1524)
  have n574 : ¬ m.v 111 ≤ m.v 175 := (fun tmp => c615 m n315 tmp)
  have p573 : m.v 175 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n574 tmp)
  have n657 : ¬ m.v 95 ≤ m.v 111 := (fun tmp => c707 m n396 tmp)
  have p656 : m.v 111 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_total n657 tmp)
  have p2264 : m.v 175 ≤ m.v 95 := Classical.byContradiction (fun tmp => neg_trans p573 p656 tmp)
  have n2265 : ¬ m.v 92 = m.v 165 := (fun tmp => c4256 m tmp p2264)
  have p1006 : m.v 111 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p579 p59 tmp)
  have n651 : ¬ m.v 111 ≤ m.v 239 := (fun tmp => c701 m n396 tmp)
  have p650 : m.v 239 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n651 tmp)
  have p1512 : m.v 239 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p650 p1006 tmp)
  have n1513 : ¬ m.v 20 = m.v 229 := (fun tmp => c2430 m tmp p1512)
  have p2252 : m.v 239 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_trans p650 p579 tmp)
  have n2253 : ¬ m.v 84 = m.v 229 := (fun tmp => c4230 m tmp p2252)
  have n445 : ¬ m.v 39 ≤ m.v 47 := (fun tmp => c469 m n397 tmp)
  have p444 : m.v 47 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_total n445 tmp)
  have p1635 : m.v 175 ≤ m.v 39 := Classical.byContradiction (fun tmp => neg_trans p317 p444 tmp)
  have n1636 : ¬ m.v 28 = m.v 157 := (fun tmp => c2726 m tmp p1635)
  have n696 : ¬ m.v 103 ≤ m.v 111 := (fun tmp => c749 m n437 tmp)
  have p695 : m.v 111 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_total n696 tmp)
  have p2375 : m.v 175 ≤ m.v 103 := Classical.byContradiction (fun tmp => neg_trans p573 p695 tmp)
  have n2376 : ¬ m.v 92 = m.v 157 := (fun tmp => c4526 m tmp p2375)
  have n690 : ¬ m.v 111 ≤ m.v 303 := (fun tmp => c743 m n437 tmp)
  have p689 : m.v 303 ≤ m.v 111 := Classical.byContradiction (fun tmp => neg_total n690 tmp)
  have p2363 : m.v 303 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_trans p689 p579 tmp)
  have n2364 : ¬ m.v 83 = m.v 229 := (fun tmp => c4500 m tmp p2363)
  have p1623 : m.v 303 ≤ m.v 23 := Classical.byContradiction (fun tmp => neg_trans p689 p1006 tmp)
  have n1624 : ¬ m.v 19 = m.v 229 := (fun tmp => c2700 m tmp p1623)
  have n661 : ¬ m.v 93 ≤ m.v 95 := (fun tmp => c711 m n396 tmp)
  have n1408 : ¬ m.v 29 ≤ m.v 95 := (fun tmp => neg_trans p86 tmp n661)
  have n220 : ¬ m.hi 669 := (fun tmp => c514 m tmp n259)
  have n500 : ¬ m.v 83 ≤ m.v 85 := (fun tmp => c527 m n220 tmp)
  have p499 : m.v 85 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_total n500 tmp)
  have p2951 : m.v 101 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p531 p499 tmp)
  have p523 : m.v 87 ≤ m.v 83 := Classical.byContradiction (fun tmp => neg_trans p3234 p2951 tmp)
  have n246 : ¬ m.hi 671 := (fun tmp => c553 m tmp p523)
  have n520 : ¬ m.v 87 ≤ m.v 95 := (fun tmp => c550 m n246 tmp)
  have n3110 : ¬ m.v 85 ≤ m.v 95 := (fun tmp => neg_trans p583 tmp n520)
  have n3383 : ¬ m.v 101 ≤ m.v 95 := (fun tmp => neg_trans p3234 tmp n520)
  have p519 : m.v 95 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_total n520 tmp)
  have n492 : ¬ m.v 85 ≤ m.v 157 := (fun tmp => c519 m n220 tmp)
  have n536 : ¬ m.v 84 ≤ m.v 85 := (fun tmp => c568 m n259 tmp)
  have p535 : m.v 85 ≤ m.v 84 := Classical.byContradiction (fun tmp => neg_total n536 tmp)
  have n2592 : ¬ m.v 84 ≤ m.v 157 := (fun tmp => neg_trans p535 tmp n492)
  have n2598 : ¬ m.v 84 = m.v 157 := (fun tmp => neg_eq_left tmp n2592)
  have n496 : ¬ m.v 85 ≤ m.v 93 := (fun tmp => c523 m n220 tmp)
  have n2962 : ¬ m.v 84 ≤ m.v 93 := (fun tmp => neg_trans p535 tmp n496)
  have n2968 : ¬ m.v 84 = m.v 93 := (fun tmp => neg_eq_left tmp n2962)
  have n2950 : ¬ m.v 83 ≤ m.v 101 := (fun tmp => neg_trans tmp p531 n500)
  have n2956 : ¬ m.v 83 = m.v 101 := (fun tmp => neg_eq_left tmp n2950)
  have n528 : ¬ m.v 85 ≤ m.v 165 := (fun tmp => c560 m n259 tmp)
  have p527 : m.v 165 ≤ m.v 85 := Classical.byContradiction (fun tmp => neg_total n528 tmp)
  have n2580 : ¬ m.v 83 ≤ m.v 165 := (fun tmp => neg_trans tmp p527 n500)
  have n2586 : ¬ m.v 83 = m.v 165 := (fun tmp => neg_eq_left tmp n2580)
  have n272 : ¬ m.v 20 ≤ m.v 21 := (fun tmp => c283 m n126 tmp)
  have n2960 : ¬ m.v 20 ≤ m.v 29 := (fun tmp => neg_trans tmp p227 n272)
  have n2959 : ¬ m.v 20 = m.v 29 := (fun tmp => neg_eq_left tmp n2960)
  have n1852 : ¬ m.v 20 ≤ m.v 157 := (fun tmp => neg_trans tmp p223 n272)
  have n1858 : ¬ m.v 20 = m.v 157 := (fun tmp => neg_eq_left tmp n1852)
  have n268 : ¬ m.v 21 ≤ m.v 37 := (fun tmp => c279 m n126 tmp)
  have n2948 : ¬ m.v 19 ≤ m.v 37 := (fun tmp => neg_trans p231 tmp n268)
  have n2947 : ¬ m.v 19 = m.v 37 := (fun tmp => neg_eq_left tmp n2948)
  have n964 : ¬ m.v 21 ≤ m.v 101 := (fun tmp => neg_trans p32 tmp n532)
  have n1406 : ¬ m.v 21 ≤ m.v 87 := (fun tmp => neg_trans tmp p3234 n964)
  have n1840 : ¬ m.v 19 ≤ m.v 165 := (fun tmp => neg_trans p1148 tmp n528)
  have n1846 : ¬ m.v 19 = m.v 165 := (fun tmp => neg_eq_left tmp n1840)
  have n2278 : ¬ m.v 101 = m.v 156 := (fun tmp => c4309 m tmp p2280)
  have p2458 : m.v 156 ≤ m.v 95 := Classical.byContradiction (fun tmp => c99872 m p2280 tmp p3240)
  have p2680 : m.v 156 ≤ m.v 87 := Classical.byContradiction (fun tmp => neg_trans p2458 p519 tmp)
  have n2383 : ¬ m.v 93 ≤ m.v 156 := (fun tmp => neg_trans tmp p2458 n661)
  have n2605 : ¬ m.v 85 ≤ m.v 156 := (fun tmp => neg_trans tmp p2458 n3110)
  have n2272 : ¬ m.v 101 ≤ m.v 156 := (fun tmp => neg_trans tmp p2458 n3383)
  have n1643 : ¬ m.v 29 ≤ m.v 156 := (fun tmp => neg_trans tmp p2458 n1408)
  have n1865 : ¬ m.v 21 ≤ m.v 156 := (fun tmp => neg_trans tmp p2680 n1406)
  have n2389 : ¬ m.v 93 = m.v 156 := (fun tmp => neg_eq_left tmp n2383)
  have n2611 : ¬ m.v 85 = m.v 156 := (fun tmp => neg_eq_left tmp n2605)
  have n1532 : ¬ m.v 37 ≤ m.v 156 := (fun tmp => neg_trans p127 tmp n2272)
  have n1649 : ¬ m.v 29 = m.v 156 := (fun tmp => neg_eq_left tmp n1643)
  have n1871 : ¬ m.v 21 = m.v 156 := (fun tmp => neg_eq_left tmp n1865)
  have p2981 : m.v 85 = m.v 92 := Classical.byContradiction (fun tmp => c7316 m n2216 n2228 n2241 n2253 n2265 n2278 n2364 n2376 n2389 n2586 n2598 n2611 n2956 n2968 tmp)
  have n1538 : ¬ m.v 37 = m.v 156 := (fun tmp => neg_eq_left tmp n1532)
  have n2971 : ¬ m.v 21 = m.v 28 := (fun tmp => c6015 m tmp p2981)
  exact c7301 m n1476 n1488 n1501 n1513 n1525 n1538 n1624 n1636 n1649 n1846 n1858 n1871 n2947 n2959 n2971

theorem c99884 (m : Model) : ¬ m.v 28 = m.v 84 → ¬ m.v 28 = m.v 83 → ¬ m.v 20 = m.v 83 → ¬ m.v 12 = m.v 19 → ¬ m.v 12 = m.v 83 → False := by
  intro n936 n973 n1121 n2231 n1491
  have n949 : ¬ m.v 11 = m.v 156 := (fun tmp => c99825 m tmp)
  have n912 : ¬ m.v 12 = m.v 156 := (fun tmp => c99685 m tmp)
  have n924 : ¬ m.v 20 = m.v 92 := (fun tmp => c99627 m tmp)
  have n1097 : ¬ m.v 10 = m.v 156 := (fun tmp => c99826 m tmp)
  have n1109 : ¬ m.v 19 = m.v 84 := (fun tmp => c99830 m tmp)
  have n961 : ¬ m.v 19 = m.v 92 := (fun tmp => c99829 m tmp)
  have n1467 : ¬ m.v 10 = m.v 92 := (fun tmp => c99838 m tmp)
  have n2207 : ¬ m.v 10 = m.v 28 := (fun tmp => c99828 m tmp)
  have n2219 : ¬ m.v 11 = m.v 20 := (fun tmp => c99839 m tmp)
  have n1479 : ¬ m.v 11 = m.v 84 := (fun tmp => c99840 m tmp)
  exact c7281 m n912 n924 n936 n949 n961 n973 n1097 n1109 n1121 n1467 n1479 n1491 n2207 n2219 n2231

theorem c99885 (m : Model) : ¬ m.v 29 = m.v 83 → ¬ m.v 29 = m.v 85 → ¬ m.v 21 = m.v 83 → ¬ m.v 13 = m.v 19 → ¬ m.v 13 = m.v 83 → False := by
  intro n1010 n946 n1158 n2268 n1528
  have n986 : ¬ m.v 11 = m.v 157 := (fun tmp => c99793 m tmp)
  have n921 : ¬ m.v 13 = m.v 157 := (fun tmp => c99686 m tmp)
  have n1134 : ¬ m.v 10 = m.v 157 := (fun tmp => c99794 m tmp)
  have n1146 : ¬ m.v 19 = m.v 85 := (fun tmp => c99798 m tmp)
  have n933 : ¬ m.v 21 = m.v 93 := (fun tmp => c99628 m tmp)
  have n1504 : ¬ m.v 10 = m.v 93 := (fun tmp => c99814 m tmp)
  have n1516 : ¬ m.v 11 = m.v 85 := (fun tmp => c99824 m tmp)
  have n998 : ¬ m.v 19 = m.v 93 := (fun tmp => c99797 m tmp)
  have n2244 : ¬ m.v 10 = m.v 29 := (fun tmp => c99796 m tmp)
  have n2256 : ¬ m.v 11 = m.v 21 := (fun tmp => c99823 m tmp)
  exact c7282 m n921 n933 n946 n986 n998 n1010 n1134 n1146 n1158 n1504 n1516 n1528 n2244 n2256 n2268

theorem c99886 (m : Model) : ¬ m.v 22 = m.v 83 → ¬ m.v 30 = m.v 86 → ¬ m.v 14 = m.v 83 → ¬ m.v 14 = m.v 19 → ¬ m.v 30 = m.v 83 → False := by
  intro n1195 n947 n1565 n2305 n1047
  have n1023 : ¬ m.v 11 = m.v 158 := (fun tmp => c99747 m tmp)
  have n934 : ¬ m.v 22 = m.v 94 := (fun tmp => c99629 m tmp)
  have n1035 : ¬ m.v 19 = m.v 94 := (fun tmp => c99751 m tmp)
  have n1171 : ¬ m.v 10 = m.v 158 := (fun tmp => c99748 m tmp)
  have n922 : ¬ m.v 14 = m.v 158 := (fun tmp => c99687 m tmp)
  have n1183 : ¬ m.v 19 = m.v 86 := (fun tmp => c99752 m tmp)
  have n1541 : ¬ m.v 10 = m.v 94 := (fun tmp => c99781 m tmp)
  have n1553 : ¬ m.v 11 = m.v 86 := (fun tmp => c99783 m tmp)
  have n2281 : ¬ m.v 10 = m.v 30 := (fun tmp => c99750 m tmp)
  have n2293 : ¬ m.v 11 = m.v 22 := (fun tmp => c99782 m tmp)
  exact c7283 m n922 n934 n947 n1023 n1035 n1047 n1171 n1183 n1195 n1541 n1553 n1565 n2281 n2293 n2305

theorem c99887 (m : Model) : ¬ m.v 15 = m.v 83 → ¬ m.v 23 = m.v 83 → ¬ m.v 31 = m.v 87 → ¬ m.v 31 = m.v 83 → ¬ m.v 15 = m.v 19 → False := by
  intro n1602 n1232 n948 n1084 n2342
  have n2330 : ¬ m.v 11 = m.v 23 := (fun tmp => c99709 m tmp)
  have n923 : ¬ m.v 15 = m.v 159 := (fun tmp => c99684 m tmp)
  have n2318 : ¬ m.v 10 = m.v 31 := (fun tmp => c99690 m tmp)
  have n935 : ¬ m.v 23 = m.v 95 := (fun tmp => c99583 m tmp)
  have n1072 : ¬ m.v 19 = m.v 95 := (fun tmp => c99630 m tmp)
  have n1220 : ¬ m.v 19 = m.v 87 := (fun tmp => c99691 m tmp)
  have n1208 : ¬ m.v 10 = m.v 159 := (fun tmp => c99688 m tmp)
  have n1578 : ¬ m.v 10 = m.v 95 := (fun tmp => c99710 m tmp)
  have n1590 : ¬ m.v 11 = m.v 87 := (fun tmp => c99707 m tmp)
  have n1060 : ¬ m.v 11 = m.v 159 := (fun tmp => c99683 m tmp)
  exact c7284 m n923 n935 n948 n1060 n1072 n1084 n1208 n1220 n1232 n1578 n1590 n1602 n2318 n2330 n2342

theorem c99888 (m : Model) : ¬ m.v 111 = m.v 238 → ¬ m.v 95 = m.v 110 → ¬ m.v 94 = m.v 375 → ¬ m.v 111 = m.v 247 → ¬ m.v 110 = m.v 247 → ¬ m.v 95 = m.v 375 → ¬ m.v 119 = m.v 239 → ¬ m.v 119 = m.v 238 → ¬ m.v 94 = m.v 239 → ¬ m.v 93 = m.v 119 → ¬ m.v 94 = m.v 111 → ¬ m.v 93 = m.v 375 → ¬ m.v 93 = m.v 247 → ¬ m.v 95 = m.v 238 → False := by
  intro n2798 n3462 n2736 n2711 n2748 n2699 n2724 n2761 n2932 n3437 n3449 n2773 n2920 n2945
  have n2785 : ¬ m.v 110 = m.v 239 := (fun tmp => c99468 m tmp)
  exact c7329 m n2699 n2711 n2724 n2736 n2748 n2761 n2773 n2785 n2798 n2920 n2932 n2945 n3437 n3449 n3462

theorem c100651 (m : Model) : m.v 12 ≤ m.v 21 → ¬ m.v 12 ≤ m.v 13 → False := by
  intro p2368 n138
  have p38 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99764 m tmp)
  exact neg_trans p2368 p38 n138

theorem c100654 (m : Model) : m.v 21 ≤ m.v 28 → m.v 12 ≤ m.v 21 → False := by
  intro p2972 p2368
  have n79 : ¬ m.v 12 ≤ m.v 28 := (fun tmp => c99714 m tmp)
  exact neg_trans p2368 p2972 n79

theorem c100663 (m : Model) : ¬ m.v 12 ≤ m.v 15 → m.v 12 ≤ m.v 23 → False := by
  intro n166 p2442
  have p65 : m.v 23 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99642 m tmp)
  exact neg_trans p2442 p65 n166

theorem c100672 (m : Model) : m.v 12 ≤ m.v 29 → ¬ m.v 12 ≤ m.v 21 → False := by
  intro p2590 n2368
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  exact neg_trans p2590 p227 n2368

theorem c100683 (m : Model) : ¬ m.v 12 ≤ m.v 15 → m.v 12 ≤ m.v 31 → False := by
  intro n166 p2664
  have p120 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99603 m tmp)
  exact neg_trans p2664 p120 n166

theorem c100717 (m : Model) : m.v 12 ≤ m.v 85 → ¬ m.v 12 ≤ m.v 13 → False := by
  intro p1628 n138
  have p34 : m.v 85 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99762 m tmp)
  exact neg_trans p1628 p34 n138

theorem c100724 (m : Model) : m.v 12 ≤ m.v 86 → ¬ m.v 12 ≤ m.v 14 → False := by
  intro p1665 n152
  have p48 : m.v 86 ≤ m.v 14 := Classical.byContradiction (fun tmp => c99701 m tmp)
  exact neg_trans p1665 p48 n152

theorem c100731 (m : Model) : m.v 12 ≤ m.v 87 → ¬ m.v 12 ≤ m.v 15 → False := by
  intro p1702 n166
  have p61 : m.v 87 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99639 m tmp)
  exact neg_trans p1702 p61 n166

theorem c100740 (m : Model) : m.v 12 ≤ m.v 93 → ¬ m.v 12 ≤ m.v 21 → False := by
  intro p1850 n2368
  have p928 : m.v 93 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99743 m tmp)
  exact neg_trans p1850 p928 n2368

theorem c100742 (m : Model) : m.v 12 ≤ m.v 93 → ¬ m.v 12 ≤ m.v 29 → False := by
  intro p1850 n2590
  have p86 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99717 m tmp)
  exact neg_trans p1850 p86 n2590

theorem c100754 (m : Model) : m.v 12 ≤ m.v 95 → ¬ m.v 12 ≤ m.v 15 → False := by
  intro p1924 n166
  have p116 : m.v 95 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99601 m tmp)
  exact neg_trans p1924 p116 n166

theorem c100760 (m : Model) : m.v 12 ≤ m.v 95 → m.v 95 ≤ m.v 92 → False := by
  intro p1924 p634
  have n75 : ¬ m.v 12 ≤ m.v 92 := (fun tmp => c99712 m tmp)
  exact neg_trans p1924 p634 n75

theorem c100834 (m : Model) : m.v 10 ≤ m.v 101 → ¬ m.v 13 ≤ m.v 101 → False := by
  intro p1616 n130
  have p42 : m.v 13 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99767 m tmp)
  exact neg_trans p42 p1616 n130

theorem c100849 (m : Model) : m.v 11 ≤ m.v 101 → ¬ m.v 13 ≤ m.v 101 → False := by
  intro p1838 n130
  have p96 : m.v 13 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99722 m tmp)
  exact neg_trans p96 p1838 n130

theorem c100871 (m : Model) : ¬ m.v 13 ≤ m.v 19 → m.v 13 ≤ m.v 20 → False := by
  intro n2269 p2380
  have p218 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99737 m tmp)
  exact neg_trans p2380 p218 n2269

theorem c100876 (m : Model) : m.v 13 ≤ m.v 22 → ¬ m.v 13 ≤ m.v 14 → False := by
  intro p2479 n179
  have p52 : m.v 22 ≤ m.v 14 := Classical.byContradiction (fun tmp => c99703 m tmp)
  exact neg_trans p2479 p52 n179

theorem c100882 (m : Model) : ¬ m.v 13 ≤ m.v 15 → m.v 13 ≤ m.v 23 → False := by
  intro n193 p2516
  have p65 : m.v 23 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99642 m tmp)
  exact neg_trans p2516 p65 n193

theorem c100885 (m : Model) : m.v 23 ≤ m.v 29 → m.v 13 ≤ m.v 23 → False := by
  intro p3120 p2516
  have n93 : ¬ m.v 13 ≤ m.v 29 := (fun tmp => c99651 m tmp)
  exact neg_trans p2516 p3120 n93

theorem c100890 (m : Model) : m.v 13 ≤ m.v 28 → ¬ m.v 13 ≤ m.v 20 → False := by
  intro p2602 n2380
  have p214 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99735 m tmp)
  exact neg_trans p2602 p214 n2380

theorem c100891 (m : Model) : m.v 13 ≤ m.v 28 → m.v 28 ≤ m.v 21 → False := by
  intro p2602 p2973
  have n39 : ¬ m.v 13 ≤ m.v 21 := (fun tmp => c99697 m tmp)
  exact neg_trans p2602 p2973 n39

theorem c100894 (m : Model) : m.v 13 ≤ m.v 28 → m.v 28 ≤ m.v 157 → False := by
  intro p2602 p1630
  have n915 : ¬ m.v 13 ≤ m.v 157 := (fun tmp => c99739 m tmp)
  exact neg_trans p2602 p1630 n915

theorem c100902 (m : Model) : ¬ m.v 13 ≤ m.v 15 → m.v 13 ≤ m.v 31 → False := by
  intro n193 p2738
  have p120 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99603 m tmp)
  exact neg_trans p2738 p120 n193

theorem c100905 (m : Model) : m.v 13 ≤ m.v 31 → ¬ m.v 13 ≤ m.v 23 → False := by
  intro p2738 n2516
  have p253 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99580 m tmp)
  exact neg_trans p2738 p253 n2516

theorem c100931 (m : Model) : m.v 13 ≤ m.v 83 → m.v 83 ≤ m.v 21 → False := by
  intro p1529 p1160
  have n39 : ¬ m.v 13 ≤ m.v 21 := (fun tmp => c99697 m tmp)
  exact neg_trans p1529 p1160 n39

theorem c100939 (m : Model) : m.v 13 ≤ m.v 84 → m.v 84 ≤ m.v 21 → False := by
  intro p1640 p1271
  have n39 : ¬ m.v 13 ≤ m.v 21 := (fun tmp => c99697 m tmp)
  exact neg_trans p1640 p1271 n39

theorem c100943 (m : Model) : m.v 13 ≤ m.v 86 → ¬ m.v 13 ≤ m.v 14 → False := by
  intro p1739 n179
  have p48 : m.v 86 ≤ m.v 14 := Classical.byContradiction (fun tmp => c99701 m tmp)
  exact neg_trans p1739 p48 n179

theorem c100950 (m : Model) : m.v 13 ≤ m.v 87 → ¬ m.v 13 ≤ m.v 15 → False := by
  intro p1776 n193
  have p61 : m.v 87 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99639 m tmp)
  exact neg_trans p1776 p61 n193

theorem c100960 (m : Model) : m.v 13 ≤ m.v 92 → ¬ m.v 13 ≤ m.v 28 → False := by
  intro p1862 n2602
  have p72 : m.v 92 ≤ m.v 28 := Classical.byContradiction (fun tmp => c99768 m tmp)
  exact neg_trans p1862 p72 n2602

theorem c100973 (m : Model) : m.v 13 ≤ m.v 95 → ¬ m.v 13 ≤ m.v 15 → False := by
  intro p1998 n193
  have p116 : m.v 95 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99601 m tmp)
  exact neg_trans p1998 p116 n193

theorem c100975 (m : Model) : m.v 13 ≤ m.v 95 → ¬ m.v 13 ≤ m.v 23 → False := by
  intro p1998 n2516
  have p932 : m.v 95 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99584 m tmp)
  exact neg_trans p1998 p932 n2516

theorem c101017 (m : Model) : m.v 13 ≤ m.v 229 → m.v 229 ≤ m.v 21 → False := by
  intro p1100 p1471
  have n39 : ¬ m.v 13 ≤ m.v 21 := (fun tmp => c99697 m tmp)
  exact neg_trans p1100 p1471 n39

theorem c101021 (m : Model) : m.v 13 ≤ m.v 229 → m.v 229 ≤ m.v 157 → False := by
  intro p1100 p729
  have n915 : ¬ m.v 13 ≤ m.v 157 := (fun tmp => c99739 m tmp)
  exact neg_trans p1100 p729 n915

theorem c101054 (m : Model) : m.v 10 ≤ m.v 102 → ¬ m.v 14 ≤ m.v 102 → False := by
  intro p1653 n144
  have p56 : m.v 14 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99705 m tmp)
  exact neg_trans p56 p1653 n144

theorem c101056 (m : Model) : m.v 10 ≤ m.v 110 → ¬ m.v 14 ≤ m.v 110 → False := by
  intro p1727 n171
  have p56 : m.v 14 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99705 m tmp)
  exact neg_trans p56 p1727 n171

theorem c101057 (m : Model) : m.v 10 ≤ m.v 111 → ¬ m.v 14 ≤ m.v 111 → False := by
  intro p1764 n2183
  have p56 : m.v 14 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99705 m tmp)
  exact neg_trans p56 p1764 n2183

theorem c101121 (m : Model) : ¬ m.v 14 ≤ m.v 15 → m.v 14 ≤ m.v 31 → False := by
  intro n206 p2775
  have p120 : m.v 31 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99603 m tmp)
  exact neg_trans p2775 p120 n206

theorem c101169 (m : Model) : m.v 14 ≤ m.v 87 → ¬ m.v 14 ≤ m.v 15 → False := by
  intro p1813 n206
  have p61 : m.v 87 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99639 m tmp)
  exact neg_trans p1813 p61 n206

theorem c101192 (m : Model) : m.v 14 ≤ m.v 95 → ¬ m.v 14 ≤ m.v 15 → False := by
  intro p2035 n206
  have p116 : m.v 95 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99601 m tmp)
  exact neg_trans p2035 p116 n206

theorem c101270 (m : Model) : m.v 10 ≤ m.v 47 → ¬ m.v 15 ≤ m.v 47 → False := by
  intro p2504 n189
  have p69 : m.v 15 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99646 m tmp)
  exact neg_trans p69 p2504 n189

theorem c101271 (m : Model) : m.v 10 ≤ m.v 55 → ¬ m.v 15 ≤ m.v 55 → False := by
  intro p2541 n202
  have p69 : m.v 15 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99646 m tmp)
  exact neg_trans p69 p2541 n202

theorem c101274 (m : Model) : m.v 10 ≤ m.v 103 → ¬ m.v 15 ≤ m.v 103 → False := by
  intro p1690 n158
  have p69 : m.v 15 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99646 m tmp)
  exact neg_trans p69 p1690 n158

theorem c101276 (m : Model) : m.v 10 ≤ m.v 111 → ¬ m.v 15 ≤ m.v 111 → False := by
  intro p1764 n185
  have p69 : m.v 15 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99646 m tmp)
  exact neg_trans p69 p1764 n185

theorem c101277 (m : Model) : m.v 10 ≤ m.v 119 → ¬ m.v 15 ≤ m.v 119 → False := by
  intro p1801 n198
  have p69 : m.v 15 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99646 m tmp)
  exact neg_trans p69 p1801 n198

theorem c101283 (m : Model) : m.v 11 ≤ m.v 39 → ¬ m.v 15 ≤ m.v 39 → False := by
  intro p2652 n162
  have p124 : m.v 15 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99605 m tmp)
  exact neg_trans p124 p2652 n162

theorem c101285 (m : Model) : m.v 11 ≤ m.v 47 → ¬ m.v 15 ≤ m.v 47 → False := by
  intro p2726 n189
  have p124 : m.v 15 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99605 m tmp)
  exact neg_trans p124 p2726 n189

theorem c101286 (m : Model) : m.v 11 ≤ m.v 55 → ¬ m.v 15 ≤ m.v 55 → False := by
  intro p2763 n202
  have p124 : m.v 15 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99605 m tmp)
  exact neg_trans p124 p2763 n202

theorem c101289 (m : Model) : m.v 11 ≤ m.v 103 → ¬ m.v 15 ≤ m.v 103 → False := by
  intro p1912 n158
  have p124 : m.v 15 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99605 m tmp)
  exact neg_trans p124 p1912 n158

theorem c101291 (m : Model) : m.v 11 ≤ m.v 111 → ¬ m.v 15 ≤ m.v 111 → False := by
  intro p1986 n185
  have p124 : m.v 15 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99605 m tmp)
  exact neg_trans p124 p1986 n185

theorem c101292 (m : Model) : m.v 11 ≤ m.v 119 → ¬ m.v 15 ≤ m.v 119 → False := by
  intro p2023 n198
  have p124 : m.v 15 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99605 m tmp)
  exact neg_trans p124 p2023 n198

theorem c101309 (m : Model) : ¬ m.v 15 ≤ m.v 19 → m.v 15 ≤ m.v 20 → False := by
  intro n2343 p2454
  have p218 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99737 m tmp)
  exact neg_trans p2454 p218 n2343

theorem c101315 (m : Model) : ¬ m.v 15 ≤ m.v 19 → m.v 15 ≤ m.v 21 → False := by
  intro n2343 p2528
  have p231 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99673 m tmp)
  exact neg_trans p2528 p231 n2343

theorem c101329 (m : Model) : m.v 15 ≤ m.v 28 → m.v 28 ≤ m.v 23 → False := by
  intro p2676 p3047
  have n66 : ¬ m.v 15 ≤ m.v 23 := (fun tmp => c99590 m tmp)
  exact neg_trans p2676 p3047 n66

theorem c101335 (m : Model) : m.v 15 ≤ m.v 29 → ¬ m.v 15 ≤ m.v 21 → False := by
  intro p2750 n2528
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  exact neg_trans p2750 p227 n2528

theorem c101336 (m : Model) : m.v 29 ≤ m.v 23 → m.v 15 ≤ m.v 29 → False := by
  intro p3121 p2750
  have n66 : ¬ m.v 15 ≤ m.v 23 := (fun tmp => c99590 m tmp)
  exact neg_trans p2750 p3121 n66

theorem c101368 (m : Model) : ¬ m.v 15 ≤ m.v 19 → m.v 15 ≤ m.v 83 → False := by
  intro n2343 p1603
  have p4 : m.v 83 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99832 m tmp)
  exact neg_trans p1603 p4 n2343

theorem c101369 (m : Model) : m.v 83 ≤ m.v 23 → m.v 15 ≤ m.v 83 → False := by
  intro p1234 p1603
  have n66 : ¬ m.v 15 ≤ m.v 23 := (fun tmp => c99590 m tmp)
  exact neg_trans p1603 p1234 n66

theorem c101370 (m : Model) : m.v 83 ≤ m.v 31 → m.v 15 ≤ m.v 83 → False := by
  intro p1086 p1603
  have n121 : ¬ m.v 15 ≤ m.v 31 := (fun tmp => c99567 m tmp)
  exact neg_trans p1603 p1086 n121

theorem c101375 (m : Model) : m.v 15 ≤ m.v 84 → ¬ m.v 15 ≤ m.v 19 → False := by
  intro p1714 n2343
  have p1111 : m.v 84 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99831 m tmp)
  exact neg_trans p1714 p1111 n2343

theorem c101377 (m : Model) : m.v 15 ≤ m.v 84 → m.v 84 ≤ m.v 23 → False := by
  intro p1714 p1345
  have n66 : ¬ m.v 15 ≤ m.v 23 := (fun tmp => c99590 m tmp)
  exact neg_trans p1714 p1345 n66

theorem c101406 (m : Model) : m.v 15 ≤ m.v 93 → ¬ m.v 15 ≤ m.v 29 → False := by
  intro p2010 n2750
  have p86 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99717 m tmp)
  exact neg_trans p2010 p86 n2750

theorem c101522 (m : Model) : m.v 19 ≤ m.v 13 → m.v 13 ≤ m.v 20 → False := by
  intro p2270 p2380
  have n219 : ¬ m.v 19 ≤ m.v 20 := (fun tmp => c99667 m tmp)
  exact neg_trans p2270 p2380 n219

theorem c101525 (m : Model) : m.v 19 ≤ m.v 13 → m.v 13 ≤ m.v 28 → False := by
  intro p2270 p2602
  have n217 : ¬ m.v 19 ≤ m.v 28 := (fun tmp => c99666 m tmp)
  exact neg_trans p2270 p2602 n217

theorem c101529 (m : Model) : m.v 19 ≤ m.v 13 → m.v 13 ≤ m.v 84 → False := by
  intro p2270 p1640
  have n1110 : ¬ m.v 19 ≤ m.v 84 := (fun tmp => c99792 m tmp)
  exact neg_trans p2270 p1640 n1110

theorem c101535 (m : Model) : m.v 19 ≤ m.v 14 → m.v 14 ≤ m.v 20 → False := by
  intro p2307 p2417
  have n219 : ¬ m.v 19 ≤ m.v 20 := (fun tmp => c99667 m tmp)
  exact neg_trans p2307 p2417 n219

theorem c101536 (m : Model) : m.v 19 ≤ m.v 14 → m.v 14 ≤ m.v 21 → False := by
  intro p2307 p2491
  have n232 : ¬ m.v 19 ≤ m.v 21 := (fun tmp => c99612 m tmp)
  exact neg_trans p2307 p2491 n232

theorem c101548 (m : Model) : m.v 19 ≤ m.v 15 → m.v 15 ≤ m.v 20 → False := by
  intro p2344 p2454
  have n219 : ¬ m.v 19 ≤ m.v 20 := (fun tmp => c99667 m tmp)
  exact neg_trans p2344 p2454 n219

theorem c101549 (m : Model) : m.v 19 ≤ m.v 15 → m.v 15 ≤ m.v 21 → False := by
  intro p2344 p2528
  have n232 : ¬ m.v 19 ≤ m.v 21 := (fun tmp => c99612 m tmp)
  exact neg_trans p2344 p2528 n232

theorem c101551 (m : Model) : m.v 19 ≤ m.v 15 → m.v 15 ≤ m.v 28 → False := by
  intro p2344 p2676
  have n217 : ¬ m.v 19 ≤ m.v 28 := (fun tmp => c99666 m tmp)
  exact neg_trans p2344 p2676 n217

theorem c101552 (m : Model) : m.v 19 ≤ m.v 15 → m.v 15 ≤ m.v 29 → False := by
  intro p2344 p2750
  have n230 : ¬ m.v 19 ≤ m.v 29 := (fun tmp => c99611 m tmp)
  exact neg_trans p2344 p2750 n230

theorem c101554 (m : Model) : m.v 19 ≤ m.v 15 → m.v 15 ≤ m.v 83 → False := by
  intro p2344 p1603
  have n5 : ¬ m.v 19 ≤ m.v 83 := (fun tmp => c99800 m tmp)
  exact neg_trans p2344 p1603 n5

theorem c101555 (m : Model) : m.v 19 ≤ m.v 15 → m.v 15 ≤ m.v 84 → False := by
  intro p2344 p1714
  have n1110 : ¬ m.v 19 ≤ m.v 84 := (fun tmp => c99792 m tmp)
  exact neg_trans p2344 p1714 n1110

theorem c101568 (m : Model) : m.v 19 ≤ m.v 37 → m.v 37 ≤ m.v 31 → False := by
  intro p2948 p3380
  have n256 : ¬ m.v 19 ≤ m.v 31 := (fun tmp => c99559 m tmp)
  exact neg_trans p2948 p3380 n256

theorem c101879 (m : Model) : ¬ m.v 20 ≤ m.v 21 → m.v 12 ≤ m.v 21 → False := by
  intro n272 p2368
  have p24 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99809 m tmp)
  exact neg_trans p24 p2368 n272

theorem c101880 (m : Model) : ¬ m.v 20 ≤ m.v 22 → m.v 12 ≤ m.v 22 → False := by
  intro n286 p2405
  have p24 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99809 m tmp)
  exact neg_trans p24 p2405 n286

theorem c101881 (m : Model) : m.v 12 ≤ m.v 23 → ¬ m.v 20 ≤ m.v 23 → False := by
  intro p2442 n300
  have p24 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99809 m tmp)
  exact neg_trans p24 p2442 n300

theorem c101898 (m : Model) : m.v 12 ≤ m.v 165 → ¬ m.v 20 ≤ m.v 165 → False := by
  intro p989 n266
  have p24 : m.v 20 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99809 m tmp)
  exact neg_trans p24 p989 n266

theorem c101907 (m : Model) : m.v 20 ≤ m.v 13 → m.v 13 ≤ m.v 28 → False := by
  intro p2381 p2602
  have n215 : ¬ m.v 20 ≤ m.v 28 := (fun tmp => c99665 m tmp)
  exact neg_trans p2381 p2602 n215

theorem c101909 (m : Model) : m.v 20 ≤ m.v 13 → m.v 13 ≤ m.v 92 → False := by
  intro p2381 p1862
  have n925 : ¬ m.v 20 ≤ m.v 92 := (fun tmp => c99788 m tmp)
  exact neg_trans p2381 p1862 n925

theorem c101913 (m : Model) : m.v 15 ≤ m.v 28 → m.v 20 ≤ m.v 15 → False := by
  intro p2676 p2455
  have n215 : ¬ m.v 20 ≤ m.v 28 := (fun tmp => c99665 m tmp)
  exact neg_trans p2455 p2676 n215

theorem c101914 (m : Model) : m.v 15 ≤ m.v 84 → m.v 20 ≤ m.v 15 → False := by
  intro p1714 p2455
  have n19 : ¬ m.v 20 ≤ m.v 84 := (fun tmp => c99755 m tmp)
  exact neg_trans p2455 p1714 n19

theorem c101931 (m : Model) : m.v 19 ≤ m.v 229 → ¬ m.v 20 ≤ m.v 229 → False := by
  intro p1618 n1507
  have p218 : m.v 20 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99737 m tmp)
  exact neg_trans p218 p1618 n1507

theorem c101947 (m : Model) : m.v 20 ≤ m.v 29 → ¬ m.v 20 ≤ m.v 21 → False := by
  intro p2960 n272
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  exact neg_trans p2960 p227 n272

theorem c101949 (m : Model) : m.v 29 ≤ m.v 92 → m.v 20 ≤ m.v 29 → False := by
  intro p1273 p2960
  have n925 : ¬ m.v 20 ≤ m.v 92 := (fun tmp => c99788 m tmp)
  exact neg_trans p2960 p1273 n925

theorem c101975 (m : Model) : m.v 20 ≤ m.v 55 → m.v 55 ≤ m.v 28 → False := by
  intro p3244 p3393
  have n215 : ¬ m.v 20 ≤ m.v 28 := (fun tmp => c99665 m tmp)
  exact neg_trans p3244 p3393 n215

theorem c101981 (m : Model) : m.v 20 ≤ m.v 85 → ¬ m.v 20 ≤ m.v 21 → False := by
  intro p1258 n272
  have p32 : m.v 85 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99761 m tmp)
  exact neg_trans p1258 p32 n272

theorem c101986 (m : Model) : m.v 20 ≤ m.v 86 → ¬ m.v 20 ≤ m.v 22 → False := by
  intro p1295 n286
  have p46 : m.v 86 ≤ m.v 22 := Classical.byContradiction (fun tmp => c99700 m tmp)
  exact neg_trans p1295 p46 n286

theorem c101991 (m : Model) : m.v 20 ≤ m.v 87 → ¬ m.v 20 ≤ m.v 23 → False := by
  intro p1332 n300
  have p59 : m.v 87 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99638 m tmp)
  exact neg_trans p1332 p59 n300

theorem c102008 (m : Model) : m.v 20 ≤ m.v 157 → ¬ m.v 20 ≤ m.v 21 → False := by
  intro p1852 n272
  have p223 : m.v 157 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99669 m tmp)
  exact neg_trans p1852 p223 n272

theorem c102010 (m : Model) : ¬ m.v 20 ≤ m.v 29 → m.v 20 ≤ m.v 157 → False := by
  intro n2960 p1852
  have p221 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99668 m tmp)
  exact neg_trans p1852 p221 n2960

theorem c102070 (m : Model) : m.v 10 ≤ m.v 37 → ¬ m.v 21 ≤ m.v 37 → False := by
  intro p2356 n268
  have p40 : m.v 21 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99765 m tmp)
  exact neg_trans p40 p2356 n268

theorem c102079 (m : Model) : m.v 10 ≤ m.v 165 → ¬ m.v 21 ≤ m.v 165 → False := by
  intro p1246 n264
  have p40 : m.v 21 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99765 m tmp)
  exact neg_trans p40 p1246 n264

theorem c102085 (m : Model) : m.v 11 ≤ m.v 37 → ¬ m.v 21 ≤ m.v 37 → False := by
  intro p2578 n268
  have p2258 : m.v 21 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99813 m tmp)
  exact neg_trans p2258 p2578 n268

theorem c102104 (m : Model) : ¬ m.v 21 ≤ m.v 22 → m.v 13 ≤ m.v 22 → False := by
  intro n314 p2479
  have p38 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99764 m tmp)
  exact neg_trans p38 p2479 n314

theorem c102105 (m : Model) : m.v 13 ≤ m.v 23 → ¬ m.v 21 ≤ m.v 23 → False := by
  intro p2516 n328
  have p38 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99764 m tmp)
  exact neg_trans p38 p2516 n328

theorem c102116 (m : Model) : m.v 13 ≤ m.v 84 → ¬ m.v 21 ≤ m.v 84 → False := by
  intro p1640 n1270
  have p38 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99764 m tmp)
  exact neg_trans p38 p1640 n1270

theorem c102122 (m : Model) : m.v 13 ≤ m.v 165 → ¬ m.v 21 ≤ m.v 165 → False := by
  intro p952 n264
  have p38 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99764 m tmp)
  exact neg_trans p38 p952 n264

theorem c102124 (m : Model) : ¬ m.v 21 ≤ m.v 175 → m.v 13 ≤ m.v 175 → False := by
  intro n322 p1065
  have p38 : m.v 21 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99764 m tmp)
  exact neg_trans p38 p1065 n322

theorem c102134 (m : Model) : m.v 15 ≤ m.v 29 → m.v 21 ≤ m.v 15 → False := by
  intro p2750 p2529
  have n228 : ¬ m.v 21 ≤ m.v 29 := (fun tmp => c99610 m tmp)
  exact neg_trans p2529 p2750 n228

theorem c102139 (m : Model) : m.v 19 ≤ m.v 15 → ¬ m.v 21 ≤ m.v 15 → False := by
  intro p2344 n2529
  have p231 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99673 m tmp)
  exact neg_trans p231 p2344 n2529

theorem c102140 (m : Model) : m.v 19 ≤ m.v 37 → ¬ m.v 21 ≤ m.v 37 → False := by
  intro p2948 n268
  have p231 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99673 m tmp)
  exact neg_trans p231 p2948 n268

theorem c102146 (m : Model) : ¬ m.v 21 ≤ m.v 165 → m.v 19 ≤ m.v 165 → False := by
  intro n264 p1840
  have p231 : m.v 21 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99673 m tmp)
  exact neg_trans p231 p1840 n264

theorem c102167 (m : Model) : m.v 21 ≤ m.v 28 → ¬ m.v 21 ≤ m.v 12 → False := by
  intro p2972 n2369
  have p78 : m.v 28 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99771 m tmp)
  exact neg_trans p2972 p78 n2369

theorem c102168 (m : Model) : m.v 21 ≤ m.v 28 → ¬ m.v 21 ≤ m.v 20 → False := by
  intro p2972 n271
  have p214 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99735 m tmp)
  exact neg_trans p2972 p214 n271

theorem c102170 (m : Model) : m.v 21 ≤ m.v 28 → m.v 28 ≤ m.v 93 → False := by
  intro p2972 p1260
  have n927 : ¬ m.v 21 ≤ m.v 93 := (fun tmp => c99742 m tmp)
  exact neg_trans p2972 p1260 n927

theorem c102180 (m : Model) : m.v 31 ≤ m.v 93 → m.v 21 ≤ m.v 31 → False := by
  intro p1421 p3108
  have n927 : ¬ m.v 21 ≤ m.v 93 := (fun tmp => c99742 m tmp)
  exact neg_trans p3108 p1421 n927

theorem c102184 (m : Model) : m.v 37 ≤ m.v 93 → m.v 21 ≤ m.v 37 → False := by
  intro p1125 p268
  have n927 : ¬ m.v 21 ≤ m.v 93 := (fun tmp => c99742 m tmp)
  exact neg_trans p268 p1125 n927

theorem c102197 (m : Model) : m.v 21 ≤ m.v 83 → m.v 83 ≤ m.v 29 → False := by
  intro p1159 p1012
  have n228 : ¬ m.v 21 ≤ m.v 29 := (fun tmp => c99610 m tmp)
  exact neg_trans p1159 p1012 n228

theorem c102207 (m : Model) : m.v 21 ≤ m.v 86 → ¬ m.v 21 ≤ m.v 22 → False := by
  intro p1369 n314
  have p46 : m.v 86 ≤ m.v 22 := Classical.byContradiction (fun tmp => c99700 m tmp)
  exact neg_trans p1369 p46 n314

theorem c102212 (m : Model) : m.v 21 ≤ m.v 87 → ¬ m.v 21 ≤ m.v 23 → False := by
  intro p1406 n328
  have p59 : m.v 87 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99638 m tmp)
  exact neg_trans p1406 p59 n328

theorem c102245 (m : Model) : m.v 21 ≤ m.v 159 → ¬ m.v 21 ≤ m.v 31 → False := by
  intro p2000 n3108
  have p247 : m.v 159 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99577 m tmp)
  exact neg_trans p2000 p247 n3108

theorem c102256 (m : Model) : m.v 167 ≤ m.v 157 → m.v 21 ≤ m.v 167 → False := by
  intro p3372 p2111
  have n224 : ¬ m.v 21 ≤ m.v 157 := (fun tmp => c99608 m tmp)
  exact neg_trans p2111 p3372 n224

theorem c102292 (m : Model) : m.v 10 ≤ m.v 38 → ¬ m.v 22 ≤ m.v 38 → False := by
  intro p2393 n282
  have p54 : m.v 22 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99704 m tmp)
  exact neg_trans p54 p2393 n282

theorem c102294 (m : Model) : m.v 10 ≤ m.v 46 → ¬ m.v 22 ≤ m.v 46 → False := by
  intro p2467 n310
  have p54 : m.v 22 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99704 m tmp)
  exact neg_trans p54 p2467 n310

theorem c102329 (m : Model) : m.v 14 ≤ m.v 23 → ¬ m.v 22 ≤ m.v 23 → False := by
  intro p2553 n342
  have p52 : m.v 22 ≤ m.v 14 := Classical.byContradiction (fun tmp => c99703 m tmp)
  exact neg_trans p52 p2553 n342

theorem c102348 (m : Model) : ¬ m.v 22 ≤ m.v 183 → m.v 14 ≤ m.v 183 → False := by
  intro n336 p1067
  have p52 : m.v 22 ≤ m.v 14 := Classical.byContradiction (fun tmp => c99703 m tmp)
  exact neg_trans p52 p1067 n336

theorem c102399 (m : Model) : m.v 22 ≤ m.v 31 → ¬ m.v 22 ≤ m.v 23 → False := by
  intro p3145 n342
  have p253 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99580 m tmp)
  exact neg_trans p3145 p253 n342

theorem c102433 (m : Model) : m.v 22 ≤ m.v 87 → ¬ m.v 22 ≤ m.v 23 → False := by
  intro p1443 n342
  have p59 : m.v 87 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99638 m tmp)
  exact neg_trans p1443 p59 n342

theorem c102464 (m : Model) : m.v 22 ≤ m.v 159 → ¬ m.v 22 ≤ m.v 23 → False := by
  intro p2037 n342
  have p249 : m.v 159 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99578 m tmp)
  exact neg_trans p2037 p249 n342

theorem c102514 (m : Model) : m.v 10 ≤ m.v 39 → ¬ m.v 23 ≤ m.v 39 → False := by
  intro p2430 n296
  have p67 : m.v 23 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99644 m tmp)
  exact neg_trans p67 p2430 n296

theorem c102516 (m : Model) : m.v 10 ≤ m.v 47 → ¬ m.v 23 ≤ m.v 47 → False := by
  intro p2504 n324
  have p67 : m.v 23 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99644 m tmp)
  exact neg_trans p67 p2504 n324

theorem c102517 (m : Model) : m.v 10 ≤ m.v 55 → ¬ m.v 23 ≤ m.v 55 → False := by
  intro p2541 n338
  have p67 : m.v 23 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99644 m tmp)
  exact neg_trans p67 p2541 n338

theorem c102525 (m : Model) : m.v 10 ≤ m.v 175 → ¬ m.v 23 ≤ m.v 175 → False := by
  intro p1394 n320
  have p67 : m.v 23 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99644 m tmp)
  exact neg_trans p67 p1394 n320

theorem c102526 (m : Model) : m.v 10 ≤ m.v 183 → ¬ m.v 23 ≤ m.v 183 → False := by
  intro p1431 n334
  have p67 : m.v 23 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99644 m tmp)
  exact neg_trans p67 p1431 n334

theorem c102531 (m : Model) : m.v 11 ≤ m.v 47 → ¬ m.v 23 ≤ m.v 47 → False := by
  intro p2726 n324
  have p2332 : m.v 23 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99708 m tmp)
  exact neg_trans p2332 p2726 n324

theorem c102561 (m : Model) : ¬ m.v 23 ≤ m.v 47 → m.v 15 ≤ m.v 47 → False := by
  intro n324 p189
  have p65 : m.v 23 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99642 m tmp)
  exact neg_trans p65 p189 n324

theorem c102563 (m : Model) : ¬ m.v 23 ≤ m.v 83 → m.v 15 ≤ m.v 83 → False := by
  intro n1233 p1603
  have p65 : m.v 23 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99642 m tmp)
  exact neg_trans p65 p1603 n1233

theorem c102564 (m : Model) : m.v 15 ≤ m.v 84 → ¬ m.v 23 ≤ m.v 84 → False := by
  intro p1714 n1344
  have p65 : m.v 23 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99642 m tmp)
  exact neg_trans p65 p1714 n1344

theorem c102571 (m : Model) : m.v 15 ≤ m.v 175 → ¬ m.v 23 ≤ m.v 175 → False := by
  intro p993 n320
  have p65 : m.v 23 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99642 m tmp)
  exact neg_trans p65 p993 n320

theorem c102572 (m : Model) : m.v 15 ≤ m.v 183 → ¬ m.v 23 ≤ m.v 183 → False := by
  intro p1030 n334
  have p65 : m.v 23 ≤ m.v 15 := Classical.byContradiction (fun tmp => c99642 m tmp)
  exact neg_trans p65 p1030 n334

theorem c102590 (m : Model) : m.v 19 ≤ m.v 167 → ¬ m.v 23 ≤ m.v 167 → False := by
  intro p1914 n292
  have p257 : m.v 23 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99582 m tmp)
  exact neg_trans p257 p1914 n292

theorem c102592 (m : Model) : m.v 19 ≤ m.v 175 → ¬ m.v 23 ≤ m.v 175 → False := by
  intro p1988 n320
  have p257 : m.v 23 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99582 m tmp)
  exact neg_trans p257 p1988 n320

theorem c102614 (m : Model) : m.v 23 ≤ m.v 29 → ¬ m.v 23 ≤ m.v 13 → False := by
  intro p3120 n2517
  have p92 : m.v 29 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99720 m tmp)
  exact neg_trans p3120 p92 n2517

theorem c102615 (m : Model) : m.v 23 ≤ m.v 29 → ¬ m.v 23 ≤ m.v 21 → False := by
  intro p3120 n327
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  exact neg_trans p3120 p227 n327

theorem c102617 (m : Model) : m.v 23 ≤ m.v 29 → m.v 29 ≤ m.v 95 → False := by
  intro p3120 p1408
  have n931 : ¬ m.v 23 ≤ m.v 95 := (fun tmp => c99561 m tmp)
  exact neg_trans p3120 p1408 n931

theorem c102624 (m : Model) : m.v 23 ≤ m.v 37 → m.v 37 ≤ m.v 31 → False := by
  intro p3231 p3380
  have n254 : ¬ m.v 23 ≤ m.v 31 := (fun tmp => c99558 m tmp)
  exact neg_trans p3231 p3380 n254

theorem c102674 (m : Model) : m.v 23 ≤ m.v 156 → m.v 156 ≤ m.v 87 → False := by
  intro p1939 p2680
  have n60 : ¬ m.v 23 ≤ m.v 87 := (fun tmp => c99587 m tmp)
  exact neg_trans p1939 p2680 n60

theorem c102675 (m : Model) : m.v 23 ≤ m.v 156 → m.v 156 ≤ m.v 95 → False := by
  intro p1939 p2458
  have n931 : ¬ m.v 23 ≤ m.v 95 := (fun tmp => c99561 m tmp)
  exact neg_trans p1939 p2458 n931

theorem c102694 (m : Model) : m.v 23 ≤ m.v 166 → m.v 166 ≤ m.v 159 → False := by
  intro p2161 p3422
  have n250 : ¬ m.v 23 ≤ m.v 159 := (fun tmp => c99556 m tmp)
  exact neg_trans p2161 p3422 n250

theorem c102709 (m : Model) : m.v 23 ≤ m.v 231 → m.v 231 ≤ m.v 31 → False := by
  intro p1474 p372
  have n254 : ¬ m.v 23 ≤ m.v 31 := (fun tmp => c99558 m tmp)
  exact neg_trans p1474 p372 n254

theorem c102723 (m : Model) : m.v 23 ≤ m.v 303 → m.v 303 ≤ m.v 95 → False := by
  intro p1622 p2585
  have n931 : ¬ m.v 23 ≤ m.v 95 := (fun tmp => c99561 m tmp)
  exact neg_trans p1622 p2585 n931

theorem c102766 (m : Model) : m.v 12 ≤ m.v 29 → ¬ m.v 28 ≤ m.v 29 → False := by
  intro p2590 n355
  have p78 : m.v 28 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99771 m tmp)
  exact neg_trans p78 p2590 n355

theorem c102768 (m : Model) : m.v 12 ≤ m.v 31 → ¬ m.v 28 ≤ m.v 31 → False := by
  intro p2664 n381
  have p78 : m.v 28 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99771 m tmp)
  exact neg_trans p78 p2664 n381

theorem c102785 (m : Model) : ¬ m.v 28 ≤ m.v 229 → m.v 12 ≤ m.v 229 → False := by
  intro n349 p1137
  have p78 : m.v 28 ≤ m.v 12 := Classical.byContradiction (fun tmp => c99771 m tmp)
  exact neg_trans p78 p1137 n349

theorem c102818 (m : Model) : m.v 20 ≤ m.v 29 → ¬ m.v 28 ≤ m.v 29 → False := by
  intro p2960 n355
  have p214 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99735 m tmp)
  exact neg_trans p214 p2960 n355

theorem c102820 (m : Model) : m.v 20 ≤ m.v 31 → ¬ m.v 28 ≤ m.v 31 → False := by
  intro p3034 n381
  have p214 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99735 m tmp)
  exact neg_trans p214 p3034 n381

theorem c102827 (m : Model) : m.v 20 ≤ m.v 83 → ¬ m.v 28 ≤ m.v 83 → False := by
  intro p1122 n974
  have p214 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99735 m tmp)
  exact neg_trans p214 p1122 n974

theorem c102837 (m : Model) : ¬ m.v 28 ≤ m.v 229 → m.v 20 ≤ m.v 229 → False := by
  intro n349 p1507
  have p214 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99735 m tmp)
  exact neg_trans p214 p1507 n349

theorem c102839 (m : Model) : m.v 20 ≤ m.v 231 → ¬ m.v 28 ≤ m.v 231 → False := by
  intro p1581 n375
  have p214 : m.v 28 ≤ m.v 20 := Classical.byContradiction (fun tmp => c99735 m tmp)
  exact neg_trans p214 p1581 n375

theorem c102850 (m : Model) : ¬ m.v 28 ≤ m.v 21 → m.v 28 ≤ m.v 29 → False := by
  intro n2973 p355
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  exact neg_trans p355 p227 n2973

theorem c102851 (m : Model) : m.v 29 ≤ m.v 92 → m.v 28 ≤ m.v 29 → False := by
  intro p1273 p355
  have n73 : ¬ m.v 28 ≤ m.v 92 := (fun tmp => c99711 m tmp)
  exact neg_trans p355 p1273 n73

theorem c102858 (m : Model) : ¬ m.v 28 ≤ m.v 23 → m.v 28 ≤ m.v 31 → False := by
  intro n3047 p381
  have p253 : m.v 31 ≤ m.v 23 := Classical.byContradiction (fun tmp => c99580 m tmp)
  exact neg_trans p381 p253 n3047

theorem c102861 (m : Model) : m.v 37 ≤ m.v 92 → m.v 28 ≤ m.v 37 → False := by
  intro p1162 p353
  have n73 : ¬ m.v 28 ≤ m.v 92 := (fun tmp => c99711 m tmp)
  exact neg_trans p353 p1162 n73

theorem c102873 (m : Model) : m.v 28 ≤ m.v 93 → ¬ m.v 28 ≤ m.v 29 → False := by
  intro p1260 n355
  have p86 : m.v 93 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99717 m tmp)
  exact neg_trans p1260 p86 n355

theorem c102883 (m : Model) : m.v 28 ≤ m.v 95 → ¬ m.v 28 ≤ m.v 31 → False := by
  intro p1334 n381
  have p114 : m.v 95 ≤ m.v 31 := Classical.byContradiction (fun tmp => c99600 m tmp)
  exact neg_trans p1334 p114 n381

theorem c102884 (m : Model) : m.v 28 ≤ m.v 95 → m.v 95 ≤ m.v 92 → False := by
  intro p1334 p634
  have n73 : ¬ m.v 28 ≤ m.v 92 := (fun tmp => c99711 m tmp)
  exact neg_trans p1334 p634 n73

theorem c102894 (m : Model) : m.v 28 ≤ m.v 157 → ¬ m.v 28 ≤ m.v 29 → False := by
  intro p1630 n355
  have p221 : m.v 157 ≤ m.v 29 := Classical.byContradiction (fun tmp => c99668 m tmp)
  exact neg_trans p1630 p221 n355

theorem c102931 (m : Model) : m.v 10 ≤ m.v 37 → ¬ m.v 29 ≤ m.v 37 → False := by
  intro p2356 n351
  have p2246 : m.v 29 ≤ m.v 10 := Classical.byContradiction (fun tmp => c99775 m tmp)
  exact neg_trans p2246 p2356 n351

theorem c102943 (m : Model) : m.v 11 ≤ m.v 37 → ¬ m.v 29 ≤ m.v 37 → False := by
  intro p2578 n351
  have p94 : m.v 29 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99721 m tmp)
  exact neg_trans p94 p2578 n351

theorem c102952 (m : Model) : ¬ m.v 29 ≤ m.v 229 → m.v 11 ≤ m.v 229 → False := by
  intro n347 p1248
  have p94 : m.v 29 ≤ m.v 11 := Classical.byContradiction (fun tmp => c99721 m tmp)
  exact neg_trans p94 p1248 n347

theorem c102961 (m : Model) : ¬ m.v 29 ≤ m.v 15 → m.v 13 ≤ m.v 15 → False := by
  intro n2751 p193
  have p92 : m.v 29 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99720 m tmp)
  exact neg_trans p92 p193 n2751

theorem c102965 (m : Model) : m.v 13 ≤ m.v 28 → ¬ m.v 29 ≤ m.v 28 → False := by
  intro p2602 n354
  have p92 : m.v 29 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99720 m tmp)
  exact neg_trans p92 p2602 n354

theorem c102966 (m : Model) : ¬ m.v 29 ≤ m.v 30 → m.v 13 ≤ m.v 30 → False := by
  intro n395 p2701
  have p92 : m.v 29 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99720 m tmp)
  exact neg_trans p92 p2701 n395

theorem c102967 (m : Model) : m.v 13 ≤ m.v 31 → ¬ m.v 29 ≤ m.v 31 → False := by
  intro p2738 n409
  have p92 : m.v 29 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99720 m tmp)
  exact neg_trans p92 p2738 n409

theorem c102984 (m : Model) : ¬ m.v 29 ≤ m.v 229 → m.v 13 ≤ m.v 229 → False := by
  intro n347 p1100
  have p92 : m.v 29 ≤ m.v 13 := Classical.byContradiction (fun tmp => c99720 m tmp)
  exact neg_trans p92 p1100 n347

theorem c102995 (m : Model) : m.v 19 ≤ m.v 37 → ¬ m.v 29 ≤ m.v 37 → False := by
  intro p2948 n351
  have p229 : m.v 29 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99672 m tmp)
  exact neg_trans p229 p2948 n351

theorem c103004 (m : Model) : ¬ m.v 29 ≤ m.v 229 → m.v 19 ≤ m.v 229 → False := by
  intro n347 p1618
  have p229 : m.v 29 ≤ m.v 19 := Classical.byContradiction (fun tmp => c99672 m tmp)
  exact neg_trans p229 p1618 n347

theorem c103012 (m : Model) : m.v 21 ≤ m.v 12 → ¬ m.v 29 ≤ m.v 12 → False := by
  intro p2369 n2591
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  exact neg_trans p227 p2369 n2591

theorem c103017 (m : Model) : ¬ m.v 29 ≤ m.v 23 → m.v 21 ≤ m.v 23 → False := by
  intro n3121 p328
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  exact neg_trans p227 p328 n3121

theorem c103018 (m : Model) : m.v 21 ≤ m.v 28 → ¬ m.v 29 ≤ m.v 28 → False := by
  intro p2972 n354
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  exact neg_trans p227 p2972 n354

theorem c103019 (m : Model) : m.v 21 ≤ m.v 30 → ¬ m.v 29 ≤ m.v 30 → False := by
  intro p3071 n395
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  exact neg_trans p227 p3071 n395

theorem c103020 (m : Model) : m.v 21 ≤ m.v 31 → ¬ m.v 29 ≤ m.v 31 → False := by
  intro p3108 n409
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  exact neg_trans p227 p3108 n409

theorem c103023 (m : Model) : m.v 21 ≤ m.v 39 → ¬ m.v 29 ≤ m.v 39 → False := by
  intro p3219 n3367
  have p227 : m.v 29 ≤ m.v 21 := Classical.byContradiction (fun tmp => c99671 m tmp)
  exact neg_trans p227 p3219 n3367


end RectangularCircumradii.Signed.Eight
