import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c1265 (m : Model) : m.v 26 = m.v 125 → ¬ m.v 26 ≤ m.v 125 → False := neg_eq_left

theorem c1266 (m : Model) : m.v 26 = m.v 125 → ¬ m.v 125 ≤ m.v 26 → False := neg_eq_right

theorem c1267 (m : Model) : m.v 26 = m.v 125 → m.v 12 ≤ m.v 69 → False := by
  intro e alt
  rw [perm305 m, perm326 m] at e
  rw [perm105 m, perm126 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c1268 (m : Model) : m.v 26 = m.v 125 → m.v 132 ≤ m.v 33 → False := by
  intro e alt
  rw [perm305 m, perm326 m] at e
  rw [perm426 m, perm405 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c1269 (m : Model) : m.v 33 = m.v 132 → ¬ m.v 33 ≤ m.v 132 → False := neg_eq_left

theorem c1270 (m : Model) : m.v 33 = m.v 132 → ¬ m.v 132 ≤ m.v 33 → False := neg_eq_right

theorem c1272 (m : Model) : m.v 33 = m.v 132 → m.v 26 ≤ m.v 125 → False := by
  intro e alt
  rw [perm405 m, perm426 m] at e
  rw [perm305 m, perm326 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 2)
  · exact alt

theorem c1273 (m : Model) : m.v 12 = m.v 69 → m.v 26 = m.v 125 → False := by
  intro e e₂
  rw [perm105 m, perm126 m] at e
  rw [perm305 m, perm326 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 3) (one_anchor (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1275 (m : Model) : m.v 26 = m.v 125 → m.v 33 = m.v 132 → False := by
  intro e e₂
  rw [perm305 m, perm326 m] at e
  rw [perm405 m, perm426 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 7) ≠ 4) (one_anchor (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) (m.hp 2) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1276 (m : Model) : m.v 13 = m.v 68 → ¬ m.v 13 ≤ m.v 68 → False := neg_eq_left

theorem c1277 (m : Model) : m.v 13 = m.v 68 → ¬ m.v 68 ≤ m.v 13 → False := neg_eq_right

theorem c1282 (m : Model) : m.v 27 = m.v 124 → ¬ m.v 27 ≤ m.v 124 → False := neg_eq_left

theorem c1283 (m : Model) : m.v 27 = m.v 124 → ¬ m.v 124 ≤ m.v 27 → False := neg_eq_right

theorem c1284 (m : Model) : m.v 27 = m.v 124 → m.outer 139 → m.v 68 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm306 m, perm325 m] at e
  rw [perm125 m, perm106 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1287 (m : Model) : m.v 27 = m.v 124 → ¬ m.outer 139 → m.v 131 ≤ m.v 34 → False := by
  intro e p alt
  rw [perm306 m, perm325 m] at e
  rw [perm425 m, perm406 m] at alt
  apply strict_cross (m.hp 4) (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1288 (m : Model) : m.v 34 = m.v 131 → ¬ m.v 34 ≤ m.v 131 → False := neg_eq_left

theorem c1289 (m : Model) : m.v 34 = m.v 131 → ¬ m.v 131 ≤ m.v 34 → False := neg_eq_right

theorem c1290 (m : Model) : m.v 34 = m.v 131 → m.outer 139 → m.v 68 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm406 m, perm425 m] at e
  rw [perm125 m, perm106 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1293 (m : Model) : m.v 34 = m.v 131 → ¬ m.outer 139 → m.v 27 ≤ m.v 124 → False := by
  intro e p alt
  rw [perm406 m, perm425 m] at e
  rw [perm306 m, perm325 m] at alt
  apply strict_cross (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (3 : Fin 7) < 4))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1294 (m : Model) : m.v 13 = m.v 68 → m.v 27 = m.v 124 → False := by
  intro e e₂
  rw [perm106 m, perm125 m] at e
  rw [perm306 m, perm325 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 3) (one_anchor (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1295 (m : Model) : m.v 13 = m.v 68 → m.v 34 = m.v 131 → False := by
  intro e e₂
  rw [perm106 m, perm125 m] at e
  rw [perm406 m, perm425 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 4) (one_anchor (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1296 (m : Model) : m.v 27 = m.v 124 → m.v 34 = m.v 131 → False := by
  intro e e₂
  rw [perm306 m, perm325 m] at e
  rw [perm406 m, perm425 m] at e₂
  exact m.ord.injective.ne (by decide : (3 : Fin 7) ≠ 4) (one_anchor (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1297 (m : Model) : m.v 10 = m.v 82 → ¬ m.v 10 ≤ m.v 82 → False := neg_eq_left

theorem c1298 (m : Model) : m.v 10 = m.v 82 → ¬ m.v 82 ≤ m.v 10 → False := neg_eq_right

theorem c1299 (m : Model) : m.v 10 = m.v 82 → m.v 131 ≤ m.v 17 → False := by
  intro e alt
  rw [perm103 m, perm145 m] at e
  rw [perm245 m, perm203 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c1301 (m : Model) : m.v 17 = m.v 131 → ¬ m.v 17 ≤ m.v 131 → False := neg_eq_left

theorem c1302 (m : Model) : m.v 17 = m.v 131 → ¬ m.v 131 ≤ m.v 17 → False := neg_eq_right

theorem c1305 (m : Model) : m.v 27 = m.v 237 → ¬ m.v 27 ≤ m.v 237 → False := neg_eq_left

theorem c1306 (m : Model) : m.v 27 = m.v 237 → ¬ m.v 237 ≤ m.v 27 → False := neg_eq_right

theorem c1308 (m : Model) : m.v 27 = m.v 237 → m.v 17 ≤ m.v 131 → False := by
  intro e alt
  rw [perm603 m, perm645 m] at e
  rw [perm203 m, perm245 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c1312 (m : Model) : m.v 11 = m.v 75 → ¬ m.v 11 ≤ m.v 75 → False := neg_eq_left

theorem c1313 (m : Model) : m.v 11 = m.v 75 → ¬ m.v 75 ≤ m.v 11 → False := neg_eq_right

theorem c1314 (m : Model) : m.v 11 = m.v 75 → m.v 124 ≤ m.v 18 → False := by
  intro e alt
  rw [perm104 m, perm135 m] at e
  rw [perm235 m, perm204 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c1316 (m : Model) : m.v 18 = m.v 124 → ¬ m.v 18 ≤ m.v 124 → False := neg_eq_left

theorem c1317 (m : Model) : m.v 18 = m.v 124 → ¬ m.v 124 ≤ m.v 18 → False := neg_eq_right

theorem c1320 (m : Model) : m.v 34 = m.v 188 → ¬ m.v 34 ≤ m.v 188 → False := neg_eq_left

theorem c1321 (m : Model) : m.v 34 = m.v 188 → ¬ m.v 188 ≤ m.v 34 → False := neg_eq_right

theorem c1323 (m : Model) : m.v 34 = m.v 188 → m.v 18 ≤ m.v 124 → False := by
  intro e alt
  rw [perm604 m, perm635 m] at e
  rw [perm204 m, perm235 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c1324 (m : Model) : m.v 11 = m.v 75 → m.v 18 = m.v 124 → False := by
  intro e e₂
  rw [perm104 m, perm135 m] at e
  rw [perm204 m, perm235 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 2) (one_anchor (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1327 (m : Model) : m.v 12 = m.v 74 → ¬ m.v 12 ≤ m.v 74 → False := neg_eq_left

theorem c1328 (m : Model) : m.v 12 = m.v 74 → ¬ m.v 74 ≤ m.v 12 → False := neg_eq_right

theorem c1333 (m : Model) : m.v 19 = m.v 123 → ¬ m.v 19 ≤ m.v 123 → False := neg_eq_left

theorem c1334 (m : Model) : m.v 19 = m.v 123 → ¬ m.v 123 ≤ m.v 19 → False := neg_eq_right

theorem c1335 (m : Model) : m.v 19 = m.v 123 → m.outer 180 → m.v 74 ≤ m.v 12 → False := by
  intro e p alt
  rw [perm205 m, perm234 m] at e
  rw [perm134 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1338 (m : Model) : m.v 19 = m.v 123 → ¬ m.outer 180 → m.v 181 ≤ m.v 41 → False := by
  intro e p alt
  rw [perm205 m, perm234 m] at e
  rw [perm634 m, perm605 m] at alt
  apply strict_cross (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1339 (m : Model) : m.v 41 = m.v 181 → ¬ m.v 41 ≤ m.v 181 → False := neg_eq_left

theorem c1340 (m : Model) : m.v 41 = m.v 181 → ¬ m.v 181 ≤ m.v 41 → False := neg_eq_right

theorem c1341 (m : Model) : m.v 41 = m.v 181 → m.outer 180 → m.v 74 ≤ m.v 12 → False := by
  intro e p alt
  rw [perm605 m, perm634 m] at e
  rw [perm134 m, perm105 m] at alt
  apply strict_cross (m.hp 1) (m.hp 6) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1343 (m : Model) : m.v 41 = m.v 181 → m.outer 180 → m.v 123 ≤ m.v 19 → False := by
  intro e p alt
  rw [perm605 m, perm634 m] at e
  rw [perm234 m, perm205 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1344 (m : Model) : m.v 41 = m.v 181 → ¬ m.outer 180 → m.v 19 ≤ m.v 123 → False := by
  intro e p alt
  rw [perm605 m, perm634 m] at e
  rw [perm205 m, perm234 m] at alt
  apply strict_cross (m.hp 2) (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1345 (m : Model) : m.v 12 = m.v 74 → m.v 19 = m.v 123 → False := by
  intro e e₂
  rw [perm105 m, perm134 m] at e
  rw [perm205 m, perm234 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 2) (one_anchor (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1348 (m : Model) : m.v 10 = m.v 83 → ¬ m.v 10 ≤ m.v 83 → False := neg_eq_left

theorem c1349 (m : Model) : m.v 10 = m.v 83 → ¬ m.v 83 ≤ m.v 10 → False := neg_eq_right

theorem c1350 (m : Model) : m.v 10 = m.v 83 → m.v 132 ≤ m.v 17 → False := by
  intro e alt
  rw [perm103 m, perm146 m] at e
  rw [perm246 m, perm203 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c1352 (m : Model) : m.v 17 = m.v 132 → ¬ m.v 17 ≤ m.v 132 → False := neg_eq_left

theorem c1353 (m : Model) : m.v 17 = m.v 132 → ¬ m.v 132 ≤ m.v 17 → False := neg_eq_right

theorem c1354 (m : Model) : m.v 17 = m.v 132 → m.v 10 ≤ m.v 83 → False := by
  intro e alt
  rw [perm203 m, perm246 m] at e
  rw [perm103 m, perm146 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c1356 (m : Model) : m.v 26 = m.v 237 → ¬ m.v 26 ≤ m.v 237 → False := neg_eq_left

theorem c1357 (m : Model) : m.v 26 = m.v 237 → ¬ m.v 237 ≤ m.v 26 → False := neg_eq_right

theorem c1358 (m : Model) : m.v 26 = m.v 237 → m.v 10 ≤ m.v 83 → False := by
  intro e alt
  rw [perm503 m, perm546 m] at e
  rw [perm103 m, perm146 m] at alt
  apply strict_cross (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c1359 (m : Model) : m.v 26 = m.v 237 → m.v 17 ≤ m.v 132 → False := by
  intro e alt
  rw [perm503 m, perm546 m] at e
  rw [perm203 m, perm246 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 4)
  · exact alt

theorem c1360 (m : Model) : m.v 10 = m.v 83 → m.v 17 = m.v 132 → False := by
  intro e e₂
  rw [perm103 m, perm146 m] at e
  rw [perm203 m, perm246 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 2) (one_anchor (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1361 (m : Model) : m.v 10 = m.v 83 → m.v 26 = m.v 237 → False := by
  intro e e₂
  rw [perm103 m, perm146 m] at e
  rw [perm503 m, perm546 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 5) (one_anchor (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1363 (m : Model) : m.v 11 = m.v 76 → ¬ m.v 11 ≤ m.v 76 → False := neg_eq_left

theorem c1364 (m : Model) : m.v 11 = m.v 76 → ¬ m.v 76 ≤ m.v 11 → False := neg_eq_right

theorem c1365 (m : Model) : m.v 11 = m.v 76 → m.v 125 ≤ m.v 18 → False := by
  intro e alt
  rw [perm104 m, perm136 m] at e
  rw [perm236 m, perm204 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c1367 (m : Model) : m.v 18 = m.v 125 → ¬ m.v 18 ≤ m.v 125 → False := neg_eq_left

theorem c1368 (m : Model) : m.v 18 = m.v 125 → ¬ m.v 125 ≤ m.v 18 → False := neg_eq_right

theorem c1369 (m : Model) : m.v 18 = m.v 125 → m.v 11 ≤ m.v 76 → False := by
  intro e alt
  rw [perm204 m, perm236 m] at e
  rw [perm104 m, perm136 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c1370 (m : Model) : m.v 18 = m.v 125 → m.v 188 ≤ m.v 33 → False := by
  intro e alt
  rw [perm204 m, perm236 m] at e
  rw [perm536 m, perm504 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c1371 (m : Model) : m.v 33 = m.v 188 → ¬ m.v 33 ≤ m.v 188 → False := neg_eq_left

theorem c1372 (m : Model) : m.v 33 = m.v 188 → ¬ m.v 188 ≤ m.v 33 → False := neg_eq_right

theorem c1374 (m : Model) : m.v 33 = m.v 188 → m.v 18 ≤ m.v 125 → False := by
  intro e alt
  rw [perm504 m, perm536 m] at e
  rw [perm204 m, perm236 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 3)
  · exact alt

theorem c1375 (m : Model) : m.v 11 = m.v 76 → m.v 18 = m.v 125 → False := by
  intro e e₂
  rw [perm104 m, perm136 m] at e
  rw [perm204 m, perm236 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 2) (one_anchor (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1377 (m : Model) : m.v 18 = m.v 125 → m.v 33 = m.v 188 → False := by
  intro e e₂
  rw [perm204 m, perm236 m] at e
  rw [perm504 m, perm536 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 5) (one_anchor (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1378 (m : Model) : m.v 13 = m.v 74 → ¬ m.v 13 ≤ m.v 74 → False := neg_eq_left

theorem c1383 (m : Model) : m.v 13 = m.v 74 → ¬ m.outer 181 → m.v 180 ≤ m.v 41 → False := by
  intro e p alt
  rw [perm106 m, perm134 m] at e
  rw [perm534 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 1) (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1384 (m : Model) : m.v 20 = m.v 123 → ¬ m.v 20 ≤ m.v 123 → False := neg_eq_left

theorem c1385 (m : Model) : m.v 20 = m.v 123 → ¬ m.v 123 ≤ m.v 20 → False := neg_eq_right

theorem c1386 (m : Model) : m.v 20 = m.v 123 → m.outer 181 → m.v 74 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm206 m, perm234 m] at e
  rw [perm134 m, perm106 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1389 (m : Model) : m.v 20 = m.v 123 → ¬ m.outer 181 → m.v 180 ≤ m.v 41 → False := by
  intro e p alt
  rw [perm206 m, perm234 m] at e
  rw [perm534 m, perm506 m] at alt
  apply strict_cross (m.hp 5) (m.hp 2) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1390 (m : Model) : m.v 41 = m.v 180 → ¬ m.v 41 ≤ m.v 180 → False := neg_eq_left

theorem c1391 (m : Model) : m.v 41 = m.v 180 → ¬ m.v 180 ≤ m.v 41 → False := neg_eq_right

theorem c1392 (m : Model) : m.v 41 = m.v 180 → m.outer 181 → m.v 74 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm506 m, perm534 m] at e
  rw [perm134 m, perm106 m] at alt
  apply strict_cross (m.hp 1) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1394 (m : Model) : m.v 41 = m.v 180 → m.outer 181 → m.v 123 ≤ m.v 20 → False := by
  intro e p alt
  rw [perm506 m, perm534 m] at e
  rw [perm234 m, perm206 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1395 (m : Model) : m.v 41 = m.v 180 → ¬ m.outer 181 → m.v 20 ≤ m.v 123 → False := by
  intro e p alt
  rw [perm506 m, perm534 m] at e
  rw [perm206 m, perm234 m] at alt
  apply strict_cross (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 5))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 5) (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1396 (m : Model) : m.v 13 = m.v 74 → m.v 20 = m.v 123 → False := by
  intro e e₂
  rw [perm106 m, perm134 m] at e
  rw [perm206 m, perm234 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 2) (one_anchor (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1397 (m : Model) : m.v 13 = m.v 74 → m.v 41 = m.v 180 → False := by
  intro e e₂
  rw [perm106 m, perm134 m] at e
  rw [perm506 m, perm534 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 5) (one_anchor (m.hp 1) (m.hp 5) (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1398 (m : Model) : m.v 20 = m.v 123 → m.v 41 = m.v 180 → False := by
  intro e e₂
  rw [perm206 m, perm234 m] at e
  rw [perm506 m, perm534 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 5) (one_anchor (m.hp 2) (m.hp 5) (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1399 (m : Model) : m.v 10 = m.v 90 → ¬ m.v 10 ≤ m.v 90 → False := neg_eq_left

theorem c1400 (m : Model) : m.v 10 = m.v 90 → ¬ m.v 90 ≤ m.v 10 → False := neg_eq_right

theorem c1401 (m : Model) : m.v 10 = m.v 90 → m.v 139 ≤ m.v 17 → False := by
  intro e alt
  rw [perm103 m, perm156 m] at e
  rw [perm256 m, perm203 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c1403 (m : Model) : m.v 17 = m.v 139 → ¬ m.v 17 ≤ m.v 139 → False := neg_eq_left

theorem c1404 (m : Model) : m.v 17 = m.v 139 → ¬ m.v 139 ≤ m.v 17 → False := neg_eq_right

theorem c1405 (m : Model) : m.v 17 = m.v 139 → m.v 10 ≤ m.v 90 → False := by
  intro e alt
  rw [perm203 m, perm256 m] at e
  rw [perm103 m, perm156 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c1407 (m : Model) : m.v 25 = m.v 237 → ¬ m.v 25 ≤ m.v 237 → False := neg_eq_left

theorem c1408 (m : Model) : m.v 25 = m.v 237 → ¬ m.v 237 ≤ m.v 25 → False := neg_eq_right

theorem c1409 (m : Model) : m.v 25 = m.v 237 → m.v 10 ≤ m.v 90 → False := by
  intro e alt
  rw [perm403 m, perm456 m] at e
  rw [perm103 m, perm156 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 5)
  · exact alt

theorem c1411 (m : Model) : m.v 10 = m.v 90 → m.v 17 = m.v 139 → False := by
  intro e e₂
  rw [perm103 m, perm156 m] at e
  rw [perm203 m, perm256 m] at e₂
  exact m.ord.injective.ne (by decide : (1 : Fin 7) ≠ 2) (one_anchor (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 6) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1414 (m : Model) : m.v 12 = m.v 76 → ¬ m.v 12 ≤ m.v 76 → False := neg_eq_left

theorem c1415 (m : Model) : m.v 12 = m.v 76 → ¬ m.v 76 ≤ m.v 12 → False := neg_eq_right

theorem c1416 (m : Model) : m.v 12 = m.v 76 → m.v 125 ≤ m.v 19 → False := by
  intro e alt
  rw [perm105 m, perm136 m] at e
  rw [perm236 m, perm205 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c1418 (m : Model) : m.v 19 = m.v 125 → ¬ m.v 19 ≤ m.v 125 → False := neg_eq_left

theorem c1419 (m : Model) : m.v 19 = m.v 125 → ¬ m.v 125 ≤ m.v 19 → False := neg_eq_right

theorem c1421 (m : Model) : m.v 19 = m.v 125 → m.v 181 ≤ m.v 33 → False := by
  intro e alt
  rw [perm205 m, perm236 m] at e
  rw [perm436 m, perm405 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 3)
  · exact alt

theorem c1422 (m : Model) : m.v 33 = m.v 181 → ¬ m.v 33 ≤ m.v 181 → False := neg_eq_left

theorem c1423 (m : Model) : m.v 33 = m.v 181 → ¬ m.v 181 ≤ m.v 33 → False := neg_eq_right

theorem c1429 (m : Model) : m.v 13 = m.v 75 → ¬ m.v 13 ≤ m.v 75 → False := neg_eq_left

theorem c1430 (m : Model) : m.v 13 = m.v 75 → ¬ m.v 75 ≤ m.v 13 → False := neg_eq_right

theorem c1435 (m : Model) : m.v 20 = m.v 124 → ¬ m.v 20 ≤ m.v 124 → False := neg_eq_left

theorem c1436 (m : Model) : m.v 20 = m.v 124 → ¬ m.v 124 ≤ m.v 20 → False := neg_eq_right

theorem c1437 (m : Model) : m.v 20 = m.v 124 → m.outer 188 → m.v 75 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm206 m, perm235 m] at e
  rw [perm135 m, perm106 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1438 (m : Model) : m.v 20 = m.v 124 → ¬ m.outer 188 → m.v 13 ≤ m.v 75 → False := by
  intro e p alt
  rw [perm206 m, perm235 m] at e
  rw [perm106 m, perm135 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1439 (m : Model) : m.v 20 = m.v 124 → m.outer 188 → m.v 34 ≤ m.v 180 → False := by
  intro e p alt
  rw [perm206 m, perm235 m] at e
  rw [perm406 m, perm435 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1440 (m : Model) : m.v 20 = m.v 124 → ¬ m.outer 188 → m.v 180 ≤ m.v 34 → False := by
  intro e p alt
  rw [perm206 m, perm235 m] at e
  rw [perm435 m, perm406 m] at alt
  apply strict_cross (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1441 (m : Model) : m.v 34 = m.v 180 → ¬ m.v 34 ≤ m.v 180 → False := neg_eq_left

theorem c1442 (m : Model) : m.v 34 = m.v 180 → ¬ m.v 180 ≤ m.v 34 → False := neg_eq_right

theorem c1443 (m : Model) : m.v 34 = m.v 180 → m.outer 188 → m.v 75 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm406 m, perm435 m] at e
  rw [perm135 m, perm106 m] at alt
  apply strict_cross (m.hp 1) (m.hp 4) (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1446 (m : Model) : m.v 34 = m.v 180 → ¬ m.outer 188 → m.v 20 ≤ m.v 124 → False := by
  intro e p alt
  rw [perm406 m, perm435 m] at e
  rw [perm206 m, perm235 m] at alt
  apply strict_cross (m.hp 2) (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 4))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1450 (m : Model) : m.v 11 = m.v 90 → ¬ m.v 11 ≤ m.v 90 → False := neg_eq_left

theorem c1451 (m : Model) : m.v 11 = m.v 90 → ¬ m.v 90 ≤ m.v 11 → False := neg_eq_right

theorem c1454 (m : Model) : m.v 18 = m.v 139 → ¬ m.v 18 ≤ m.v 139 → False := neg_eq_left

theorem c1455 (m : Model) : m.v 18 = m.v 139 → ¬ m.v 139 ≤ m.v 18 → False := neg_eq_right

theorem c1456 (m : Model) : m.v 18 = m.v 139 → m.v 11 ≤ m.v 90 → False := by
  intro e alt
  rw [perm204 m, perm256 m] at e
  rw [perm104 m, perm156 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c1457 (m : Model) : m.v 18 = m.v 139 → m.v 188 ≤ m.v 25 → False := by
  intro e alt
  rw [perm204 m, perm256 m] at e
  rw [perm356 m, perm304 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 0) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c1458 (m : Model) : m.v 25 = m.v 188 → ¬ m.v 25 ≤ m.v 188 → False := neg_eq_left

theorem c1459 (m : Model) : m.v 25 = m.v 188 → ¬ m.v 188 ≤ m.v 25 → False := neg_eq_right

theorem c1461 (m : Model) : m.v 25 = m.v 188 → m.v 18 ≤ m.v 139 → False := by
  intro e alt
  rw [perm304 m, perm356 m] at e
  rw [perm204 m, perm256 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 5)
  · exact alt

theorem c1465 (m : Model) : m.v 12 = m.v 83 → ¬ m.v 12 ≤ m.v 83 → False := neg_eq_left

theorem c1466 (m : Model) : m.v 12 = m.v 83 → ¬ m.v 83 ≤ m.v 12 → False := neg_eq_right

theorem c1467 (m : Model) : m.v 12 = m.v 83 → m.v 132 ≤ m.v 19 → False := by
  intro e alt
  rw [perm105 m, perm146 m] at e
  rw [perm246 m, perm205 m] at alt
  apply strict_cross (m.hp 2) (m.hp 1) (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c1469 (m : Model) : m.v 19 = m.v 132 → ¬ m.v 19 ≤ m.v 132 → False := neg_eq_left

theorem c1470 (m : Model) : m.v 19 = m.v 132 → ¬ m.v 132 ≤ m.v 19 → False := neg_eq_right

theorem c1471 (m : Model) : m.v 19 = m.v 132 → m.v 12 ≤ m.v 83 → False := by
  intro e alt
  rw [perm205 m, perm246 m] at e
  rw [perm105 m, perm146 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c1472 (m : Model) : m.v 19 = m.v 132 → m.v 181 ≤ m.v 26 → False := by
  intro e alt
  rw [perm205 m, perm246 m] at e
  rw [perm346 m, perm305 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 0) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c1473 (m : Model) : m.v 26 = m.v 181 → ¬ m.v 26 ≤ m.v 181 → False := neg_eq_left

theorem c1474 (m : Model) : m.v 26 = m.v 181 → ¬ m.v 181 ≤ m.v 26 → False := neg_eq_right

theorem c1475 (m : Model) : m.v 26 = m.v 181 → m.v 12 ≤ m.v 83 → False := by
  intro e alt
  rw [perm305 m, perm346 m] at e
  rw [perm105 m, perm146 m] at alt
  apply strict_cross (m.hp 1) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c1476 (m : Model) : m.v 26 = m.v 181 → m.v 19 ≤ m.v 132 → False := by
  intro e alt
  rw [perm305 m, perm346 m] at e
  rw [perm205 m, perm246 m] at alt
  apply strict_cross (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 5) (m.hp 4) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 5) (m.hp 4)
  · exact alt

theorem c1480 (m : Model) : m.v 13 = m.v 82 → ¬ m.v 13 ≤ m.v 82 → False := neg_eq_left

theorem c1486 (m : Model) : m.v 20 = m.v 131 → ¬ m.v 20 ≤ m.v 131 → False := neg_eq_left

theorem c1487 (m : Model) : m.v 20 = m.v 131 → ¬ m.v 131 ≤ m.v 20 → False := neg_eq_right

theorem c1488 (m : Model) : m.v 20 = m.v 131 → m.outer 237 → m.v 82 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm206 m, perm245 m] at e
  rw [perm145 m, perm106 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1489 (m : Model) : m.v 20 = m.v 131 → ¬ m.outer 237 → m.v 13 ≤ m.v 82 → False := by
  intro e p alt
  rw [perm206 m, perm245 m] at e
  rw [perm106 m, perm145 m] at alt
  apply strict_cross (m.hp 1) (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (1 : Fin 7) < 2))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1490 (m : Model) : m.v 20 = m.v 131 → m.outer 237 → m.v 27 ≤ m.v 180 → False := by
  intro e p alt
  rw [perm206 m, perm245 m] at e
  rw [perm306 m, perm345 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 5) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1491 (m : Model) : m.v 20 = m.v 131 → ¬ m.outer 237 → m.v 180 ≤ m.v 27 → False := by
  intro e p alt
  rw [perm206 m, perm245 m] at e
  rw [perm345 m, perm306 m] at alt
  apply strict_cross (m.hp 3) (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 0) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (2 : Fin 7) < 3))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 2) (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1492 (m : Model) : m.v 27 = m.v 180 → ¬ m.v 27 ≤ m.v 180 → False := neg_eq_left

theorem c1493 (m : Model) : m.v 27 = m.v 180 → ¬ m.v 180 ≤ m.v 27 → False := neg_eq_right

theorem c1500 (m : Model) : m.v 20 = m.v 131 → m.v 27 = m.v 180 → False := by
  intro e e₂
  rw [perm206 m, perm245 m] at e
  rw [perm306 m, perm345 m] at e₂
  exact m.ord.injective.ne (by decide : (2 : Fin 7) ≠ 3) (one_anchor (m.hp 2) (m.hp 3) (m.hp 0) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1501 (m : Model) : m.v 9 = m.v 25 → ¬ m.v 9 ≤ m.v 25 → False := neg_eq_left

theorem c1502 (m : Model) : m.v 9 = m.v 25 → ¬ m.v 25 ≤ m.v 9 → False := neg_eq_right

theorem c1503 (m : Model) : m.v 9 = m.v 25 → m.v 180 ≤ m.v 68 → False := by
  intro e alt
  rw [perm012 m, perm034 m] at e
  rw [perm534 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c1505 (m : Model) : m.v 68 = m.v 180 → ¬ m.v 68 ≤ m.v 180 → False := neg_eq_left

theorem c1506 (m : Model) : m.v 68 = m.v 180 → ¬ m.v 180 ≤ m.v 68 → False := neg_eq_right

theorem c1508 (m : Model) : m.v 68 = m.v 180 → m.v 181 ≤ m.v 69 → False := by
  intro e alt
  rw [perm512 m, perm534 m] at e
  rw [perm634 m, perm612 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 3) (m.hp 4) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c1509 (m : Model) : m.v 69 = m.v 181 → ¬ m.v 69 ≤ m.v 181 → False := neg_eq_left

theorem c1510 (m : Model) : m.v 69 = m.v 181 → ¬ m.v 181 ≤ m.v 69 → False := neg_eq_right

theorem c1512 (m : Model) : m.v 69 = m.v 181 → m.v 68 ≤ m.v 180 → False := by
  intro e alt
  rw [perm612 m, perm634 m] at e
  rw [perm512 m, perm534 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c1516 (m : Model) : m.v 10 = m.v 18 → ¬ m.v 10 ≤ m.v 18 → False := neg_eq_left

theorem c1517 (m : Model) : m.v 10 = m.v 18 → ¬ m.v 18 ≤ m.v 10 → False := neg_eq_right

theorem c1518 (m : Model) : m.v 10 = m.v 18 → m.v 131 ≤ m.v 75 → False := by
  intro e alt
  rw [perm013 m, perm024 m] at e
  rw [perm524 m, perm513 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c1520 (m : Model) : m.v 75 = m.v 131 → ¬ m.v 75 ≤ m.v 131 → False := neg_eq_left

theorem c1521 (m : Model) : m.v 75 = m.v 131 → ¬ m.v 131 ≤ m.v 75 → False := neg_eq_right

theorem c1523 (m : Model) : m.v 75 = m.v 131 → m.v 132 ≤ m.v 76 → False := by
  intro e alt
  rw [perm513 m, perm524 m] at e
  rw [perm624 m, perm613 m] at alt
  apply strict_cross (m.hp 6) (m.hp 5) (m.hp 2) (m.hp 4) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c1524 (m : Model) : m.v 76 = m.v 132 → ¬ m.v 76 ≤ m.v 132 → False := neg_eq_left

theorem c1525 (m : Model) : m.v 76 = m.v 132 → ¬ m.v 132 ≤ m.v 76 → False := neg_eq_right

theorem c1527 (m : Model) : m.v 76 = m.v 132 → m.v 75 ≤ m.v 131 → False := by
  intro e alt
  rw [perm613 m, perm624 m] at e
  rw [perm513 m, perm524 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c1530 (m : Model) : m.v 75 = m.v 131 → m.v 76 = m.v 132 → False := by
  intro e e₂
  rw [perm513 m, perm524 m] at e
  rw [perm613 m, perm624 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 7) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 4) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1531 (m : Model) : m.v 11 = m.v 17 → ¬ m.v 11 ≤ m.v 17 → False := neg_eq_left

theorem c1532 (m : Model) : m.v 11 = m.v 17 → ¬ m.v 17 ≤ m.v 11 → False := neg_eq_right

theorem c1534 (m : Model) : m.v 11 = m.v 17 → ¬ m.outer 466 → m.v 124 ≤ m.v 82 → False := by
  intro e p alt
  rw [perm014 m, perm023 m] at e
  rw [perm523 m, perm514 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1537 (m : Model) : m.v 82 = m.v 124 → ¬ m.v 82 ≤ m.v 124 → False := neg_eq_left

theorem c1538 (m : Model) : m.v 82 = m.v 124 → ¬ m.v 124 ≤ m.v 82 → False := neg_eq_right

theorem c1543 (m : Model) : m.v 83 = m.v 125 → ¬ m.v 83 ≤ m.v 125 → False := neg_eq_left

theorem c1544 (m : Model) : m.v 83 = m.v 125 → ¬ m.v 125 ≤ m.v 83 → False := neg_eq_right

theorem c1545 (m : Model) : m.v 83 = m.v 125 → m.outer 466 → m.v 17 ≤ m.v 11 → False := by
  intro e p alt
  rw [perm614 m, perm623 m] at e
  rw [perm023 m, perm014 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1546 (m : Model) : m.v 83 = m.v 125 → ¬ m.outer 466 → m.v 11 ≤ m.v 17 → False := by
  intro e p alt
  rw [perm614 m, perm623 m] at e
  rw [perm014 m, perm023 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1547 (m : Model) : m.v 83 = m.v 125 → m.outer 466 → m.v 124 ≤ m.v 82 → False := by
  intro e p alt
  rw [perm614 m, perm623 m] at e
  rw [perm523 m, perm514 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1548 (m : Model) : m.v 83 = m.v 125 → ¬ m.outer 466 → m.v 82 ≤ m.v 124 → False := by
  intro e p alt
  rw [perm614 m, perm623 m] at e
  rw [perm514 m, perm523 m] at alt
  apply strict_cross (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (5 : Fin 7) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1549 (m : Model) : m.v 11 = m.v 17 → m.v 82 = m.v 124 → False := by
  intro e e₂
  rw [perm014 m, perm023 m] at e
  rw [perm514 m, perm523 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 5) (one_anchor (m.hp 0) (m.hp 5) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1550 (m : Model) : m.v 11 = m.v 17 → m.v 83 = m.v 125 → False := by
  intro e e₂
  rw [perm014 m, perm023 m] at e
  rw [perm614 m, perm623 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 6) (one_anchor (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1551 (m : Model) : m.v 82 = m.v 124 → m.v 83 = m.v 125 → False := by
  intro e e₂
  rw [perm514 m, perm523 m] at e
  rw [perm614 m, perm623 m] at e₂
  exact m.ord.injective.ne (by decide : (5 : Fin 7) ≠ 6) (one_anchor (m.hp 5) (m.hp 6) (m.hp 1) (m.hp 4) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1552 (m : Model) : m.v 9 = m.v 26 → ¬ m.v 9 ≤ m.v 26 → False := neg_eq_left

theorem c1553 (m : Model) : m.v 9 = m.v 26 → ¬ m.v 26 ≤ m.v 9 → False := neg_eq_right

theorem c1556 (m : Model) : m.v 67 = m.v 180 → ¬ m.v 67 ≤ m.v 180 → False := neg_eq_left

theorem c1557 (m : Model) : m.v 67 = m.v 180 → ¬ m.v 180 ≤ m.v 67 → False := neg_eq_right

theorem c1561 (m : Model) : m.v 69 = m.v 188 → ¬ m.v 188 ≤ m.v 69 → False := neg_eq_right

theorem c1563 (m : Model) : m.v 69 = m.v 188 → m.v 67 ≤ m.v 180 → False := by
  intro e alt
  rw [perm612 m, perm635 m] at e
  rw [perm412 m, perm435 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c1567 (m : Model) : m.v 10 = m.v 19 → ¬ m.v 10 ≤ m.v 19 → False := neg_eq_left

theorem c1568 (m : Model) : m.v 10 = m.v 19 → ¬ m.v 19 ≤ m.v 10 → False := neg_eq_right

theorem c1569 (m : Model) : m.v 10 = m.v 19 → m.v 131 ≤ m.v 74 → False := by
  intro e alt
  rw [perm013 m, perm025 m] at e
  rw [perm425 m, perm413 m] at alt
  apply strict_cross (m.hp 4) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 3) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c1571 (m : Model) : m.v 74 = m.v 131 → ¬ m.v 74 ≤ m.v 131 → False := neg_eq_left

theorem c1572 (m : Model) : m.v 74 = m.v 131 → ¬ m.v 131 ≤ m.v 74 → False := neg_eq_right

theorem c1576 (m : Model) : m.v 76 = m.v 139 → ¬ m.v 139 ≤ m.v 76 → False := neg_eq_right

theorem c1578 (m : Model) : m.v 76 = m.v 139 → m.v 74 ≤ m.v 131 → False := by
  intro e alt
  rw [perm613 m, perm625 m] at e
  rw [perm413 m, perm425 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 5) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c1582 (m : Model) : m.v 12 = m.v 17 → ¬ m.v 12 ≤ m.v 17 → False := neg_eq_left

theorem c1583 (m : Model) : m.v 12 = m.v 17 → ¬ m.v 17 ≤ m.v 12 → False := neg_eq_right

theorem c1584 (m : Model) : m.v 12 = m.v 17 → m.outer 467 → m.v 82 ≤ m.v 123 → False := by
  intro e p alt
  rw [perm015 m, perm023 m] at e
  rw [perm415 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1587 (m : Model) : m.v 12 = m.v 17 → ¬ m.outer 467 → m.v 125 ≤ m.v 90 → False := by
  intro e p alt
  rw [perm015 m, perm023 m] at e
  rw [perm623 m, perm615 m] at alt
  apply strict_cross (m.hp 6) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 6))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1588 (m : Model) : m.v 82 = m.v 123 → ¬ m.v 82 ≤ m.v 123 → False := neg_eq_left

theorem c1589 (m : Model) : m.v 82 = m.v 123 → ¬ m.v 123 ≤ m.v 82 → False := neg_eq_right

theorem c1594 (m : Model) : m.v 90 = m.v 125 → ¬ m.v 90 ≤ m.v 125 → False := neg_eq_left

theorem c1595 (m : Model) : m.v 90 = m.v 125 → ¬ m.v 125 ≤ m.v 90 → False := neg_eq_right

theorem c1596 (m : Model) : m.v 90 = m.v 125 → m.outer 467 → m.v 17 ≤ m.v 12 → False := by
  intro e p alt
  rw [perm615 m, perm623 m] at e
  rw [perm023 m, perm015 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1597 (m : Model) : m.v 90 = m.v 125 → ¬ m.outer 467 → m.v 12 ≤ m.v 17 → False := by
  intro e p alt
  rw [perm615 m, perm623 m] at e
  rw [perm015 m, perm023 m] at alt
  apply strict_cross (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1598 (m : Model) : m.v 90 = m.v 125 → m.outer 467 → m.v 123 ≤ m.v 82 → False := by
  intro e p alt
  rw [perm615 m, perm623 m] at e
  rw [perm423 m, perm415 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 5) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1599 (m : Model) : m.v 90 = m.v 125 → ¬ m.outer 467 → m.v 82 ≤ m.v 123 → False := by
  intro e p alt
  rw [perm615 m, perm623 m] at e
  rw [perm415 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 6))
    · apply sub_neg.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1601 (m : Model) : m.v 12 = m.v 17 → m.v 90 = m.v 125 → False := by
  intro e e₂
  rw [perm015 m, perm023 m] at e
  rw [perm615 m, perm623 m] at e₂
  exact m.ord.injective.ne (by decide : (0 : Fin 7) ≠ 6) (one_anchor (m.hp 0) (m.hp 6) (m.hp 1) (m.hp 5) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1603 (m : Model) : m.v 9 = m.v 27 → ¬ m.v 9 ≤ m.v 27 → False := neg_eq_left

theorem c1604 (m : Model) : m.v 9 = m.v 27 → ¬ m.v 27 ≤ m.v 9 → False := neg_eq_right

theorem c1607 (m : Model) : m.v 67 = m.v 181 → ¬ m.v 67 ≤ m.v 181 → False := neg_eq_left

theorem c1608 (m : Model) : m.v 67 = m.v 181 → ¬ m.v 181 ≤ m.v 67 → False := neg_eq_right

theorem c1610 (m : Model) : m.v 67 = m.v 181 → m.v 188 ≤ m.v 68 → False := by
  intro e alt
  rw [perm412 m, perm436 m] at e
  rw [perm536 m, perm512 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 3) (m.hp 6) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c1612 (m : Model) : m.v 68 = m.v 188 → ¬ m.v 188 ≤ m.v 68 → False := neg_eq_right

theorem c1614 (m : Model) : m.v 68 = m.v 188 → m.v 67 ≤ m.v 181 → False := by
  intro e alt
  rw [perm512 m, perm536 m] at e
  rw [perm412 m, perm436 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 2) (m.hp 3) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 3)
  · exact alt

theorem c1618 (m : Model) : m.v 10 = m.v 20 → ¬ m.v 10 ≤ m.v 20 → False := neg_eq_left

theorem c1619 (m : Model) : m.v 10 = m.v 20 → ¬ m.v 20 ≤ m.v 10 → False := neg_eq_right

theorem c1622 (m : Model) : m.v 74 = m.v 132 → ¬ m.v 74 ≤ m.v 132 → False := neg_eq_left

theorem c1623 (m : Model) : m.v 74 = m.v 132 → ¬ m.v 132 ≤ m.v 74 → False := neg_eq_right

theorem c1627 (m : Model) : m.v 75 = m.v 139 → ¬ m.v 139 ≤ m.v 75 → False := neg_eq_right

theorem c1629 (m : Model) : m.v 75 = m.v 139 → m.v 74 ≤ m.v 132 → False := by
  intro e alt
  rw [perm513 m, perm526 m] at e
  rw [perm413 m, perm426 m] at alt
  apply strict_cross (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 3) (m.hp 2) (m.hp 6) e
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_neg.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 3) (m.hp 2)
  · exact alt

theorem c1633 (m : Model) : m.v 13 = m.v 17 → ¬ m.v 13 ≤ m.v 17 → False := neg_eq_left

theorem c1634 (m : Model) : m.v 13 = m.v 17 → ¬ m.v 17 ≤ m.v 13 → False := neg_eq_right

theorem c1635 (m : Model) : m.v 13 = m.v 17 → m.outer 468 → m.v 83 ≤ m.v 123 → False := by
  intro e p alt
  rw [perm016 m, perm023 m] at e
  rw [perm416 m, perm423 m] at alt
  apply strict_cross (m.hp 4) (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 3) e
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 4))
    · apply sub_pos.mpr
      exact p
  · exact alt

theorem c1638 (m : Model) : m.v 13 = m.v 17 → ¬ m.outer 468 → m.v 124 ≤ m.v 90 → False := by
  intro e p alt
  rw [perm016 m, perm023 m] at e
  rw [perm523 m, perm516 m] at alt
  apply strict_cross (m.hp 5) (m.hp 0) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 0) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1639 (m : Model) : m.v 83 = m.v 123 → ¬ m.v 83 ≤ m.v 123 → False := neg_eq_left

theorem c1640 (m : Model) : m.v 83 = m.v 123 → ¬ m.v 123 ≤ m.v 83 → False := neg_eq_right

theorem c1641 (m : Model) : m.v 83 = m.v 123 → m.outer 468 → m.v 17 ≤ m.v 13 → False := by
  intro e p alt
  rw [perm416 m, perm423 m] at e
  rw [perm023 m, perm016 m] at alt
  apply strict_cross (m.hp 0) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos_of_neg_of_neg
    · exact sub_neg.mpr (m.ord (by decide : (0 : Fin 7) < 4))
    · apply sub_neg.mpr
      exact p
  · exact alt

theorem c1644 (m : Model) : m.v 83 = m.v 123 → ¬ m.outer 468 → m.v 124 ≤ m.v 90 → False := by
  intro e p alt
  rw [perm416 m, perm423 m] at e
  rw [perm523 m, perm516 m] at alt
  apply strict_cross (m.hp 5) (m.hp 4) (m.hp 2) (m.hp 3) (m.hp 1) (m.hp 6) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (4 : Fin 7) < 5))
    · apply sub_pos.mpr
      apply lt_of_le_of_ne (not_lt.mp p)
      exact collision_products_ne (m.hp 4) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e
  · exact alt

theorem c1645 (m : Model) : m.v 90 = m.v 124 → ¬ m.v 90 ≤ m.v 124 → False := neg_eq_left

theorem c1653 (m : Model) : m.v 83 = m.v 123 → m.v 90 = m.v 124 → False := by
  intro e e₂
  rw [perm416 m, perm423 m] at e
  rw [perm516 m, perm523 m] at e₂
  exact m.ord.injective.ne (by decide : (4 : Fin 7) ≠ 5) (one_anchor (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 6) (m.hp 2) (m.hp 3) (m.ord.injective.ne (by decide)) (m.ord.injective.ne (by decide)) e e₂)

theorem c1654 (m : Model) : m.v 9 = m.v 33 → ¬ m.v 9 ≤ m.v 33 → False := neg_eq_left

theorem c1656 (m : Model) : m.v 9 = m.v 33 → m.v 180 ≤ m.v 66 → False := by
  intro e alt
  rw [perm012 m, perm045 m] at e
  rw [perm345 m, perm312 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 4) (m.hp 5) (m.hp 1) (m.hp 2) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 2) (m.hp 4)
  · exact alt

theorem c1658 (m : Model) : m.v 66 = m.v 180 → ¬ m.v 66 ≤ m.v 180 → False := neg_eq_left

theorem c1659 (m : Model) : m.v 66 = m.v 180 → ¬ m.v 180 ≤ m.v 66 → False := neg_eq_right

theorem c1663 (m : Model) : m.v 69 = m.v 237 → ¬ m.v 237 ≤ m.v 69 → False := neg_eq_right

theorem c1669 (m : Model) : m.v 11 = m.v 19 → ¬ m.v 11 ≤ m.v 19 → False := neg_eq_left

theorem c1671 (m : Model) : m.v 11 = m.v 19 → m.v 124 ≤ m.v 74 → False := by
  intro e alt
  rw [perm014 m, perm025 m] at e
  rw [perm325 m, perm314 m] at alt
  apply strict_cross (m.hp 3) (m.hp 0) (m.hp 2) (m.hp 5) (m.hp 1) (m.hp 4) e.symm
  · apply mul_pos
    · exact sub_pos.mpr (m.ord (by decide : (0 : Fin 7) < 3))
    · apply sub_pos.mpr
      exact lt_prod (m.ord (by decide)) (m.ord (by decide)) (m.hp 4) (m.hp 2)
  · exact alt

theorem c1673 (m : Model) : m.v 74 = m.v 124 → ¬ m.v 74 ≤ m.v 124 → False := neg_eq_left

theorem c1674 (m : Model) : m.v 74 = m.v 124 → ¬ m.v 124 ≤ m.v 74 → False := neg_eq_right


end RectangularCircumradii.Signed.SevenMix
