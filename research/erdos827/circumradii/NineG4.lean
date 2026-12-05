import NinePerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Nine

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c1248 (m : Model) : m.q 285 < 1 → m.v 31 ≤ m.v 42 → False := by
  intro h alt
  rw [perm043 m, perm046 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1249 (m : Model) : m.q 285 = 1 → ¬ m.v 31 ≤ m.v 42 → False := by
  intro h alt
  rw [perm043 m, perm046 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 4) (m.hp 3) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1251 (m : Model) : 1 < m.q 285 → m.v 33 ≤ m.v 31 → False := by
  intro h alt
  rw [perm036 m, perm034 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1252 (m : Model) : m.q 285 < 1 → m.v 31 ≤ m.v 33 → False := by
  intro h alt
  rw [perm034 m, perm036 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1253 (m : Model) : m.q 285 = 1 → ¬ m.v 31 ≤ m.v 33 → False := by
  intro h alt
  rw [perm034 m, perm036 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 3) (m.hp 4) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1257 (m : Model) : 1 < m.q 286 → m.q 286 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1258 (m : Model) : m.q 286 < 1 → m.q 286 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1261 (m : Model) : ¬ m.q 286 < 1 → ¬ 1 < m.q 295 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1263 (m : Model) : ¬ m.q 286 < 1 → ¬ 1 < m.q 287 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 4 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp7 := m.hp 7
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1265 (m : Model) : 1 < m.q 286 → m.v 286 ≤ m.v 43 → False := by
  intro h alt
  rw [perm473 m, perm470 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1269 (m : Model) : 1 < m.q 286 → m.v 286 ≤ m.v 34 → False := by
  intro h alt
  rw [perm374 m, perm370 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1270 (m : Model) : m.q 286 < 1 → m.v 34 ≤ m.v 286 → False := by
  intro h alt
  rw [perm370 m, perm374 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1273 (m : Model) : 1 < m.q 286 → m.v 286 ≤ m.v 31 → False := by
  intro h alt
  rw [perm347 m, perm340 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 4) (m.hp 7) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1275 (m : Model) : m.q 286 = 1 → ¬ m.v 31 ≤ m.v 286 → False := by
  intro h alt
  rw [perm340 m, perm347 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 4) (m.hp 0) (m.hp 7) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1278 (m : Model) : m.q 286 < 1 → m.v 34 ≤ m.v 43 → False := by
  intro h alt
  rw [perm073 m, perm074 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 7) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1281 (m : Model) : 1 < m.q 286 → m.v 43 ≤ m.v 31 → False := by
  intro h alt
  rw [perm047 m, perm043 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1282 (m : Model) : m.q 286 < 1 → m.v 31 ≤ m.v 43 → False := by
  intro h alt
  rw [perm043 m, perm047 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1285 (m : Model) : 1 < m.q 286 → m.v 34 ≤ m.v 31 → False := by
  intro h alt
  rw [perm037 m, perm034 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 4 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1286 (m : Model) : m.q 286 < 1 → m.v 31 ≤ m.v 34 → False := by
  intro h alt
  rw [perm034 m, perm037 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1292 (m : Model) : m.q 287 < 1 → m.q 287 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1293 (m : Model) : ¬ m.q 287 < 1 → ¬ 1 < m.q 1016 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 4 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1294 (m : Model) : 1 < m.q 287 → ¬ 1 < m.q 1016 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 4 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 1) (by decide : (3 : Fin 9) ≤ 3) (by decide : (4 : Fin 9) ≤ 4) (by decide : (8 : Fin 9) ≤ 8))

theorem c1298 (m : Model) : m.q 287 < 1 → m.v 44 ≤ m.v 287 → False := by
  intro h alt
  rw [perm480 m, perm483 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 4) (m.hp 8) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1299 (m : Model) : m.q 287 = 1 → ¬ m.v 44 ≤ m.v 287 → False := by
  intro h alt
  rw [perm480 m, perm483 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 8 = 1 at h
  have e := shared_equal (m.hp 4) (m.hp 8) (m.hp 0) (m.hp 3) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1306 (m : Model) : m.q 287 < 1 → m.v 31 ≤ m.v 287 → False := by
  intro h alt
  rw [perm340 m, perm348 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 4) (m.hp 8) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1310 (m : Model) : m.q 287 < 1 → m.v 35 ≤ m.v 44 → False := by
  intro h alt
  rw [perm083 m, perm084 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 8) (m.hp 4) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<4))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1314 (m : Model) : m.q 287 < 1 → m.v 31 ≤ m.v 44 → False := by
  intro h alt
  rw [perm043 m, perm048 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 4) (m.hp 8) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1318 (m : Model) : m.q 287 < 1 → m.v 31 ≤ m.v 35 → False := by
  intro h alt
  rw [perm034 m, perm038 m] at alt
  change m.x 0 * m.x 3 * m.x 4 * m.x 8 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 8) (m.hp 4) (m.ord (by decide : (4 : Fin 9)<8))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1321 (m : Model) : ¬ 1 < m.q 294 → ¬ m.q 294 < 1 → ¬ m.q 294 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1323 (m : Model) : 1 < m.q 294 → m.q 294 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1324 (m : Model) : m.q 294 < 1 → m.q 294 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1325 (m : Model) : ¬ m.q 294 < 1 → ¬ 1 < m.q 1023 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1326 (m : Model) : 1 < m.q 294 → ¬ 1 < m.q 1023 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 1) (by decide : (3 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6))

theorem c1327 (m : Model) : ¬ m.q 294 < 1 → ¬ 1 < m.q 375 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1328 (m : Model) : 1 < m.q 294 → ¬ 1 < m.q 375 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 6 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (3 : Fin 9) ≤ 4) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 6))

theorem c1329 (m : Model) : ¬ m.q 294 < 1 → ¬ 1 < m.q 295 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1330 (m : Model) : 1 < m.q 294 → ¬ 1 < m.q 295 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (3 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 5) (by decide : (6 : Fin 9) ≤ 7))

theorem c1331 (m : Model) : 1 < m.q 294 → m.v 294 ≤ m.v 51 → False := by
  intro h alt
  rw [perm563 m, perm560 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1332 (m : Model) : m.q 294 < 1 → m.v 51 ≤ m.v 294 → False := by
  intro h alt
  rw [perm560 m, perm563 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1336 (m : Model) : m.q 294 < 1 → m.v 33 ≤ m.v 294 → False := by
  intro h alt
  rw [perm360 m, perm365 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 6) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1339 (m : Model) : 1 < m.q 294 → m.v 294 ≤ m.v 32 → False := by
  intro h alt
  rw [perm356 m, perm350 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1340 (m : Model) : m.q 294 < 1 → m.v 32 ≤ m.v 294 → False := by
  intro h alt
  rw [perm350 m, perm356 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 5) (m.hp 6) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1341 (m : Model) : m.q 294 = 1 → ¬ m.v 32 ≤ m.v 294 → False := by
  intro h alt
  rw [perm350 m, perm356 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 3) (m.hp 5) (m.hp 0) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1343 (m : Model) : 1 < m.q 294 → m.v 51 ≤ m.v 33 → False := by
  intro h alt
  rw [perm065 m, perm063 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1344 (m : Model) : m.q 294 < 1 → m.v 33 ≤ m.v 51 → False := by
  intro h alt
  rw [perm063 m, perm065 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 6) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1345 (m : Model) : m.q 294 = 1 → ¬ m.v 33 ≤ m.v 51 → False := by
  intro h alt
  rw [perm063 m, perm065 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 6) (m.hp 3) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1347 (m : Model) : 1 < m.q 294 → m.v 51 ≤ m.v 32 → False := by
  intro h alt
  rw [perm056 m, perm053 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1348 (m : Model) : m.q 294 < 1 → m.v 32 ≤ m.v 51 → False := by
  intro h alt
  rw [perm053 m, perm056 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 5) (m.hp 6) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1349 (m : Model) : m.q 294 = 1 → ¬ m.v 32 ≤ m.v 51 → False := by
  intro h alt
  rw [perm053 m, perm056 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 5) (m.hp 3) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1351 (m : Model) : 1 < m.q 294 → m.v 33 ≤ m.v 32 → False := by
  intro h alt
  rw [perm036 m, perm035 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 6 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1352 (m : Model) : m.q 294 < 1 → m.v 32 ≤ m.v 33 → False := by
  intro h alt
  rw [perm035 m, perm036 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 6) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<6))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1353 (m : Model) : m.q 294 = 1 → ¬ m.v 32 ≤ m.v 33 → False := by
  intro h alt
  rw [perm035 m, perm036 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 6 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 3) (m.hp 5) (m.hp 6) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1355 (m : Model) : ¬ 1 < m.q 295 → ¬ m.q 295 < 1 → ¬ m.q 295 = 1 → False := by
  intro p n u
  exact u (le_antisymm (not_lt.mp p) (not_lt.mp n))

theorem c1357 (m : Model) : 1 < m.q 295 → m.q 295 = 1 → False := by
  intro h g
  exact h.ne' g

theorem c1358 (m : Model) : m.q 295 < 1 → m.q 295 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1361 (m : Model) : ¬ m.q 295 < 1 → ¬ 1 < m.q 376 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 4 * m.x 5 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp3 := m.hp 3
  have hp4 := m.hp 4
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1363 (m : Model) : ¬ m.q 295 < 1 → ¬ 1 < m.q 304 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 6 * m.x 7 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp7 := m.hp 7
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1365 (m : Model) : ¬ m.q 295 < 1 → ¬ 1 < m.q 296 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp7 := m.hp 7
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1366 (m : Model) : 1 < m.q 295 → ¬ 1 < m.q 296 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 5 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 0) (by decide : (3 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 5) (by decide : (7 : Fin 9) ≤ 8))

theorem c1368 (m : Model) : m.q 295 < 1 → m.v 52 ≤ m.v 295 → False := by
  intro h alt
  rw [perm570 m, perm573 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 5) (m.hp 7) (m.hp 3) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<3))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1372 (m : Model) : m.q 295 < 1 → m.v 34 ≤ m.v 295 → False := by
  intro h alt
  rw [perm370 m, perm375 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 3) (m.hp 7) (m.hp 5) (m.hp 0) (m.ord (by decide : (0 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1379 (m : Model) : 1 < m.q 295 → m.v 52 ≤ m.v 34 → False := by
  intro h alt
  rw [perm075 m, perm073 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 7) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1380 (m : Model) : m.q 295 < 1 → m.v 34 ≤ m.v 52 → False := by
  intro h alt
  rw [perm073 m, perm075 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 7) (m.hp 5) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<5))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1381 (m : Model) : m.q 295 = 1 → ¬ m.v 34 ≤ m.v 52 → False := by
  intro h alt
  rw [perm073 m, perm075 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 7 = 1 at h
  have e := shared_equal (m.hp 0) (m.hp 7) (m.hp 3) (m.hp 5) (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h)
  exact alt e.ge

theorem c1383 (m : Model) : 1 < m.q 295 → m.v 52 ≤ m.v 32 → False := by
  intro h alt
  rw [perm057 m, perm053 m] at alt
  change 1 < m.x 0 * m.x 3 * m.x 5 * m.x 7 at h
  exact (not_le.mpr ((replace_gt_iff (m.hp 0) (m.hp 5) (m.hp 7) (m.hp 3) (m.ord (by decide : (3 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1388 (m : Model) : m.q 295 < 1 → m.v 32 ≤ m.v 34 → False := by
  intro h alt
  rw [perm035 m, perm037 m] at alt
  change m.x 0 * m.x 3 * m.x 5 * m.x 7 < 1 at h
  exact (not_le.mpr ((replace_lt_iff (m.hp 0) (m.hp 3) (m.hp 7) (m.hp 5) (m.ord (by decide : (5 : Fin 9)<7))).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using h))) alt

theorem c1394 (m : Model) : m.q 296 < 1 → m.q 296 = 1 → False := by
  intro h g
  exact h.ne g

theorem c1395 (m : Model) : ¬ m.q 296 < 1 → ¬ 1 < m.q 1025 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 5 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp1 := m.hp 1
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity

theorem c1396 (m : Model) : 1 < m.q 296 → ¬ 1 < m.q 1025 → False := by
  intro h n
  change ¬ 1 < m.x 1 * m.x 3 * m.x 5 * m.x 8 at n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (0 : Fin 9) ≤ 1) (by decide : (3 : Fin 9) ≤ 3) (by decide : (5 : Fin 9) ≤ 5) (by decide : (8 : Fin 9) ≤ 8))

theorem c1399 (m : Model) : ¬ m.q 296 < 1 → ¬ 1 < m.q 305 → False := by
  intro h n
  change ¬ 1 < m.x 0 * m.x 3 * m.x 6 * m.x 8 at n
  apply n
  change ¬ m.x 0 * m.x 3 * m.x 5 * m.x 8 < 1 at h
  apply (not_lt.mp h).trans_lt
  have hp0 := m.hp 0
  have hp3 := m.hp 3
  have hp5 := m.hp 5
  have hp6 := m.hp 6
  have hp8 := m.hp 8
  gcongr <;> first | exact m.ord (by decide) | positivity


end RectangularCircumradii.Signed.Nine
