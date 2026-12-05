import EightPerm

/-! A component of the finite obstruction for eight squared parameters. -/
namespace RectangularCircumradii.Signed.Eight

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c867 (m : Model) : ¬ m.hi 1326 → m.v 166 ≤ m.v 302 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm462 m, perm465 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · exact m.nu 4 6 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c870 (m : Model) : m.hi 1326 → m.v 174 ≤ m.v 166 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm265 m, perm264 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c871 (m : Model) : ¬ m.hi 1326 → m.v 166 ≤ m.v 174 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm264 m, perm265 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · exact m.nu 2 6 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c872 (m : Model) : m.hi 1326 → m.v 174 ≤ m.v 165 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm256 m, perm254 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c873 (m : Model) : ¬ m.hi 1326 → m.v 165 ≤ m.v 174 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm254 m, perm256 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · exact m.nu 2 5 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c874 (m : Model) : m.hi 1326 → m.v 166 ≤ m.v 165 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm246 m, perm245 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c875 (m : Model) : ¬ m.hi 1326 → m.v 165 ≤ m.v 166 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm245 m, perm246 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · exact m.nu 2 4 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c876 (m : Model) : m.hi 1327 → ¬ m.hi 1839 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (7 : Fin 8) ≤ 7))

theorem c877 (m : Model) : m.hi 1327 → ¬ m.hi 1335 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c878 (m : Model) : m.hi 1327 → m.v 303 ≤ m.v 175 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm574 m, perm572 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 7) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c879 (m : Model) : ¬ m.hi 1327 → m.v 175 ≤ m.v 303 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm572 m, perm574 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 7) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · exact m.nu 5 7 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c880 (m : Model) : m.hi 1327 → m.v 303 ≤ m.v 167 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm475 m, perm472 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c881 (m : Model) : ¬ m.hi 1327 → m.v 167 ≤ m.v 303 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm472 m, perm475 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · exact m.nu 4 7 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c882 (m : Model) : m.hi 1327 → m.v 303 ≤ m.v 165 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm457 m, perm452 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c883 (m : Model) : ¬ m.hi 1327 → m.v 165 ≤ m.v 303 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm452 m, perm457 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 5) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · exact m.nu 4 5 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c884 (m : Model) : m.hi 1327 → m.v 175 ≤ m.v 167 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm275 m, perm274 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c885 (m : Model) : ¬ m.hi 1327 → m.v 167 ≤ m.v 175 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm274 m, perm275 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · exact m.nu 2 7 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c886 (m : Model) : m.hi 1327 → m.v 175 ≤ m.v 165 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm257 m, perm254 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c887 (m : Model) : ¬ m.hi 1327 → m.v 165 ≤ m.v 175 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm254 m, perm257 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · exact m.nu 2 5 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c888 (m : Model) : m.hi 1327 → m.v 167 ≤ m.v 165 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm247 m, perm245 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c889 (m : Model) : ¬ m.hi 1327 → m.v 165 ≤ m.v 167 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm245 m, perm247 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · exact m.nu 2 4 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c891 (m : Model) : m.hi 1335 → ¬ m.hi 1399 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (2 : Fin 8) ≤ 2) (by decide : (4 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c892 (m : Model) : m.hi 1335 → m.v 311 ≤ m.v 183 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm674 m, perm672 m] at alt
  apply strict_shared_pos (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c893 (m : Model) : ¬ m.hi 1335 → m.v 183 ≤ m.v 311 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm672 m, perm674 m] at alt
  apply strict_shared_neg (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 4) (m.ord (by decide : (2 : Fin 8) < 4))
  · exact m.nu 6 7 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c894 (m : Model) : m.hi 1335 → m.v 311 ≤ m.v 167 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm476 m, perm472 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 7) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c896 (m : Model) : m.hi 1335 → m.v 311 ≤ m.v 166 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm467 m, perm462 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c897 (m : Model) : ¬ m.hi 1335 → m.v 166 ≤ m.v 311 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm462 m, perm467 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 6) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · exact m.nu 4 6 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c898 (m : Model) : m.hi 1335 → m.v 183 ≤ m.v 167 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm276 m, perm274 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c899 (m : Model) : ¬ m.hi 1335 → m.v 167 ≤ m.v 183 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm274 m, perm276 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · exact m.nu 2 7 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c900 (m : Model) : m.hi 1335 → m.v 183 ≤ m.v 166 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm267 m, perm264 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c901 (m : Model) : ¬ m.hi 1335 → m.v 166 ≤ m.v 183 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm264 m, perm267 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 6) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · exact m.nu 2 6 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c902 (m : Model) : m.hi 1335 → m.v 167 ≤ m.v 166 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm247 m, perm246 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c903 (m : Model) : ¬ m.hi 1335 → m.v 166 ≤ m.v 167 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm246 m, perm247 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 4) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · exact m.nu 2 4 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c905 (m : Model) : m.hi 1399 → m.v 375 ≤ m.v 183 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm675 m, perm672 m] at alt
  apply strict_shared_pos (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c906 (m : Model) : ¬ m.hi 1399 → m.v 183 ≤ m.v 375 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm672 m, perm675 m] at alt
  apply strict_shared_neg (m.hp 6) (m.hp 7) (m.hp 2) (m.hp 5) (m.ord (by decide : (2 : Fin 8) < 5))
  · exact m.nu 6 7 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c907 (m : Model) : m.hi 1399 → m.v 375 ≤ m.v 175 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm576 m, perm572 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 7) (m.hp 2) (m.hp 6) (m.ord (by decide : (2 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c910 (m : Model) : ¬ m.hi 1399 → m.v 174 ≤ m.v 375 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm562 m, perm567 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 2) (m.hp 7) (m.ord (by decide : (2 : Fin 8) < 7))
  · exact m.nu 5 6 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c911 (m : Model) : m.hi 1399 → m.v 183 ≤ m.v 175 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm276 m, perm275 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c912 (m : Model) : ¬ m.hi 1399 → m.v 175 ≤ m.v 183 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm275 m, perm276 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 7) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · exact m.nu 2 7 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c913 (m : Model) : m.hi 1399 → m.v 183 ≤ m.v 174 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm267 m, perm265 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 6) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c915 (m : Model) : m.hi 1399 → m.v 175 ≤ m.v 174 → False := by
  intro h alt
  change 1 < m.x 2 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm257 m, perm256 m] at alt
  apply strict_shared_pos (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c916 (m : Model) : ¬ m.hi 1399 → m.v 174 ≤ m.v 175 → False := by
  intro h alt
  change ¬ 1 < m.x 2 * m.x 5 * m.x 6 * m.x 7 at h
  rw [perm256 m, perm257 m] at alt
  apply strict_shared_neg (m.hp 2) (m.hp 5) (m.hp 6) (m.hp 7) (m.ord (by decide : (6 : Fin 8) < 7))
  · exact m.nu 2 5 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c917 (m : Model) : m.hi 1838 → ¬ m.hi 1839 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 7))

theorem c918 (m : Model) : m.hi 1838 → m.v 302 ≤ m.v 238 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm564 m, perm563 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c919 (m : Model) : ¬ m.hi 1838 → m.v 238 ≤ m.v 302 → False := by
  intro h alt
  change ¬ 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm563 m, perm564 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 6) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · exact m.nu 5 6 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c920 (m : Model) : m.hi 1838 → m.v 302 ≤ m.v 230 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm465 m, perm463 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 6) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c922 (m : Model) : m.hi 1838 → m.v 302 ≤ m.v 229 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm456 m, perm453 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c924 (m : Model) : m.hi 1838 → m.v 238 ≤ m.v 230 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm365 m, perm364 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c925 (m : Model) : ¬ m.hi 1838 → m.v 230 ≤ m.v 238 → False := by
  intro h alt
  change ¬ 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm364 m, perm365 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · exact m.nu 3 6 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c926 (m : Model) : m.hi 1838 → m.v 238 ≤ m.v 229 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm356 m, perm354 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c928 (m : Model) : m.hi 1838 → m.v 230 ≤ m.v 229 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm346 m, perm345 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c929 (m : Model) : ¬ m.hi 1838 → m.v 229 ≤ m.v 230 → False := by
  intro h alt
  change ¬ 1 < m.x 3 * m.x 4 * m.x 5 * m.x 6 at h
  rw [perm345 m, perm346 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 6) (m.ord (by decide : (5 : Fin 8) < 6))
  · exact m.nu 3 4 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c930 (m : Model) : m.hi 1839 → ¬ m.hi 1847 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 4) (by decide : (5 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c931 (m : Model) : m.hi 1839 → m.v 303 ≤ m.v 239 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm574 m, perm573 m] at alt
  apply strict_shared_pos (m.hp 5) (m.hp 7) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c932 (m : Model) : ¬ m.hi 1839 → m.v 239 ≤ m.v 303 → False := by
  intro h alt
  change ¬ 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm573 m, perm574 m] at alt
  apply strict_shared_neg (m.hp 5) (m.hp 7) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · exact m.nu 5 7 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c933 (m : Model) : m.hi 1839 → m.v 303 ≤ m.v 231 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm475 m, perm473 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c934 (m : Model) : ¬ m.hi 1839 → m.v 231 ≤ m.v 303 → False := by
  intro h alt
  change ¬ 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm473 m, perm475 m] at alt
  apply strict_shared_neg (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 5) (m.ord (by decide : (3 : Fin 8) < 5))
  · exact m.nu 4 7 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c935 (m : Model) : m.hi 1839 → m.v 303 ≤ m.v 229 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm457 m, perm453 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 5) (m.hp 3) (m.hp 7) (m.ord (by decide : (3 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c937 (m : Model) : m.hi 1839 → m.v 239 ≤ m.v 231 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm375 m, perm374 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c938 (m : Model) : ¬ m.hi 1839 → m.v 231 ≤ m.v 239 → False := by
  intro h alt
  change ¬ 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm374 m, perm375 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 5) (m.ord (by decide : (4 : Fin 8) < 5))
  · exact m.nu 3 7 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c939 (m : Model) : m.hi 1839 → m.v 239 ≤ m.v 229 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm357 m, perm354 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c940 (m : Model) : ¬ m.hi 1839 → m.v 229 ≤ m.v 239 → False := by
  intro h alt
  change ¬ 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm354 m, perm357 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 5) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · exact m.nu 3 5 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c941 (m : Model) : m.hi 1839 → m.v 231 ≤ m.v 229 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm347 m, perm345 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c942 (m : Model) : ¬ m.hi 1839 → m.v 229 ≤ m.v 231 → False := by
  intro h alt
  change ¬ 1 < m.x 3 * m.x 4 * m.x 5 * m.x 7 at h
  rw [perm345 m, perm347 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 4) (m.hp 5) (m.hp 7) (m.ord (by decide : (5 : Fin 8) < 7))
  · exact m.nu 3 4 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c943 (m : Model) : m.hi 1847 → ¬ m.hi 1911 → False := by
  intro h n
  apply n
  exact h.trans_le (quartet_mono m.hp m.ord (by decide : (3 : Fin 8) ≤ 3) (by decide : (4 : Fin 8) ≤ 5) (by decide : (6 : Fin 8) ≤ 6) (by decide : (7 : Fin 8) ≤ 7))

theorem c944 (m : Model) : m.hi 1847 → m.v 311 ≤ m.v 247 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm674 m, perm673 m] at alt
  apply strict_shared_pos (m.hp 6) (m.hp 7) (m.hp 3) (m.hp 4) (m.ord (by decide : (3 : Fin 8) < 4))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c946 (m : Model) : m.hi 1847 → m.v 311 ≤ m.v 231 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm476 m, perm473 m] at alt
  apply strict_shared_pos (m.hp 4) (m.hp 7) (m.hp 3) (m.hp 6) (m.ord (by decide : (3 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c950 (m : Model) : m.hi 1847 → m.v 247 ≤ m.v 231 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm376 m, perm374 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 7) (m.hp 4) (m.hp 6) (m.ord (by decide : (4 : Fin 8) < 6))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c952 (m : Model) : m.hi 1847 → m.v 247 ≤ m.v 230 → False := by
  intro h alt
  change 1 < m.x 3 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm367 m, perm364 m] at alt
  apply strict_shared_pos (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt

theorem c953 (m : Model) : ¬ m.hi 1847 → m.v 230 ≤ m.v 247 → False := by
  intro h alt
  change ¬ 1 < m.x 3 * m.x 4 * m.x 6 * m.x 7 at h
  rw [perm364 m, perm367 m] at alt
  apply strict_shared_neg (m.hp 3) (m.hp 6) (m.hp 4) (m.hp 7) (m.ord (by decide : (4 : Fin 8) < 7))
  · exact m.nu 3 6 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · exact alt


end RectangularCircumradii.Signed.Eight
