import PackedSphere

namespace Erdos142Nroot

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem seedRow48 : Pack 18778697728 559257901384261 := by
  exact packed_full [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 14] 65 _ _ (2^64) (by decide) (by decide) (by decide) (by decide)

theorem seedRow49 : Pack 58587359232 2367748019088463 := by
  exact packed_full [12, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14] 83 _ _ (2^64) (by decide) (by decide) (by decide) (by decide)

theorem seedRow50 : Pack 221387792384 12704238448202415 := by
  exact packed_full [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16] 111 _ _ (2^64) (by decide) (by decide) (by decide) (by decide)

theorem seedRow51 : Pack 1154548916224 102966139698837187 := by
  exact packed_full [18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 20] 165 _ _ (2^64) (by decide) (by decide) (by decide) (by decide)

theorem seedRow52 : Pack 8118727458816 1173998345836914062 := by
  exact packed_full [16, 16, 16, 18, 18, 18, 18, 18, 18, 18, 18, 18] 147 _ _ (2^64) (by decide) (by decide) (by decide) (by decide)

theorem seedRow53 : Pack 84573007167488 22397718228548260937 := by
  exact packed_full [16, 16, 16, 16, 16, 16, 16, 16, 18, 18, 18, 18, 18] 148 _ _ (2^64) (by decide) (by decide) (by decide) (by decide)

theorem seedRow54 : Pack 1461917158776832 706727888867864868673 := by
  exact packed_full [20, 20, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22] 247 _ _ (2^64) (by decide) (by decide) (by decide) (by decide)

theorem seedRow55 : Pack 41947068157231104 50335179077757690429687 := by
  exact packed_full [16, 16, 16, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18] 187 _ _ (2^64) (by decide) (by decide) (by decide) (by decide)

end Erdos142Nroot
