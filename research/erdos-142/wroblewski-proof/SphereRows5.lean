import PackedSphere

namespace Erdos142Nroot

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem seedRow40 : Pack 137035264 1025222549269 := by
  exact packed_full [10, 12, 12, 12, 12, 12, 12, 14, 14] 53 _ _ (2^64) (by decide) (by decide) (by decide) (by decide)

theorem seedRow41 : Pack 197345280 1569214188360 := by
  exact packed_full [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6] 16 _ _ (2^64) (by decide) (by decide) (by decide) (by decide)

theorem seedRow42 : Pack 297328640 2766763422193 := by
  exact packed_full [12, 12, 14, 14, 14, 14, 14, 14, 14] 65 _ _ (2^64) (by decide) (by decide) (by decide) (by decide)

theorem seedRow43 : Pack 475443200 5088619335937 := by
  exact packed_full [6, 8, 8, 8, 8, 8, 8, 8, 8, 10, 10] 29 _ _ (2^64) (by decide) (by decide) (by decide) (by decide)

theorem seedRow44 : Pack 796841984 10341582229687 := by
  exact packed_full [6, 8, 8, 8, 8, 8, 10, 10, 10, 10, 10] 33 _ _ (2^64) (by decide) (by decide) (by decide) (by decide)

theorem seedRow45 : Pack 1465600000 20713255606824 := by
  exact packed_full [12, 12, 12, 12, 12, 12, 12, 12, 12, 12] 57 _ _ (2^64) (by decide) (by decide) (by decide) (by decide)

theorem seedRow46 : Pack 3059261440 55663627866877 := by
  exact packed_full [8, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12] 43 _ _ (2^64) (by decide) (by decide) (by decide) (by decide)

theorem seedRow47 : Pack 6903382016 167389731038137 := by
  exact packed_full [8, 8, 10, 12, 12, 12, 12, 12, 12, 12, 12] 54 _ _ (2^64) (by decide) (by decide) (by decide) (by decide)

end Erdos142Nroot
