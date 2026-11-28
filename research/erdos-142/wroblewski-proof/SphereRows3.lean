import SphereTail

namespace Erdos142Nroot

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem seedRow24 : Pack 14801920 55411770738 := by
  exact crop_pack [6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 6] 13 0 55411770738 _ _ (by decide) (by decide) (by decide) (by decide)

theorem seedRow25 : Pack 14894080 56800674562 := by
  exact full_pack [6, 6, 6, 6, 6, 6, 8, 8, 8, 10] 18 _ _ (by decide) (by decide) (by decide)

theorem seedRow26 : Pack 15037952 55411770738 := by
  exact crop_pack [6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 6] 13 2357947691 57769718429 _ _ (by decide) (by decide) (by decide) (by decide)

theorem seedRow27 : Pack 15777792 57665039062 := by
  exact full_pack [2, 8, 8, 8, 8, 8, 8, 8, 8, 8] 23 _ _ (by decide) (by decide) (by decide)

theorem seedRow28 : Pack 16998400 61149051562 := by
  exact full_pack [6, 6, 6, 6, 6, 8, 8, 8, 8, 8] 18 _ _ (by decide) (by decide) (by decide)

theorem seedRow29 : Pack 17368064 62676255937 := by
  exact full_pack [8, 8, 8, 8, 10, 10, 10, 10, 10] 29 _ _ (by decide) (by decide) (by decide)

theorem seedRow30 : Pack 18780160 72358945312 := by
  exact full_pack [4, 6, 6, 8, 8, 8, 8, 8, 8, 8] 20 _ _ (by decide) (by decide) (by decide)

theorem seedRow31 : Pack 20594176 79389924187 := by
  exact full_pack [8, 8, 8, 10, 10, 10, 10, 10, 10] 30 _ _ (by decide) (by decide) (by decide)

end Erdos142Nroot
