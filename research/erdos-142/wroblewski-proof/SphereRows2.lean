import SphereTail

namespace Erdos142Nroot

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem seedRow16 : Pack 11546624 36762548091 := by
  exact full_pack [4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6] 12 _ _ (by decide) (by decide) (by decide)

theorem seedRow17 : Pack 12418560 39064148437 := by
  exact full_pack [8, 8, 8, 8, 8, 8, 10, 10, 10] 26 _ _ (by decide) (by decide) (by decide)

theorem seedRow18 : Pack 12627968 42443920687 := by
  exact crop_pack [8, 8, 8, 10, 10, 10, 10, 8, 10] 26 6597500625 49041421312 _ _ (by decide) (by decide) (by decide) (by decide)

theorem seedRow19 : Pack 13541376 44842637812 := by
  exact full_pack [6, 6, 6, 6, 6, 6, 8, 8, 8, 8] 17 _ _ (by decide) (by decide) (by decide)

theorem seedRow20 : Pack 14457856 49481254687 := by
  exact full_pack [8, 8, 8, 8, 8, 10, 10, 10, 10] 26 _ _ (by decide) (by decide) (by decide)

theorem seedRow21 : Pack 14561792 54079240209 := by
  exact full_pack [6, 6, 10, 10, 10, 10, 10, 10, 10] 30 _ _ (by decide) (by decide) (by decide)

theorem seedRow22 : Pack 14611968 53063226562 := by
  exact crop_pack [6, 6, 8, 8, 8, 8, 8, 8, 6, 8] 20 15160921875 68224148437 _ _ (by decide) (by decide) (by decide) (by decide)

theorem seedRow23 : Pack 14625792 55638921937 := by
  exact full_pack [6, 8, 8, 8, 10, 10, 10, 10, 12] 29 _ _ (by decide) (by decide) (by decide)

end Erdos142Nroot
