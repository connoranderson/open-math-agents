import SphereTail

namespace Erdos142Nroot

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem seedRow32 : Pack 23623680 90780986103 := by
  exact full_pack [4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6] 14 _ _ (by decide) (by decide) (by decide)

theorem seedRow33 : Pack 27611136 113706914062 := by
  exact full_pack [6, 6, 6, 8, 8, 8, 8, 8, 8, 8] 20 _ _ (by decide) (by decide) (by decide)

theorem seedRow34 : Pack 34174976 142655835305 := by
  exact full_pack [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6] 15 _ _ (by decide) (by decide) (by decide)

theorem seedRow35 : Pack 41322496 194530684507 := by
  exact full_pack [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8] 15 _ _ (by decide) (by decide) (by decide)

theorem seedRow36 : Pack 50509824 265269115237 := by
  exact full_pack [6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 8] 17 _ _ (by decide) (by decide) (by decide)

theorem seedRow37 : Pack 62216192 339241289062 := by
  exact full_pack [6, 8, 8, 8, 8, 8, 8, 8, 10, 10] 26 _ _ (by decide) (by decide) (by decide)

theorem seedRow38 : Pack 80153600 462601757812 := by
  exact full_pack [8, 8, 8, 8, 8, 8, 8, 8, 10, 10] 26 _ _ (by decide) (by decide) (by decide)

theorem seedRow39 : Pack 103578624 709322695312 := by
  exact full_pack [8, 8, 8, 8, 8, 8, 8, 10, 10, 12] 29 _ _ (by decide) (by decide) (by decide)

end Erdos142Nroot
