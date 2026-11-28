import SphereTail

namespace Erdos142Nroot

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem seedRow00 : Pack 7151616 17684607682 := by
  exact full_pack [6, 6, 6, 6, 6, 6, 6, 6, 6, 8] 14 _ _ (by decide) (by decide) (by decide)

theorem seedRow01 : Pack 7254528 18367382812 := by
  exact crop_pack [8, 8, 8, 8, 8, 8, 8, 8, 8] 23 0 18367382812 _ _ (by decide) (by decide) (by decide) (by decide)

theorem seedRow02 : Pack 7888896 19221679687 := by
  exact full_pack [8, 8, 8, 8, 8, 8, 8, 8, 8] 23 _ _ (by decide) (by decide) (by decide)

theorem seedRow03 : Pack 8071936 21101132812 := by
  exact crop_pack [8, 8, 8, 8, 8, 8, 10, 8, 8] 23 0 21101132812 _ _ (by decide) (by decide) (by decide) (by decide)

theorem seedRow04 : Pack 8146944 22616085937 := by
  exact full_pack [6, 8, 8, 8, 8, 8, 8, 10, 10] 23 _ _ (by decide) (by decide) (by decide)

theorem seedRow05 : Pack 8354304 23048929687 := by
  exact crop_pack [8, 8, 8, 8, 8, 8, 10, 8, 8] 23 216421875 23265351562 _ _ (by decide) (by decide) (by decide) (by decide)

theorem seedRow06 : Pack 8755200 24115374112 := by
  exact full_pack [6, 6, 6, 6, 6, 6, 6, 6, 8, 8] 15 _ _ (by decide) (by decide) (by decide)

theorem seedRow07 : Pack 9125888 24347460937 := by
  exact full_pack [8, 8, 8, 8, 8, 8, 8, 8, 10] 23 _ _ (by decide) (by decide) (by decide)

end Erdos142Nroot
