import SphereTail

namespace Erdos142Nroot

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem seedRow08 : Pack 9406720 27377367187 := by
  exact crop_pack [8, 8, 8, 8, 8, 8, 10, 8, 10] 26 0 27377367187 _ _ (by decide) (by decide) (by decide) (by decide)

theorem seedRow09 : Pack 9449472 28647042187 := by
  exact full_pack [6, 8, 8, 8, 8, 8, 10, 10, 10] 26 _ _ (by decide) (by decide) (by decide)

theorem seedRow10 : Pack 9755136 27593789062 := by
  exact crop_pack [8, 8, 8, 8, 8, 8, 10, 8, 10] 23 0 27593789062 _ _ (by decide) (by decide) (by decide) (by decide)

theorem seedRow11 : Pack 9860608 30291848437 := by
  exact crop_pack [8, 8, 8, 8, 8, 10, 10, 8, 10] 26 274134375 30565982812 _ _ (by decide) (by decide) (by decide) (by decide)

theorem seedRow12 : Pack 10468864 30840117187 := by
  exact full_pack [8, 8, 8, 8, 8, 8, 8, 10, 10] 26 _ _ (by decide) (by decide) (by decide)

theorem seedRow13 : Pack 10779648 32884601062 := by
  exact full_pack [6, 6, 6, 6, 6, 6, 6, 8, 8, 8] 17 _ _ (by decide) (by decide) (by decide)

theorem seedRow14 : Pack 11135360 34403864062 := by
  exact crop_pack [8, 8, 8, 8, 8, 10, 10, 8, 10] 26 0 34403864062 _ _ (by decide) (by decide) (by decide) (by decide)

theorem seedRow15 : Pack 11200512 36286253437 := by
  exact full_pack [6, 8, 8, 8, 8, 10, 10, 10, 10] 26 _ _ (by decide) (by decide) (by decide)

end Erdos142Nroot
