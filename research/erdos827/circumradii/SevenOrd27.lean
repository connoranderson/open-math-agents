import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c21794 (m : Model) : m.v 90 ≤ m.v 181 → m.v 181 ≤ m.v 66 → ¬ m.v 90 ≤ m.v 66 → False := neg_trans

theorem c21795 (m : Model) : m.v 90 ≤ m.v 181 → m.v 181 ≤ m.v 67 → ¬ m.v 90 ≤ m.v 67 → False := neg_trans

theorem c21808 (m : Model) : m.v 90 ≤ m.v 181 → m.v 181 ≤ m.v 188 → ¬ m.v 90 ≤ m.v 188 → False := neg_trans

theorem c21809 (m : Model) : m.v 90 ≤ m.v 181 → m.v 181 ≤ m.v 237 → ¬ m.v 90 ≤ m.v 237 → False := neg_trans

theorem c21811 (m : Model) : m.v 90 ≤ m.v 188 → m.v 188 ≤ m.v 12 → ¬ m.v 90 ≤ m.v 12 → False := neg_trans

theorem c21812 (m : Model) : m.v 90 ≤ m.v 188 → m.v 188 ≤ m.v 13 → ¬ m.v 90 ≤ m.v 13 → False := neg_trans

theorem c21820 (m : Model) : m.v 90 ≤ m.v 188 → m.v 188 ≤ m.v 66 → ¬ m.v 90 ≤ m.v 66 → False := neg_trans

theorem c21822 (m : Model) : m.v 90 ≤ m.v 188 → m.v 188 ≤ m.v 69 → ¬ m.v 90 ≤ m.v 69 → False := neg_trans

theorem c21826 (m : Model) : m.v 90 ≤ m.v 188 → m.v 188 ≤ m.v 82 → ¬ m.v 90 ≤ m.v 82 → False := neg_trans

theorem c21827 (m : Model) : m.v 90 ≤ m.v 188 → m.v 188 ≤ m.v 83 → ¬ m.v 90 ≤ m.v 83 → False := neg_trans

theorem c21837 (m : Model) : m.v 90 ≤ m.v 237 → m.v 237 ≤ m.v 12 → ¬ m.v 90 ≤ m.v 12 → False := neg_trans

theorem c21838 (m : Model) : m.v 90 ≤ m.v 237 → m.v 237 ≤ m.v 13 → ¬ m.v 90 ≤ m.v 13 → False := neg_trans

theorem c21842 (m : Model) : m.v 90 ≤ m.v 237 → m.v 237 ≤ m.v 27 → ¬ m.v 90 ≤ m.v 27 → False := neg_trans

theorem c21847 (m : Model) : m.v 90 ≤ m.v 237 → m.v 237 ≤ m.v 68 → ¬ m.v 90 ≤ m.v 68 → False := neg_trans

theorem c21848 (m : Model) : m.v 90 ≤ m.v 237 → m.v 237 ≤ m.v 69 → ¬ m.v 90 ≤ m.v 69 → False := neg_trans

theorem c21877 (m : Model) : m.v 123 ≤ m.v 9 → m.v 9 ≤ m.v 74 → ¬ m.v 123 ≤ m.v 74 → False := neg_trans

theorem c21923 (m : Model) : m.v 123 ≤ m.v 11 → m.v 11 ≤ m.v 66 → ¬ m.v 123 ≤ m.v 66 → False := neg_trans

theorem c21924 (m : Model) : m.v 123 ≤ m.v 11 → m.v 11 ≤ m.v 67 → ¬ m.v 123 ≤ m.v 67 → False := neg_trans

theorem c21927 (m : Model) : m.v 123 ≤ m.v 11 → m.v 11 ≤ m.v 74 → ¬ m.v 123 ≤ m.v 74 → False := neg_trans

theorem c21932 (m : Model) : m.v 123 ≤ m.v 11 → m.v 11 ≤ m.v 131 → ¬ m.v 123 ≤ m.v 131 → False := neg_trans

theorem c21933 (m : Model) : m.v 123 ≤ m.v 11 → m.v 11 ≤ m.v 132 → ¬ m.v 123 ≤ m.v 132 → False := neg_trans

theorem c21968 (m : Model) : m.v 123 ≤ m.v 18 → m.v 18 ≤ m.v 20 → ¬ m.v 123 ≤ m.v 20 → False := neg_trans

theorem c21974 (m : Model) : m.v 123 ≤ m.v 18 → m.v 18 ≤ m.v 66 → ¬ m.v 123 ≤ m.v 66 → False := neg_trans

theorem c21982 (m : Model) : m.v 123 ≤ m.v 18 → m.v 18 ≤ m.v 125 → ¬ m.v 123 ≤ m.v 125 → False := neg_trans

theorem c21989 (m : Model) : m.v 123 ≤ m.v 19 → m.v 19 ≤ m.v 9 → ¬ m.v 123 ≤ m.v 9 → False := neg_trans

theorem c21994 (m : Model) : m.v 123 ≤ m.v 19 → m.v 19 ≤ m.v 20 → ¬ m.v 123 ≤ m.v 20 → False := neg_trans

theorem c21995 (m : Model) : m.v 123 ≤ m.v 19 → m.v 19 ≤ m.v 25 → ¬ m.v 123 ≤ m.v 25 → False := neg_trans

theorem c21998 (m : Model) : m.v 123 ≤ m.v 19 → m.v 19 ≤ m.v 33 → ¬ m.v 123 ≤ m.v 33 → False := neg_trans

theorem c22016 (m : Model) : m.v 123 ≤ m.v 20 → m.v 20 ≤ m.v 11 → ¬ m.v 123 ≤ m.v 11 → False := neg_trans

theorem c22020 (m : Model) : m.v 123 ≤ m.v 20 → m.v 20 ≤ m.v 25 → ¬ m.v 123 ≤ m.v 25 → False := neg_trans

theorem c22021 (m : Model) : m.v 123 ≤ m.v 20 → m.v 20 ≤ m.v 26 → ¬ m.v 123 ≤ m.v 26 → False := neg_trans

theorem c22022 (m : Model) : m.v 123 ≤ m.v 20 → m.v 20 ≤ m.v 27 → ¬ m.v 123 ≤ m.v 27 → False := neg_trans

theorem c22024 (m : Model) : m.v 123 ≤ m.v 20 → m.v 20 ≤ m.v 34 → ¬ m.v 123 ≤ m.v 34 → False := neg_trans

theorem c22026 (m : Model) : m.v 123 ≤ m.v 20 → m.v 20 ≤ m.v 67 → ¬ m.v 123 ≤ m.v 67 → False := neg_trans

theorem c22041 (m : Model) : m.v 123 ≤ m.v 25 → m.v 25 ≤ m.v 11 → ¬ m.v 123 ≤ m.v 11 → False := neg_trans

theorem c22044 (m : Model) : m.v 123 ≤ m.v 25 → m.v 25 ≤ m.v 19 → ¬ m.v 123 ≤ m.v 19 → False := neg_trans

theorem c22050 (m : Model) : m.v 123 ≤ m.v 25 → m.v 25 ≤ m.v 66 → ¬ m.v 123 ≤ m.v 66 → False := neg_trans

theorem c22051 (m : Model) : m.v 123 ≤ m.v 25 → m.v 25 ≤ m.v 67 → ¬ m.v 123 ≤ m.v 67 → False := neg_trans

theorem c22054 (m : Model) : m.v 123 ≤ m.v 25 → m.v 25 ≤ m.v 76 → ¬ m.v 123 ≤ m.v 76 → False := neg_trans

theorem c22057 (m : Model) : m.v 123 ≤ m.v 25 → m.v 25 ≤ m.v 124 → ¬ m.v 123 ≤ m.v 124 → False := neg_trans

theorem c22059 (m : Model) : m.v 123 ≤ m.v 25 → m.v 25 ≤ m.v 131 → ¬ m.v 123 ≤ m.v 131 → False := neg_trans

theorem c22078 (m : Model) : m.v 123 ≤ m.v 26 → m.v 26 ≤ m.v 74 → ¬ m.v 123 ≤ m.v 74 → False := neg_trans

theorem c22103 (m : Model) : m.v 123 ≤ m.v 27 → m.v 27 ≤ m.v 74 → ¬ m.v 123 ≤ m.v 74 → False := neg_trans

theorem c22111 (m : Model) : m.v 123 ≤ m.v 27 → m.v 27 ≤ m.v 180 → ¬ m.v 123 ≤ m.v 180 → False := neg_trans

theorem c22120 (m : Model) : m.v 123 ≤ m.v 33 → m.v 33 ≤ m.v 19 → ¬ m.v 123 ≤ m.v 19 → False := neg_trans

theorem c22124 (m : Model) : m.v 123 ≤ m.v 33 → m.v 33 ≤ m.v 27 → ¬ m.v 123 ≤ m.v 27 → False := neg_trans

theorem c22125 (m : Model) : m.v 123 ≤ m.v 33 → m.v 33 ≤ m.v 34 → ¬ m.v 123 ≤ m.v 34 → False := neg_trans

theorem c22128 (m : Model) : m.v 123 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 123 ≤ m.v 74 → False := neg_trans

theorem c22129 (m : Model) : m.v 123 ≤ m.v 33 → m.v 33 ≤ m.v 75 → ¬ m.v 123 ≤ m.v 75 → False := neg_trans

theorem c22134 (m : Model) : m.v 123 ≤ m.v 33 → m.v 33 ≤ m.v 132 → ¬ m.v 123 ≤ m.v 132 → False := neg_trans

theorem c22151 (m : Model) : m.v 123 ≤ m.v 34 → m.v 34 ≤ m.v 67 → ¬ m.v 123 ≤ m.v 67 → False := neg_trans

theorem c22157 (m : Model) : m.v 123 ≤ m.v 34 → m.v 34 ≤ m.v 125 → ¬ m.v 123 ≤ m.v 125 → False := neg_trans

theorem c22165 (m : Model) : m.v 123 ≤ m.v 66 → m.v 66 ≤ m.v 9 → ¬ m.v 123 ≤ m.v 9 → False := neg_trans

theorem c22182 (m : Model) : m.v 123 ≤ m.v 66 → m.v 66 ≤ m.v 83 → ¬ m.v 123 ≤ m.v 83 → False := neg_trans

theorem c22186 (m : Model) : m.v 123 ≤ m.v 66 → m.v 66 ≤ m.v 132 → ¬ m.v 123 ≤ m.v 132 → False := neg_trans

theorem c22189 (m : Model) : m.v 123 ≤ m.v 66 → m.v 66 ≤ m.v 181 → ¬ m.v 123 ≤ m.v 181 → False := neg_trans

theorem c22203 (m : Model) : m.v 123 ≤ m.v 67 → m.v 67 ≤ m.v 69 → ¬ m.v 123 ≤ m.v 69 → False := neg_trans

theorem c22223 (m : Model) : m.v 123 ≤ m.v 68 → m.v 68 ≤ m.v 20 → ¬ m.v 123 ≤ m.v 20 → False := neg_trans

theorem c22228 (m : Model) : m.v 123 ≤ m.v 68 → m.v 68 ≤ m.v 69 → ¬ m.v 123 ≤ m.v 69 → False := neg_trans

theorem c22245 (m : Model) : m.v 123 ≤ m.v 69 → m.v 69 ≤ m.v 17 → ¬ m.v 123 ≤ m.v 17 → False := neg_trans

theorem c22248 (m : Model) : m.v 123 ≤ m.v 69 → m.v 69 ≤ m.v 20 → ¬ m.v 123 ≤ m.v 20 → False := neg_trans

theorem c22269 (m : Model) : m.v 123 ≤ m.v 74 → m.v 74 ≤ m.v 11 → ¬ m.v 123 ≤ m.v 11 → False := neg_trans

theorem c22275 (m : Model) : m.v 123 ≤ m.v 74 → m.v 74 ≤ m.v 33 → ¬ m.v 123 ≤ m.v 33 → False := neg_trans

theorem c22279 (m : Model) : m.v 123 ≤ m.v 74 → m.v 74 ≤ m.v 68 → ¬ m.v 123 ≤ m.v 68 → False := neg_trans

theorem c22281 (m : Model) : m.v 123 ≤ m.v 74 → m.v 74 ≤ m.v 75 → ¬ m.v 123 ≤ m.v 75 → False := neg_trans

theorem c22283 (m : Model) : m.v 123 ≤ m.v 74 → m.v 74 ≤ m.v 82 → ¬ m.v 123 ≤ m.v 82 → False := neg_trans

theorem c22285 (m : Model) : m.v 123 ≤ m.v 74 → m.v 74 ≤ m.v 124 → ¬ m.v 123 ≤ m.v 124 → False := neg_trans

theorem c22286 (m : Model) : m.v 123 ≤ m.v 74 → m.v 74 ≤ m.v 125 → ¬ m.v 123 ≤ m.v 125 → False := neg_trans

theorem c22305 (m : Model) : m.v 123 ≤ m.v 75 → m.v 75 ≤ m.v 69 → ¬ m.v 123 ≤ m.v 69 → False := neg_trans

theorem c22307 (m : Model) : m.v 123 ≤ m.v 75 → m.v 75 ≤ m.v 76 → ¬ m.v 123 ≤ m.v 76 → False := neg_trans

theorem c22309 (m : Model) : m.v 123 ≤ m.v 75 → m.v 75 ≤ m.v 83 → ¬ m.v 123 ≤ m.v 83 → False := neg_trans

theorem c22315 (m : Model) : m.v 123 ≤ m.v 75 → m.v 75 ≤ m.v 181 → ¬ m.v 123 ≤ m.v 181 → False := neg_trans

theorem c22325 (m : Model) : m.v 123 ≤ m.v 76 → m.v 76 ≤ m.v 27 → ¬ m.v 123 ≤ m.v 27 → False := neg_trans

theorem c22355 (m : Model) : m.v 123 ≤ m.v 82 → m.v 82 ≤ m.v 69 → ¬ m.v 123 ≤ m.v 69 → False := neg_trans

theorem c22357 (m : Model) : m.v 123 ≤ m.v 82 → m.v 82 ≤ m.v 75 → ¬ m.v 123 ≤ m.v 75 → False := neg_trans

theorem c22385 (m : Model) : m.v 123 ≤ m.v 83 → m.v 83 ≤ m.v 125 → ¬ m.v 123 ≤ m.v 125 → False := neg_trans

theorem c22397 (m : Model) : m.v 123 ≤ m.v 124 → m.v 124 ≤ m.v 19 → ¬ m.v 123 ≤ m.v 19 → False := neg_trans

theorem c22400 (m : Model) : m.v 123 ≤ m.v 124 → m.v 124 ≤ m.v 26 → ¬ m.v 123 ≤ m.v 26 → False := neg_trans

theorem c22404 (m : Model) : m.v 123 ≤ m.v 124 → m.v 124 ≤ m.v 67 → ¬ m.v 123 ≤ m.v 67 → False := neg_trans

theorem c22407 (m : Model) : m.v 123 ≤ m.v 124 → m.v 124 ≤ m.v 74 → ¬ m.v 123 ≤ m.v 74 → False := neg_trans

theorem c22408 (m : Model) : m.v 123 ≤ m.v 124 → m.v 124 ≤ m.v 75 → ¬ m.v 123 ≤ m.v 75 → False := neg_trans

theorem c22410 (m : Model) : m.v 123 ≤ m.v 124 → m.v 124 ≤ m.v 82 → ¬ m.v 123 ≤ m.v 82 → False := neg_trans

theorem c22423 (m : Model) : m.v 123 ≤ m.v 125 → m.v 125 ≤ m.v 19 → ¬ m.v 123 ≤ m.v 19 → False := neg_trans

theorem c22426 (m : Model) : m.v 123 ≤ m.v 125 → m.v 125 ≤ m.v 26 → ¬ m.v 123 ≤ m.v 26 → False := neg_trans

theorem c22427 (m : Model) : m.v 123 ≤ m.v 125 → m.v 125 ≤ m.v 27 → ¬ m.v 123 ≤ m.v 27 → False := neg_trans

theorem c22430 (m : Model) : m.v 123 ≤ m.v 125 → m.v 125 ≤ m.v 67 → ¬ m.v 123 ≤ m.v 67 → False := neg_trans

theorem c22440 (m : Model) : m.v 123 ≤ m.v 125 → m.v 125 ≤ m.v 139 → ¬ m.v 123 ≤ m.v 139 → False := neg_trans

theorem c22455 (m : Model) : m.v 123 ≤ m.v 131 → m.v 131 ≤ m.v 66 → ¬ m.v 123 ≤ m.v 66 → False := neg_trans

theorem c22481 (m : Model) : m.v 123 ≤ m.v 132 → m.v 132 ≤ m.v 66 → ¬ m.v 123 ≤ m.v 66 → False := neg_trans

theorem c22493 (m : Model) : m.v 123 ≤ m.v 132 → m.v 132 ≤ m.v 180 → ¬ m.v 123 ≤ m.v 180 → False := neg_trans

theorem c22498 (m : Model) : m.v 123 ≤ m.v 139 → m.v 139 ≤ m.v 17 → ¬ m.v 123 ≤ m.v 17 → False := neg_trans

theorem c22517 (m : Model) : m.v 123 ≤ m.v 139 → m.v 139 ≤ m.v 132 → ¬ m.v 123 ≤ m.v 132 → False := neg_trans

theorem c22532 (m : Model) : m.v 123 ≤ m.v 180 → m.v 180 ≤ m.v 66 → ¬ m.v 123 ≤ m.v 66 → False := neg_trans

theorem c22558 (m : Model) : m.v 123 ≤ m.v 181 → m.v 181 ≤ m.v 66 → ¬ m.v 123 ≤ m.v 66 → False := neg_trans

theorem c22572 (m : Model) : m.v 123 ≤ m.v 181 → m.v 181 ≤ m.v 188 → ¬ m.v 123 ≤ m.v 188 → False := neg_trans

theorem c22573 (m : Model) : m.v 123 ≤ m.v 181 → m.v 181 ≤ m.v 237 → ¬ m.v 123 ≤ m.v 237 → False := neg_trans

theorem c22575 (m : Model) : m.v 123 ≤ m.v 188 → m.v 188 ≤ m.v 17 → ¬ m.v 123 ≤ m.v 17 → False := neg_trans

theorem c22594 (m : Model) : m.v 123 ≤ m.v 188 → m.v 188 ≤ m.v 132 → ¬ m.v 123 ≤ m.v 132 → False := neg_trans

theorem c22619 (m : Model) : m.v 123 ≤ m.v 237 → m.v 237 ≤ m.v 132 → ¬ m.v 123 ≤ m.v 132 → False := neg_trans

theorem c22628 (m : Model) : m.v 124 ≤ m.v 9 → m.v 9 ≤ m.v 19 → ¬ m.v 124 ≤ m.v 19 → False := neg_trans

theorem c22649 (m : Model) : m.v 124 ≤ m.v 10 → m.v 10 ≤ m.v 9 → ¬ m.v 124 ≤ m.v 9 → False := neg_trans

theorem c22656 (m : Model) : m.v 124 ≤ m.v 10 → m.v 10 ≤ m.v 26 → ¬ m.v 124 ≤ m.v 26 → False := neg_trans

theorem c22671 (m : Model) : m.v 124 ≤ m.v 10 → m.v 10 ≤ m.v 180 → ¬ m.v 124 ≤ m.v 180 → False := neg_trans

theorem c22678 (m : Model) : m.v 124 ≤ m.v 12 → m.v 12 ≤ m.v 19 → ¬ m.v 124 ≤ m.v 19 → False := neg_trans

theorem c22684 (m : Model) : m.v 124 ≤ m.v 12 → m.v 12 ≤ m.v 41 → ¬ m.v 124 ≤ m.v 41 → False := neg_trans

theorem c22685 (m : Model) : m.v 124 ≤ m.v 12 → m.v 12 ≤ m.v 66 → ¬ m.v 124 ≤ m.v 66 → False := neg_trans

theorem c22694 (m : Model) : m.v 124 ≤ m.v 12 → m.v 12 ≤ m.v 131 → ¬ m.v 124 ≤ m.v 131 → False := neg_trans

theorem c22696 (m : Model) : m.v 124 ≤ m.v 12 → m.v 12 ≤ m.v 180 → ¬ m.v 124 ≤ m.v 180 → False := neg_trans

theorem c22709 (m : Model) : m.v 124 ≤ m.v 17 → m.v 17 ≤ m.v 41 → ¬ m.v 124 ≤ m.v 41 → False := neg_trans

theorem c22729 (m : Model) : m.v 124 ≤ m.v 18 → m.v 18 ≤ m.v 19 → ¬ m.v 124 ≤ m.v 19 → False := neg_trans

theorem c22732 (m : Model) : m.v 124 ≤ m.v 18 → m.v 18 ≤ m.v 26 → ¬ m.v 124 ≤ m.v 26 → False := neg_trans

theorem c22742 (m : Model) : m.v 124 ≤ m.v 18 → m.v 18 ≤ m.v 123 → ¬ m.v 124 ≤ m.v 123 → False := neg_trans

theorem c22754 (m : Model) : m.v 124 ≤ m.v 19 → m.v 19 ≤ m.v 18 → ¬ m.v 124 ≤ m.v 18 → False := neg_trans

theorem c22755 (m : Model) : m.v 124 ≤ m.v 19 → m.v 19 ≤ m.v 20 → ¬ m.v 124 ≤ m.v 20 → False := neg_trans

theorem c22760 (m : Model) : m.v 124 ≤ m.v 19 → m.v 19 ≤ m.v 41 → ¬ m.v 124 ≤ m.v 41 → False := neg_trans

theorem c22761 (m : Model) : m.v 124 ≤ m.v 19 → m.v 19 ≤ m.v 66 → ¬ m.v 124 ≤ m.v 66 → False := neg_trans

theorem c22768 (m : Model) : m.v 124 ≤ m.v 19 → m.v 19 ≤ m.v 123 → ¬ m.v 124 ≤ m.v 123 → False := neg_trans

theorem c22780 (m : Model) : m.v 124 ≤ m.v 20 → m.v 20 ≤ m.v 18 → ¬ m.v 124 ≤ m.v 18 → False := neg_trans

theorem c22782 (m : Model) : m.v 124 ≤ m.v 20 → m.v 20 ≤ m.v 25 → ¬ m.v 124 ≤ m.v 25 → False := neg_trans

theorem c22784 (m : Model) : m.v 124 ≤ m.v 20 → m.v 20 ≤ m.v 27 → ¬ m.v 124 ≤ m.v 27 → False := neg_trans

theorem c22785 (m : Model) : m.v 124 ≤ m.v 20 → m.v 20 ≤ m.v 33 → ¬ m.v 124 ≤ m.v 33 → False := neg_trans

theorem c22786 (m : Model) : m.v 124 ≤ m.v 20 → m.v 20 ≤ m.v 41 → ¬ m.v 124 ≤ m.v 41 → False := neg_trans

theorem c22787 (m : Model) : m.v 124 ≤ m.v 20 → m.v 20 ≤ m.v 66 → ¬ m.v 124 ≤ m.v 66 → False := neg_trans

theorem c22793 (m : Model) : m.v 124 ≤ m.v 20 → m.v 20 ≤ m.v 123 → ¬ m.v 124 ≤ m.v 123 → False := neg_trans

theorem c22805 (m : Model) : m.v 124 ≤ m.v 25 → m.v 25 ≤ m.v 18 → ¬ m.v 124 ≤ m.v 18 → False := neg_trans

theorem c22808 (m : Model) : m.v 124 ≤ m.v 25 → m.v 25 ≤ m.v 26 → ¬ m.v 124 ≤ m.v 26 → False := neg_trans

theorem c22813 (m : Model) : m.v 124 ≤ m.v 25 → m.v 25 ≤ m.v 67 → ¬ m.v 124 ≤ m.v 67 → False := neg_trans

theorem c22827 (m : Model) : m.v 124 ≤ m.v 26 → m.v 26 ≤ m.v 10 → ¬ m.v 124 ≤ m.v 10 → False := neg_trans

theorem c22828 (m : Model) : m.v 124 ≤ m.v 26 → m.v 26 ≤ m.v 12 → ¬ m.v 124 ≤ m.v 12 → False := neg_trans

theorem c22832 (m : Model) : m.v 124 ≤ m.v 26 → m.v 26 ≤ m.v 20 → ¬ m.v 124 ≤ m.v 20 → False := neg_trans

theorem c22834 (m : Model) : m.v 124 ≤ m.v 26 → m.v 26 ≤ m.v 27 → ¬ m.v 124 ≤ m.v 27 → False := neg_trans

theorem c22837 (m : Model) : m.v 124 ≤ m.v 26 → m.v 26 ≤ m.v 66 → ¬ m.v 124 ≤ m.v 66 → False := neg_trans

theorem c22838 (m : Model) : m.v 124 ≤ m.v 26 → m.v 26 ≤ m.v 68 → ¬ m.v 124 ≤ m.v 68 → False := neg_trans

theorem c22844 (m : Model) : m.v 124 ≤ m.v 26 → m.v 26 ≤ m.v 123 → ¬ m.v 124 ≤ m.v 123 → False := neg_trans

theorem c22845 (m : Model) : m.v 124 ≤ m.v 26 → m.v 26 ≤ m.v 125 → ¬ m.v 124 ≤ m.v 125 → False := neg_trans

theorem c22846 (m : Model) : m.v 124 ≤ m.v 26 → m.v 26 ≤ m.v 131 → ¬ m.v 124 ≤ m.v 131 → False := neg_trans

theorem c22847 (m : Model) : m.v 124 ≤ m.v 26 → m.v 26 ≤ m.v 139 → ¬ m.v 124 ≤ m.v 139 → False := neg_trans

theorem c22858 (m : Model) : m.v 124 ≤ m.v 27 → m.v 27 ≤ m.v 20 → ¬ m.v 124 ≤ m.v 20 → False := neg_trans

theorem c22861 (m : Model) : m.v 124 ≤ m.v 27 → m.v 27 ≤ m.v 33 → ¬ m.v 124 ≤ m.v 33 → False := neg_trans

theorem c22862 (m : Model) : m.v 124 ≤ m.v 27 → m.v 27 ≤ m.v 41 → ¬ m.v 124 ≤ m.v 41 → False := neg_trans

theorem c22863 (m : Model) : m.v 124 ≤ m.v 27 → m.v 27 ≤ m.v 66 → ¬ m.v 124 ≤ m.v 66 → False := neg_trans

theorem c22864 (m : Model) : m.v 124 ≤ m.v 27 → m.v 27 ≤ m.v 69 → ¬ m.v 124 ≤ m.v 69 → False := neg_trans

theorem c22866 (m : Model) : m.v 124 ≤ m.v 27 → m.v 27 ≤ m.v 75 → ¬ m.v 124 ≤ m.v 75 → False := neg_trans

theorem c22869 (m : Model) : m.v 124 ≤ m.v 27 → m.v 27 ≤ m.v 123 → ¬ m.v 124 ≤ m.v 123 → False := neg_trans

theorem c22887 (m : Model) : m.v 124 ≤ m.v 33 → m.v 33 ≤ m.v 41 → ¬ m.v 124 ≤ m.v 41 → False := neg_trans

theorem c22890 (m : Model) : m.v 124 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 124 ≤ m.v 74 → False := neg_trans

theorem c22894 (m : Model) : m.v 124 ≤ m.v 33 → m.v 33 ≤ m.v 123 → ¬ m.v 124 ≤ m.v 123 → False := neg_trans

theorem c22914 (m : Model) : m.v 124 ≤ m.v 41 → m.v 41 ≤ m.v 69 → ¬ m.v 124 ≤ m.v 69 → False := neg_trans

theorem c22919 (m : Model) : m.v 124 ≤ m.v 41 → m.v 41 ≤ m.v 125 → ¬ m.v 124 ≤ m.v 125 → False := neg_trans

theorem c22931 (m : Model) : m.v 124 ≤ m.v 66 → m.v 66 ≤ m.v 18 → ¬ m.v 124 ≤ m.v 18 → False := neg_trans

theorem c22956 (m : Model) : m.v 124 ≤ m.v 67 → m.v 67 ≤ m.v 17 → ¬ m.v 124 ≤ m.v 17 → False := neg_trans

theorem c22958 (m : Model) : m.v 124 ≤ m.v 67 → m.v 67 ≤ m.v 19 → ¬ m.v 124 ≤ m.v 19 → False := neg_trans

theorem c22960 (m : Model) : m.v 124 ≤ m.v 67 → m.v 67 ≤ m.v 25 → ¬ m.v 124 ≤ m.v 25 → False := neg_trans

theorem c22962 (m : Model) : m.v 124 ≤ m.v 67 → m.v 67 ≤ m.v 66 → ¬ m.v 124 ≤ m.v 66 → False := neg_trans

theorem c22963 (m : Model) : m.v 124 ≤ m.v 67 → m.v 67 ≤ m.v 68 → ¬ m.v 124 ≤ m.v 68 → False := neg_trans

theorem c22964 (m : Model) : m.v 124 ≤ m.v 67 → m.v 67 ≤ m.v 69 → ¬ m.v 124 ≤ m.v 69 → False := neg_trans

theorem c22987 (m : Model) : m.v 124 ≤ m.v 68 → m.v 68 ≤ m.v 41 → ¬ m.v 124 ≤ m.v 41 → False := neg_trans

theorem c22989 (m : Model) : m.v 124 ≤ m.v 68 → m.v 68 ≤ m.v 67 → ¬ m.v 124 ≤ m.v 67 → False := neg_trans

theorem c22990 (m : Model) : m.v 124 ≤ m.v 68 → m.v 68 ≤ m.v 69 → ¬ m.v 124 ≤ m.v 69 → False := neg_trans

theorem c22995 (m : Model) : m.v 124 ≤ m.v 68 → m.v 68 ≤ m.v 90 → ¬ m.v 124 ≤ m.v 90 → False := neg_trans

theorem c22996 (m : Model) : m.v 124 ≤ m.v 68 → m.v 68 ≤ m.v 123 → ¬ m.v 124 ≤ m.v 123 → False := neg_trans

theorem c23006 (m : Model) : m.v 124 ≤ m.v 69 → m.v 69 ≤ m.v 12 → ¬ m.v 124 ≤ m.v 12 → False := neg_trans

theorem c23009 (m : Model) : m.v 124 ≤ m.v 69 → m.v 69 ≤ m.v 19 → ¬ m.v 124 ≤ m.v 19 → False := neg_trans

theorem c23010 (m : Model) : m.v 124 ≤ m.v 69 → m.v 69 ≤ m.v 20 → ¬ m.v 124 ≤ m.v 20 → False := neg_trans

theorem c23016 (m : Model) : m.v 124 ≤ m.v 69 → m.v 69 ≤ m.v 74 → ¬ m.v 124 ≤ m.v 74 → False := neg_trans

theorem c23017 (m : Model) : m.v 124 ≤ m.v 69 → m.v 69 ≤ m.v 75 → ¬ m.v 124 ≤ m.v 75 → False := neg_trans

theorem c23021 (m : Model) : m.v 124 ≤ m.v 69 → m.v 69 ≤ m.v 123 → ¬ m.v 124 ≤ m.v 123 → False := neg_trans

theorem c23034 (m : Model) : m.v 124 ≤ m.v 74 → m.v 74 ≤ m.v 25 → ¬ m.v 124 ≤ m.v 25 → False := neg_trans

theorem c23035 (m : Model) : m.v 124 ≤ m.v 74 → m.v 74 ≤ m.v 26 → ¬ m.v 124 ≤ m.v 26 → False := neg_trans

theorem c23042 (m : Model) : m.v 124 ≤ m.v 74 → m.v 74 ≤ m.v 75 → ¬ m.v 124 ≤ m.v 75 → False := neg_trans

theorem c23056 (m : Model) : m.v 124 ≤ m.v 75 → m.v 75 ≤ m.v 12 → ¬ m.v 124 ≤ m.v 12 → False := neg_trans

theorem c23059 (m : Model) : m.v 124 ≤ m.v 75 → m.v 75 ≤ m.v 25 → ¬ m.v 124 ≤ m.v 25 → False := neg_trans

theorem c23061 (m : Model) : m.v 124 ≤ m.v 75 → m.v 75 ≤ m.v 27 → ¬ m.v 124 ≤ m.v 27 → False := neg_trans

theorem c23063 (m : Model) : m.v 124 ≤ m.v 75 → m.v 75 ≤ m.v 41 → ¬ m.v 124 ≤ m.v 41 → False := neg_trans

theorem c23065 (m : Model) : m.v 124 ≤ m.v 75 → m.v 75 ≤ m.v 67 → ¬ m.v 124 ≤ m.v 67 → False := neg_trans

theorem c23068 (m : Model) : m.v 124 ≤ m.v 75 → m.v 75 ≤ m.v 74 → ¬ m.v 124 ≤ m.v 74 → False := neg_trans

theorem c23069 (m : Model) : m.v 124 ≤ m.v 75 → m.v 75 ≤ m.v 76 → ¬ m.v 124 ≤ m.v 76 → False := neg_trans

theorem c23070 (m : Model) : m.v 124 ≤ m.v 75 → m.v 75 ≤ m.v 82 → ¬ m.v 124 ≤ m.v 82 → False := neg_trans

theorem c23097 (m : Model) : m.v 124 ≤ m.v 76 → m.v 76 ≤ m.v 123 → ¬ m.v 124 ≤ m.v 123 → False := neg_trans

theorem c23110 (m : Model) : m.v 124 ≤ m.v 82 → m.v 82 ≤ m.v 25 → ¬ m.v 124 ≤ m.v 25 → False := neg_trans

theorem c23117 (m : Model) : m.v 124 ≤ m.v 82 → m.v 82 ≤ m.v 69 → ¬ m.v 124 ≤ m.v 69 → False := neg_trans

theorem c23120 (m : Model) : m.v 124 ≤ m.v 82 → m.v 82 ≤ m.v 76 → ¬ m.v 124 ≤ m.v 76 → False := neg_trans

theorem c23122 (m : Model) : m.v 124 ≤ m.v 82 → m.v 82 ≤ m.v 123 → ¬ m.v 124 ≤ m.v 123 → False := neg_trans

theorem c23169 (m : Model) : m.v 124 ≤ m.v 123 → m.v 123 ≤ m.v 74 → ¬ m.v 124 ≤ m.v 74 → False := neg_trans

theorem c23176 (m : Model) : m.v 124 ≤ m.v 123 → m.v 123 ≤ m.v 139 → ¬ m.v 124 ≤ m.v 139 → False := neg_trans

theorem c23179 (m : Model) : m.v 124 ≤ m.v 123 → m.v 123 ≤ m.v 188 → ¬ m.v 124 ≤ m.v 188 → False := neg_trans

theorem c23185 (m : Model) : m.v 124 ≤ m.v 125 → m.v 125 ≤ m.v 19 → ¬ m.v 124 ≤ m.v 19 → False := neg_trans

theorem c23186 (m : Model) : m.v 124 ≤ m.v 125 → m.v 125 ≤ m.v 20 → ¬ m.v 124 ≤ m.v 20 → False := neg_trans

theorem c23187 (m : Model) : m.v 124 ≤ m.v 125 → m.v 125 ≤ m.v 25 → ¬ m.v 124 ≤ m.v 25 → False := neg_trans

theorem c23188 (m : Model) : m.v 124 ≤ m.v 125 → m.v 125 ≤ m.v 26 → ¬ m.v 124 ≤ m.v 26 → False := neg_trans

theorem c23189 (m : Model) : m.v 124 ≤ m.v 125 → m.v 125 ≤ m.v 27 → ¬ m.v 124 ≤ m.v 27 → False := neg_trans

theorem c23190 (m : Model) : m.v 124 ≤ m.v 125 → m.v 125 ≤ m.v 41 → ¬ m.v 124 ≤ m.v 41 → False := neg_trans

theorem c23192 (m : Model) : m.v 124 ≤ m.v 125 → m.v 125 ≤ m.v 67 → ¬ m.v 124 ≤ m.v 67 → False := neg_trans

theorem c23193 (m : Model) : m.v 124 ≤ m.v 125 → m.v 125 ≤ m.v 68 → ¬ m.v 124 ≤ m.v 68 → False := neg_trans

theorem c23194 (m : Model) : m.v 124 ≤ m.v 125 → m.v 125 ≤ m.v 69 → ¬ m.v 124 ≤ m.v 69 → False := neg_trans

theorem c23196 (m : Model) : m.v 124 ≤ m.v 125 → m.v 125 ≤ m.v 75 → ¬ m.v 124 ≤ m.v 75 → False := neg_trans

theorem c23200 (m : Model) : m.v 124 ≤ m.v 125 → m.v 125 ≤ m.v 131 → ¬ m.v 124 ≤ m.v 131 → False := neg_trans

theorem c23201 (m : Model) : m.v 124 ≤ m.v 125 → m.v 125 ≤ m.v 132 → ¬ m.v 124 ≤ m.v 132 → False := neg_trans

theorem c23203 (m : Model) : m.v 124 ≤ m.v 125 → m.v 125 ≤ m.v 180 → ¬ m.v 124 ≤ m.v 180 → False := neg_trans

theorem c23209 (m : Model) : m.v 124 ≤ m.v 131 → m.v 131 ≤ m.v 17 → ¬ m.v 124 ≤ m.v 17 → False := neg_trans

theorem c23212 (m : Model) : m.v 124 ≤ m.v 131 → m.v 131 ≤ m.v 20 → ¬ m.v 124 ≤ m.v 20 → False := neg_trans

theorem c23214 (m : Model) : m.v 124 ≤ m.v 131 → m.v 131 ≤ m.v 26 → ¬ m.v 124 ≤ m.v 26 → False := neg_trans

theorem c23216 (m : Model) : m.v 124 ≤ m.v 131 → m.v 131 ≤ m.v 41 → ¬ m.v 124 ≤ m.v 41 → False := neg_trans

theorem c23217 (m : Model) : m.v 124 ≤ m.v 131 → m.v 131 ≤ m.v 66 → ¬ m.v 124 ≤ m.v 66 → False := neg_trans

theorem c23220 (m : Model) : m.v 124 ≤ m.v 131 → m.v 131 ≤ m.v 69 → ¬ m.v 124 ≤ m.v 69 → False := neg_trans

theorem c23222 (m : Model) : m.v 124 ≤ m.v 131 → m.v 131 ≤ m.v 75 → ¬ m.v 124 ≤ m.v 75 → False := neg_trans

theorem c23224 (m : Model) : m.v 124 ≤ m.v 131 → m.v 131 ≤ m.v 90 → ¬ m.v 124 ≤ m.v 90 → False := neg_trans

theorem c23234 (m : Model) : m.v 124 ≤ m.v 132 → m.v 132 ≤ m.v 17 → ¬ m.v 124 ≤ m.v 17 → False := neg_trans

theorem c23241 (m : Model) : m.v 124 ≤ m.v 132 → m.v 132 ≤ m.v 41 → ¬ m.v 124 ≤ m.v 41 → False := neg_trans

theorem c23242 (m : Model) : m.v 124 ≤ m.v 132 → m.v 132 ≤ m.v 66 → ¬ m.v 124 ≤ m.v 66 → False := neg_trans

theorem c23249 (m : Model) : m.v 124 ≤ m.v 132 → m.v 132 ≤ m.v 90 → ¬ m.v 124 ≤ m.v 90 → False := neg_trans

theorem c23251 (m : Model) : m.v 124 ≤ m.v 132 → m.v 132 ≤ m.v 125 → ¬ m.v 124 ≤ m.v 125 → False := neg_trans

theorem c23260 (m : Model) : m.v 124 ≤ m.v 139 → m.v 139 ≤ m.v 17 → ¬ m.v 124 ≤ m.v 17 → False := neg_trans

theorem c23267 (m : Model) : m.v 124 ≤ m.v 139 → m.v 139 ≤ m.v 41 → ¬ m.v 124 ≤ m.v 41 → False := neg_trans

theorem c23268 (m : Model) : m.v 124 ≤ m.v 139 → m.v 139 ≤ m.v 66 → ¬ m.v 124 ≤ m.v 66 → False := neg_trans

theorem c23285 (m : Model) : m.v 124 ≤ m.v 180 → m.v 180 ≤ m.v 12 → ¬ m.v 124 ≤ m.v 12 → False := neg_trans

theorem c23286 (m : Model) : m.v 124 ≤ m.v 180 → m.v 180 ≤ m.v 17 → ¬ m.v 124 ≤ m.v 17 → False := neg_trans

theorem c23288 (m : Model) : m.v 124 ≤ m.v 180 → m.v 180 ≤ m.v 19 → ¬ m.v 124 ≤ m.v 19 → False := neg_trans

theorem c23294 (m : Model) : m.v 124 ≤ m.v 180 → m.v 180 ≤ m.v 66 → ¬ m.v 124 ≤ m.v 66 → False := neg_trans

theorem c23307 (m : Model) : m.v 124 ≤ m.v 180 → m.v 180 ≤ m.v 181 → ¬ m.v 124 ≤ m.v 181 → False := neg_trans

theorem c23308 (m : Model) : m.v 124 ≤ m.v 180 → m.v 180 ≤ m.v 188 → ¬ m.v 124 ≤ m.v 188 → False := neg_trans

theorem c23311 (m : Model) : m.v 124 ≤ m.v 181 → m.v 181 ≤ m.v 17 → ¬ m.v 124 ≤ m.v 17 → False := neg_trans

theorem c23318 (m : Model) : m.v 124 ≤ m.v 181 → m.v 181 ≤ m.v 41 → ¬ m.v 124 ≤ m.v 41 → False := neg_trans

theorem c23319 (m : Model) : m.v 124 ≤ m.v 181 → m.v 181 ≤ m.v 66 → ¬ m.v 124 ≤ m.v 66 → False := neg_trans

theorem c23329 (m : Model) : m.v 124 ≤ m.v 181 → m.v 181 ≤ m.v 131 → ¬ m.v 124 ≤ m.v 131 → False := neg_trans

theorem c23333 (m : Model) : m.v 124 ≤ m.v 181 → m.v 181 ≤ m.v 188 → ¬ m.v 124 ≤ m.v 188 → False := neg_trans

theorem c23337 (m : Model) : m.v 124 ≤ m.v 188 → m.v 188 ≤ m.v 17 → ¬ m.v 124 ≤ m.v 17 → False := neg_trans

theorem c23344 (m : Model) : m.v 124 ≤ m.v 188 → m.v 188 ≤ m.v 41 → ¬ m.v 124 ≤ m.v 41 → False := neg_trans

theorem c23345 (m : Model) : m.v 124 ≤ m.v 188 → m.v 188 ≤ m.v 66 → ¬ m.v 124 ≤ m.v 66 → False := neg_trans

theorem c23382 (m : Model) : m.v 124 ≤ m.v 237 → m.v 237 ≤ m.v 139 → ¬ m.v 124 ≤ m.v 139 → False := neg_trans

theorem c23407 (m : Model) : m.v 125 ≤ m.v 9 → m.v 9 ≤ m.v 124 → ¬ m.v 125 ≤ m.v 124 → False := neg_trans

theorem c23428 (m : Model) : m.v 125 ≤ m.v 10 → m.v 10 ≤ m.v 76 → ¬ m.v 125 ≤ m.v 76 → False := neg_trans

theorem c23432 (m : Model) : m.v 125 ≤ m.v 10 → m.v 10 ≤ m.v 124 → ¬ m.v 125 ≤ m.v 124 → False := neg_trans

theorem c23434 (m : Model) : m.v 125 ≤ m.v 10 → m.v 10 ≤ m.v 181 → ¬ m.v 125 ≤ m.v 181 → False := neg_trans

theorem c23435 (m : Model) : m.v 125 ≤ m.v 10 → m.v 10 ≤ m.v 188 → ¬ m.v 125 ≤ m.v 188 → False := neg_trans

theorem c23444 (m : Model) : m.v 125 ≤ m.v 13 → m.v 13 ≤ m.v 27 → ¬ m.v 125 ≤ m.v 27 → False := neg_trans

theorem c23447 (m : Model) : m.v 125 ≤ m.v 13 → m.v 13 ≤ m.v 66 → ¬ m.v 125 ≤ m.v 66 → False := neg_trans

theorem c23456 (m : Model) : m.v 125 ≤ m.v 13 → m.v 13 ≤ m.v 132 → ¬ m.v 125 ≤ m.v 132 → False := neg_trans

theorem c23471 (m : Model) : m.v 125 ≤ m.v 17 → m.v 17 ≤ m.v 41 → ¬ m.v 125 ≤ m.v 41 → False := neg_trans

theorem c23484 (m : Model) : m.v 125 ≤ m.v 17 → m.v 17 ≤ m.v 180 → ¬ m.v 125 ≤ m.v 180 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
