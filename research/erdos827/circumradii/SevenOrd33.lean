import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c28220 (m : Model) : m.v 188 ≤ m.v 34 → m.v 34 ≤ m.v 41 → ¬ m.v 188 ≤ m.v 41 → False := neg_trans

theorem c28231 (m : Model) : m.v 188 ≤ m.v 34 → m.v 34 ≤ m.v 139 → ¬ m.v 188 ≤ m.v 139 → False := neg_trans

theorem c28240 (m : Model) : m.v 188 ≤ m.v 41 → m.v 41 ≤ m.v 20 → ¬ m.v 188 ≤ m.v 20 → False := neg_trans

theorem c28245 (m : Model) : m.v 188 ≤ m.v 41 → m.v 41 ≤ m.v 34 → ¬ m.v 188 ≤ m.v 34 → False := neg_trans

theorem c28254 (m : Model) : m.v 188 ≤ m.v 41 → m.v 41 ≤ m.v 125 → ¬ m.v 188 ≤ m.v 125 → False := neg_trans

theorem c28256 (m : Model) : m.v 188 ≤ m.v 41 → m.v 41 ≤ m.v 132 → ¬ m.v 188 ≤ m.v 132 → False := neg_trans

theorem c28261 (m : Model) : m.v 188 ≤ m.v 66 → m.v 66 ≤ m.v 10 → ¬ m.v 188 ≤ m.v 10 → False := neg_trans

theorem c28262 (m : Model) : m.v 188 ≤ m.v 66 → m.v 66 ≤ m.v 12 → ¬ m.v 188 ≤ m.v 12 → False := neg_trans

theorem c28263 (m : Model) : m.v 188 ≤ m.v 66 → m.v 66 ≤ m.v 13 → ¬ m.v 188 ≤ m.v 13 → False := neg_trans

theorem c28264 (m : Model) : m.v 188 ≤ m.v 66 → m.v 66 ≤ m.v 17 → ¬ m.v 188 ≤ m.v 17 → False := neg_trans

theorem c28265 (m : Model) : m.v 188 ≤ m.v 66 → m.v 66 ≤ m.v 19 → ¬ m.v 188 ≤ m.v 19 → False := neg_trans

theorem c28266 (m : Model) : m.v 188 ≤ m.v 66 → m.v 66 ≤ m.v 20 → ¬ m.v 188 ≤ m.v 20 → False := neg_trans

theorem c28268 (m : Model) : m.v 188 ≤ m.v 66 → m.v 66 ≤ m.v 26 → ¬ m.v 188 ≤ m.v 26 → False := neg_trans

theorem c28269 (m : Model) : m.v 188 ≤ m.v 66 → m.v 66 ≤ m.v 27 → ¬ m.v 188 ≤ m.v 27 → False := neg_trans

theorem c28276 (m : Model) : m.v 188 ≤ m.v 66 → m.v 66 ≤ m.v 83 → ¬ m.v 188 ≤ m.v 83 → False := neg_trans

theorem c28283 (m : Model) : m.v 188 ≤ m.v 66 → m.v 66 ≤ m.v 139 → ¬ m.v 188 ≤ m.v 139 → False := neg_trans

theorem c28285 (m : Model) : m.v 188 ≤ m.v 66 → m.v 66 ≤ m.v 181 → ¬ m.v 188 ≤ m.v 181 → False := neg_trans

theorem c28295 (m : Model) : m.v 188 ≤ m.v 68 → m.v 68 ≤ m.v 66 → ¬ m.v 188 ≤ m.v 66 → False := neg_trans

theorem c28300 (m : Model) : m.v 188 ≤ m.v 68 → m.v 68 ≤ m.v 82 → ¬ m.v 188 ≤ m.v 82 → False := neg_trans

theorem c28308 (m : Model) : m.v 188 ≤ m.v 68 → m.v 68 ≤ m.v 139 → ¬ m.v 188 ≤ m.v 139 → False := neg_trans

theorem c28316 (m : Model) : m.v 188 ≤ m.v 69 → m.v 69 ≤ m.v 20 → ¬ m.v 188 ≤ m.v 20 → False := neg_trans

theorem c28319 (m : Model) : m.v 188 ≤ m.v 69 → m.v 69 ≤ m.v 41 → ¬ m.v 188 ≤ m.v 41 → False := neg_trans

theorem c28326 (m : Model) : m.v 188 ≤ m.v 69 → m.v 69 ≤ m.v 83 → ¬ m.v 188 ≤ m.v 83 → False := neg_trans

theorem c28333 (m : Model) : m.v 188 ≤ m.v 69 → m.v 69 ≤ m.v 139 → ¬ m.v 188 ≤ m.v 139 → False := neg_trans

theorem c28338 (m : Model) : m.v 188 ≤ m.v 74 → m.v 74 ≤ m.v 13 → ¬ m.v 188 ≤ m.v 13 → False := neg_trans

theorem c28340 (m : Model) : m.v 188 ≤ m.v 74 → m.v 74 ≤ m.v 25 → ¬ m.v 188 ≤ m.v 25 → False := neg_trans

theorem c28342 (m : Model) : m.v 188 ≤ m.v 74 → m.v 74 ≤ m.v 27 → ¬ m.v 188 ≤ m.v 27 → False := neg_trans

theorem c28343 (m : Model) : m.v 188 ≤ m.v 74 → m.v 74 ≤ m.v 33 → ¬ m.v 188 ≤ m.v 33 → False := neg_trans

theorem c28352 (m : Model) : m.v 188 ≤ m.v 74 → m.v 74 ≤ m.v 90 → ¬ m.v 188 ≤ m.v 90 → False := neg_trans

theorem c28355 (m : Model) : m.v 188 ≤ m.v 74 → m.v 74 ≤ m.v 125 → ¬ m.v 188 ≤ m.v 125 → False := neg_trans

theorem c28414 (m : Model) : m.v 188 ≤ m.v 82 → m.v 82 ≤ m.v 12 → ¬ m.v 188 ≤ m.v 12 → False := neg_trans

theorem c28417 (m : Model) : m.v 188 ≤ m.v 82 → m.v 82 ≤ m.v 25 → ¬ m.v 188 ≤ m.v 25 → False := neg_trans

theorem c28418 (m : Model) : m.v 188 ≤ m.v 82 → m.v 82 ≤ m.v 26 → ¬ m.v 188 ≤ m.v 26 → False := neg_trans

theorem c28419 (m : Model) : m.v 188 ≤ m.v 82 → m.v 82 ≤ m.v 33 → ¬ m.v 188 ≤ m.v 33 → False := neg_trans

theorem c28421 (m : Model) : m.v 188 ≤ m.v 82 → m.v 82 ≤ m.v 41 → ¬ m.v 188 ≤ m.v 41 → False := neg_trans

theorem c28454 (m : Model) : m.v 188 ≤ m.v 83 → m.v 83 ≤ m.v 90 → ¬ m.v 188 ≤ m.v 90 → False := neg_trans

theorem c28459 (m : Model) : m.v 188 ≤ m.v 83 → m.v 83 ≤ m.v 139 → ¬ m.v 188 ≤ m.v 139 → False := neg_trans

theorem c28460 (m : Model) : m.v 188 ≤ m.v 83 → m.v 83 ≤ m.v 180 → ¬ m.v 188 ≤ m.v 180 → False := neg_trans

theorem c28495 (m : Model) : m.v 188 ≤ m.v 123 → m.v 123 ≤ m.v 27 → ¬ m.v 188 ≤ m.v 27 → False := neg_trans

theorem c28496 (m : Model) : m.v 188 ≤ m.v 123 → m.v 123 ≤ m.v 33 → ¬ m.v 188 ≤ m.v 33 → False := neg_trans

theorem c28572 (m : Model) : m.v 188 ≤ m.v 131 → m.v 131 ≤ m.v 33 → ¬ m.v 188 ≤ m.v 33 → False := neg_trans

theorem c28586 (m : Model) : m.v 188 ≤ m.v 131 → m.v 131 ≤ m.v 132 → ¬ m.v 188 ≤ m.v 132 → False := neg_trans

theorem c28587 (m : Model) : m.v 188 ≤ m.v 131 → m.v 131 ≤ m.v 139 → ¬ m.v 188 ≤ m.v 139 → False := neg_trans

theorem c28598 (m : Model) : m.v 188 ≤ m.v 132 → m.v 132 ≤ m.v 34 → ¬ m.v 188 ≤ m.v 34 → False := neg_trans

theorem c28694 (m : Model) : m.v 188 ≤ m.v 237 → m.v 237 ≤ m.v 12 → ¬ m.v 188 ≤ m.v 12 → False := neg_trans

theorem c28695 (m : Model) : m.v 188 ≤ m.v 237 → m.v 237 ≤ m.v 13 → ¬ m.v 188 ≤ m.v 13 → False := neg_trans

theorem c28697 (m : Model) : m.v 188 ≤ m.v 237 → m.v 237 ≤ m.v 20 → ¬ m.v 188 ≤ m.v 20 → False := neg_trans

theorem c28699 (m : Model) : m.v 188 ≤ m.v 237 → m.v 237 ≤ m.v 26 → ¬ m.v 188 ≤ m.v 26 → False := neg_trans

theorem c28700 (m : Model) : m.v 188 ≤ m.v 237 → m.v 237 ≤ m.v 27 → ¬ m.v 188 ≤ m.v 27 → False := neg_trans

theorem c28706 (m : Model) : m.v 188 ≤ m.v 237 → m.v 237 ≤ m.v 74 → ¬ m.v 188 ≤ m.v 74 → False := neg_trans

theorem c28707 (m : Model) : m.v 188 ≤ m.v 237 → m.v 237 ≤ m.v 75 → ¬ m.v 188 ≤ m.v 75 → False := neg_trans

theorem c28708 (m : Model) : m.v 188 ≤ m.v 237 → m.v 237 ≤ m.v 76 → ¬ m.v 188 ≤ m.v 76 → False := neg_trans

theorem c28713 (m : Model) : m.v 188 ≤ m.v 237 → m.v 237 ≤ m.v 124 → ¬ m.v 188 ≤ m.v 124 → False := neg_trans

theorem c28714 (m : Model) : m.v 188 ≤ m.v 237 → m.v 237 ≤ m.v 125 → ¬ m.v 188 ≤ m.v 125 → False := neg_trans

theorem c28741 (m : Model) : m.v 237 ≤ m.v 11 → m.v 11 ≤ m.v 131 → ¬ m.v 237 ≤ m.v 131 → False := neg_trans

theorem c28743 (m : Model) : m.v 237 ≤ m.v 11 → m.v 11 ≤ m.v 180 → ¬ m.v 237 ≤ m.v 180 → False := neg_trans

theorem c28744 (m : Model) : m.v 237 ≤ m.v 11 → m.v 11 ≤ m.v 181 → ¬ m.v 237 ≤ m.v 181 → False := neg_trans

theorem c28745 (m : Model) : m.v 237 ≤ m.v 12 → m.v 12 ≤ m.v 11 → ¬ m.v 237 ≤ m.v 11 → False := neg_trans

theorem c28767 (m : Model) : m.v 237 ≤ m.v 12 → m.v 12 ≤ m.v 139 → ¬ m.v 237 ≤ m.v 139 → False := neg_trans

theorem c28768 (m : Model) : m.v 237 ≤ m.v 12 → m.v 12 ≤ m.v 180 → ¬ m.v 237 ≤ m.v 180 → False := neg_trans

theorem c28769 (m : Model) : m.v 237 ≤ m.v 12 → m.v 12 ≤ m.v 188 → ¬ m.v 237 ≤ m.v 188 → False := neg_trans

theorem c28770 (m : Model) : m.v 237 ≤ m.v 13 → m.v 13 ≤ m.v 11 → ¬ m.v 237 ≤ m.v 11 → False := neg_trans

theorem c28771 (m : Model) : m.v 237 ≤ m.v 13 → m.v 13 ≤ m.v 12 → ¬ m.v 237 ≤ m.v 12 → False := neg_trans

theorem c28792 (m : Model) : m.v 237 ≤ m.v 13 → m.v 13 ≤ m.v 139 → ¬ m.v 237 ≤ m.v 139 → False := neg_trans

theorem c28793 (m : Model) : m.v 237 ≤ m.v 13 → m.v 13 ≤ m.v 181 → ¬ m.v 237 ≤ m.v 181 → False := neg_trans

theorem c28794 (m : Model) : m.v 237 ≤ m.v 13 → m.v 13 ≤ m.v 188 → ¬ m.v 237 ≤ m.v 188 → False := neg_trans

theorem c28796 (m : Model) : m.v 237 ≤ m.v 18 → m.v 18 ≤ m.v 12 → ¬ m.v 237 ≤ m.v 12 → False := neg_trans

theorem c28797 (m : Model) : m.v 237 ≤ m.v 18 → m.v 18 ≤ m.v 13 → ¬ m.v 237 ≤ m.v 13 → False := neg_trans

theorem c28802 (m : Model) : m.v 237 ≤ m.v 18 → m.v 18 ≤ m.v 27 → ¬ m.v 237 ≤ m.v 27 → False := neg_trans

theorem c28803 (m : Model) : m.v 237 ≤ m.v 18 → m.v 18 ≤ m.v 33 → ¬ m.v 237 ≤ m.v 33 → False := neg_trans

theorem c28804 (m : Model) : m.v 237 ≤ m.v 18 → m.v 18 ≤ m.v 34 → ¬ m.v 237 ≤ m.v 34 → False := neg_trans

theorem c28818 (m : Model) : m.v 237 ≤ m.v 18 → m.v 18 ≤ m.v 180 → ¬ m.v 237 ≤ m.v 180 → False := neg_trans

theorem c28819 (m : Model) : m.v 237 ≤ m.v 18 → m.v 18 ≤ m.v 181 → ¬ m.v 237 ≤ m.v 181 → False := neg_trans

theorem c28822 (m : Model) : m.v 237 ≤ m.v 19 → m.v 19 ≤ m.v 13 → ¬ m.v 237 ≤ m.v 13 → False := neg_trans

theorem c28823 (m : Model) : m.v 237 ≤ m.v 19 → m.v 19 ≤ m.v 18 → ¬ m.v 237 ≤ m.v 18 → False := neg_trans

theorem c28828 (m : Model) : m.v 237 ≤ m.v 19 → m.v 19 ≤ m.v 33 → ¬ m.v 237 ≤ m.v 33 → False := neg_trans

theorem c28830 (m : Model) : m.v 237 ≤ m.v 19 → m.v 19 ≤ m.v 41 → ¬ m.v 237 ≤ m.v 41 → False := neg_trans

theorem c28843 (m : Model) : m.v 237 ≤ m.v 19 → m.v 19 ≤ m.v 180 → ¬ m.v 237 ≤ m.v 180 → False := neg_trans

theorem c28847 (m : Model) : m.v 237 ≤ m.v 20 → m.v 20 ≤ m.v 13 → ¬ m.v 237 ≤ m.v 13 → False := neg_trans

theorem c28848 (m : Model) : m.v 237 ≤ m.v 20 → m.v 20 ≤ m.v 18 → ¬ m.v 237 ≤ m.v 18 → False := neg_trans

theorem c28854 (m : Model) : m.v 237 ≤ m.v 20 → m.v 20 ≤ m.v 34 → ¬ m.v 237 ≤ m.v 34 → False := neg_trans

theorem c28855 (m : Model) : m.v 237 ≤ m.v 20 → m.v 20 ≤ m.v 41 → ¬ m.v 237 ≤ m.v 41 → False := neg_trans

theorem c28873 (m : Model) : m.v 237 ≤ m.v 25 → m.v 25 ≤ m.v 18 → ¬ m.v 237 ≤ m.v 18 → False := neg_trans

theorem c28874 (m : Model) : m.v 237 ≤ m.v 25 → m.v 25 ≤ m.v 19 → ¬ m.v 237 ≤ m.v 19 → False := neg_trans

theorem c28875 (m : Model) : m.v 237 ≤ m.v 25 → m.v 25 ≤ m.v 20 → ¬ m.v 237 ≤ m.v 20 → False := neg_trans

theorem c28877 (m : Model) : m.v 237 ≤ m.v 25 → m.v 25 ≤ m.v 27 → ¬ m.v 237 ≤ m.v 27 → False := neg_trans

theorem c28885 (m : Model) : m.v 237 ≤ m.v 25 → m.v 25 ≤ m.v 82 → ¬ m.v 237 ≤ m.v 82 → False := neg_trans

theorem c28889 (m : Model) : m.v 237 ≤ m.v 25 → m.v 25 ≤ m.v 125 → ¬ m.v 237 ≤ m.v 125 → False := neg_trans

theorem c28890 (m : Model) : m.v 237 ≤ m.v 25 → m.v 25 ≤ m.v 131 → ¬ m.v 237 ≤ m.v 131 → False := neg_trans

theorem c28904 (m : Model) : m.v 237 ≤ m.v 26 → m.v 26 ≤ m.v 34 → ¬ m.v 237 ≤ m.v 34 → False := neg_trans

theorem c28916 (m : Model) : m.v 237 ≤ m.v 26 → m.v 26 ≤ m.v 139 → ¬ m.v 237 ≤ m.v 139 → False := neg_trans

theorem c28991 (m : Model) : m.v 237 ≤ m.v 34 → m.v 34 ≤ m.v 131 → ¬ m.v 237 ≤ m.v 131 → False := neg_trans

theorem c28998 (m : Model) : m.v 237 ≤ m.v 41 → m.v 41 ≤ m.v 12 → ¬ m.v 237 ≤ m.v 12 → False := neg_trans

theorem c29001 (m : Model) : m.v 237 ≤ m.v 41 → m.v 41 ≤ m.v 19 → ¬ m.v 237 ≤ m.v 19 → False := neg_trans

theorem c29017 (m : Model) : m.v 237 ≤ m.v 41 → m.v 41 ≤ m.v 131 → ¬ m.v 237 ≤ m.v 131 → False := neg_trans

theorem c29018 (m : Model) : m.v 237 ≤ m.v 41 → m.v 41 ≤ m.v 132 → ¬ m.v 237 ≤ m.v 132 → False := neg_trans

theorem c29025 (m : Model) : m.v 237 ≤ m.v 67 → m.v 67 ≤ m.v 13 → ¬ m.v 237 ≤ m.v 13 → False := neg_trans

theorem c29026 (m : Model) : m.v 237 ≤ m.v 67 → m.v 67 ≤ m.v 18 → ¬ m.v 237 ≤ m.v 18 → False := neg_trans

theorem c29027 (m : Model) : m.v 237 ≤ m.v 67 → m.v 67 ≤ m.v 19 → ¬ m.v 237 ≤ m.v 19 → False := neg_trans

theorem c29036 (m : Model) : m.v 237 ≤ m.v 67 → m.v 67 ≤ m.v 76 → ¬ m.v 237 ≤ m.v 76 → False := neg_trans

theorem c29037 (m : Model) : m.v 237 ≤ m.v 67 → m.v 67 ≤ m.v 82 → ¬ m.v 237 ≤ m.v 82 → False := neg_trans

theorem c29038 (m : Model) : m.v 237 ≤ m.v 67 → m.v 67 ≤ m.v 83 → ¬ m.v 237 ≤ m.v 83 → False := neg_trans

theorem c29042 (m : Model) : m.v 237 ≤ m.v 67 → m.v 67 ≤ m.v 125 → ¬ m.v 237 ≤ m.v 125 → False := neg_trans

theorem c29050 (m : Model) : m.v 237 ≤ m.v 68 → m.v 68 ≤ m.v 13 → ¬ m.v 237 ≤ m.v 13 → False := neg_trans

theorem c29051 (m : Model) : m.v 237 ≤ m.v 68 → m.v 68 ≤ m.v 18 → ¬ m.v 237 ≤ m.v 18 → False := neg_trans

theorem c29056 (m : Model) : m.v 237 ≤ m.v 68 → m.v 68 ≤ m.v 41 → ¬ m.v 237 ≤ m.v 41 → False := neg_trans

theorem c29057 (m : Model) : m.v 237 ≤ m.v 68 → m.v 68 ≤ m.v 67 → ¬ m.v 237 ≤ m.v 67 → False := neg_trans

theorem c29058 (m : Model) : m.v 237 ≤ m.v 68 → m.v 68 ≤ m.v 69 → ¬ m.v 237 ≤ m.v 69 → False := neg_trans

theorem c29062 (m : Model) : m.v 237 ≤ m.v 68 → m.v 68 ≤ m.v 82 → ¬ m.v 237 ≤ m.v 82 → False := neg_trans

theorem c29064 (m : Model) : m.v 237 ≤ m.v 68 → m.v 68 ≤ m.v 90 → ¬ m.v 237 ≤ m.v 90 → False := neg_trans

theorem c29075 (m : Model) : m.v 237 ≤ m.v 69 → m.v 69 ≤ m.v 13 → ¬ m.v 237 ≤ m.v 13 → False := neg_trans

theorem c29076 (m : Model) : m.v 237 ≤ m.v 69 → m.v 69 ≤ m.v 18 → ¬ m.v 237 ≤ m.v 18 → False := neg_trans

theorem c29082 (m : Model) : m.v 237 ≤ m.v 69 → m.v 69 ≤ m.v 67 → ¬ m.v 237 ≤ m.v 67 → False := neg_trans

theorem c29088 (m : Model) : m.v 237 ≤ m.v 69 → m.v 69 ≤ m.v 83 → ¬ m.v 237 ≤ m.v 83 → False := neg_trans

theorem c29089 (m : Model) : m.v 237 ≤ m.v 69 → m.v 69 ≤ m.v 90 → ¬ m.v 237 ≤ m.v 90 → False := neg_trans

theorem c29100 (m : Model) : m.v 237 ≤ m.v 74 → m.v 74 ≤ m.v 13 → ¬ m.v 237 ≤ m.v 13 → False := neg_trans

theorem c29101 (m : Model) : m.v 237 ≤ m.v 74 → m.v 74 ≤ m.v 18 → ¬ m.v 237 ≤ m.v 18 → False := neg_trans

theorem c29102 (m : Model) : m.v 237 ≤ m.v 74 → m.v 74 ≤ m.v 25 → ¬ m.v 237 ≤ m.v 25 → False := neg_trans

theorem c29105 (m : Model) : m.v 237 ≤ m.v 74 → m.v 74 ≤ m.v 33 → ¬ m.v 237 ≤ m.v 33 → False := neg_trans

theorem c29106 (m : Model) : m.v 237 ≤ m.v 74 → m.v 74 ≤ m.v 34 → ¬ m.v 237 ≤ m.v 34 → False := neg_trans

theorem c29107 (m : Model) : m.v 237 ≤ m.v 74 → m.v 74 ≤ m.v 67 → ¬ m.v 237 ≤ m.v 67 → False := neg_trans

theorem c29117 (m : Model) : m.v 237 ≤ m.v 74 → m.v 74 ≤ m.v 125 → ¬ m.v 237 ≤ m.v 125 → False := neg_trans

theorem c29126 (m : Model) : m.v 237 ≤ m.v 75 → m.v 75 ≤ m.v 19 → ¬ m.v 237 ≤ m.v 19 → False := neg_trans

theorem c29127 (m : Model) : m.v 237 ≤ m.v 75 → m.v 75 ≤ m.v 25 → ¬ m.v 237 ≤ m.v 25 → False := neg_trans

theorem c29128 (m : Model) : m.v 237 ≤ m.v 75 → m.v 75 ≤ m.v 26 → ¬ m.v 237 ≤ m.v 26 → False := neg_trans

theorem c29131 (m : Model) : m.v 237 ≤ m.v 75 → m.v 75 ≤ m.v 41 → ¬ m.v 237 ≤ m.v 41 → False := neg_trans

theorem c29252 (m : Model) : m.v 237 ≤ m.v 123 → m.v 123 ≤ m.v 18 → ¬ m.v 237 ≤ m.v 18 → False := neg_trans

theorem c29258 (m : Model) : m.v 237 ≤ m.v 123 → m.v 123 ≤ m.v 33 → ¬ m.v 237 ≤ m.v 33 → False := neg_trans

theorem c29259 (m : Model) : m.v 237 ≤ m.v 123 → m.v 123 ≤ m.v 34 → ¬ m.v 237 ≤ m.v 34 → False := neg_trans

theorem c29278 (m : Model) : m.v 237 ≤ m.v 124 → m.v 124 ≤ m.v 19 → ¬ m.v 237 ≤ m.v 19 → False := neg_trans

theorem c29281 (m : Model) : m.v 237 ≤ m.v 124 → m.v 124 ≤ m.v 26 → ¬ m.v 237 ≤ m.v 26 → False := neg_trans

theorem c29284 (m : Model) : m.v 237 ≤ m.v 124 → m.v 124 ≤ m.v 41 → ¬ m.v 237 ≤ m.v 41 → False := neg_trans

theorem c29307 (m : Model) : m.v 237 ≤ m.v 125 → m.v 125 ≤ m.v 27 → ¬ m.v 237 ≤ m.v 27 → False := neg_trans

theorem c32114 (m : Model) : m.hi 66 → False := by
  intro h
  exact m.bad (Nine.good_seven_boundary m.x m.hp m.ord (Or.inl h))

theorem c32115 (m : Model) : ¬ m.hi 1266 → False := by
  intro h
  apply m.bad
  apply Nine.good_seven_boundary m.x m.hp m.ord
  exact Or.inr (lt_of_le_of_ne (not_lt.mp h) (m.nu 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))


end RectangularCircumradii.Signed.SevenMix
