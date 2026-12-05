import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c6712 (m : Model) : m.v 17 ≤ m.v 12 → m.v 12 ≤ m.v 66 → ¬ m.v 17 ≤ m.v 66 → False := neg_trans

theorem c6713 (m : Model) : m.v 17 ≤ m.v 12 → m.v 12 ≤ m.v 67 → ¬ m.v 17 ≤ m.v 67 → False := neg_trans

theorem c6715 (m : Model) : m.v 17 ≤ m.v 12 → m.v 12 ≤ m.v 69 → ¬ m.v 17 ≤ m.v 69 → False := neg_trans

theorem c6716 (m : Model) : m.v 17 ≤ m.v 12 → m.v 12 ≤ m.v 74 → ¬ m.v 17 ≤ m.v 74 → False := neg_trans

theorem c6718 (m : Model) : m.v 17 ≤ m.v 12 → m.v 12 ≤ m.v 76 → ¬ m.v 17 ≤ m.v 76 → False := neg_trans

theorem c6720 (m : Model) : m.v 17 ≤ m.v 12 → m.v 12 ≤ m.v 131 → ¬ m.v 17 ≤ m.v 131 → False := neg_trans

theorem c6721 (m : Model) : m.v 17 ≤ m.v 12 → m.v 12 ≤ m.v 139 → ¬ m.v 17 ≤ m.v 139 → False := neg_trans

theorem c6722 (m : Model) : m.v 17 ≤ m.v 12 → m.v 12 ≤ m.v 180 → ¬ m.v 17 ≤ m.v 180 → False := neg_trans

theorem c6723 (m : Model) : m.v 17 ≤ m.v 12 → m.v 12 ≤ m.v 188 → ¬ m.v 17 ≤ m.v 188 → False := neg_trans

theorem c6727 (m : Model) : m.v 17 ≤ m.v 13 → m.v 13 ≤ m.v 12 → ¬ m.v 17 ≤ m.v 12 → False := neg_trans

theorem c6728 (m : Model) : m.v 17 ≤ m.v 13 → m.v 13 ≤ m.v 18 → ¬ m.v 17 ≤ m.v 18 → False := neg_trans

theorem c6729 (m : Model) : m.v 17 ≤ m.v 13 → m.v 13 ≤ m.v 19 → ¬ m.v 17 ≤ m.v 19 → False := neg_trans

theorem c6731 (m : Model) : m.v 17 ≤ m.v 13 → m.v 13 ≤ m.v 25 → ¬ m.v 17 ≤ m.v 25 → False := neg_trans

theorem c6732 (m : Model) : m.v 17 ≤ m.v 13 → m.v 13 ≤ m.v 26 → ¬ m.v 17 ≤ m.v 26 → False := neg_trans

theorem c6735 (m : Model) : m.v 17 ≤ m.v 13 → m.v 13 ≤ m.v 34 → ¬ m.v 17 ≤ m.v 34 → False := neg_trans

theorem c6736 (m : Model) : m.v 17 ≤ m.v 13 → m.v 13 ≤ m.v 41 → ¬ m.v 17 ≤ m.v 41 → False := neg_trans

theorem c6737 (m : Model) : m.v 17 ≤ m.v 13 → m.v 13 ≤ m.v 66 → ¬ m.v 17 ≤ m.v 66 → False := neg_trans

theorem c6745 (m : Model) : m.v 17 ≤ m.v 13 → m.v 13 ≤ m.v 132 → ¬ m.v 17 ≤ m.v 132 → False := neg_trans

theorem c6746 (m : Model) : m.v 17 ≤ m.v 13 → m.v 13 ≤ m.v 139 → ¬ m.v 17 ≤ m.v 139 → False := neg_trans

theorem c6747 (m : Model) : m.v 17 ≤ m.v 13 → m.v 13 ≤ m.v 181 → ¬ m.v 17 ≤ m.v 181 → False := neg_trans

theorem c6751 (m : Model) : m.v 17 ≤ m.v 18 → m.v 18 ≤ m.v 11 → ¬ m.v 17 ≤ m.v 11 → False := neg_trans

theorem c6769 (m : Model) : m.v 17 ≤ m.v 18 → m.v 18 ≤ m.v 125 → ¬ m.v 17 ≤ m.v 125 → False := neg_trans

theorem c6778 (m : Model) : m.v 17 ≤ m.v 19 → m.v 19 ≤ m.v 12 → ¬ m.v 17 ≤ m.v 12 → False := neg_trans

theorem c6785 (m : Model) : m.v 17 ≤ m.v 19 → m.v 19 ≤ m.v 33 → ¬ m.v 17 ≤ m.v 33 → False := neg_trans

theorem c6796 (m : Model) : m.v 17 ≤ m.v 19 → m.v 19 ≤ m.v 131 → ¬ m.v 17 ≤ m.v 131 → False := neg_trans

theorem c6812 (m : Model) : m.v 17 ≤ m.v 20 → m.v 20 ≤ m.v 34 → ¬ m.v 17 ≤ m.v 34 → False := neg_trans

theorem c6829 (m : Model) : m.v 17 ≤ m.v 25 → m.v 25 ≤ m.v 11 → ¬ m.v 17 ≤ m.v 11 → False := neg_trans

theorem c6833 (m : Model) : m.v 17 ≤ m.v 25 → m.v 25 ≤ m.v 19 → ¬ m.v 17 ≤ m.v 19 → False := neg_trans

theorem c6864 (m : Model) : m.v 17 ≤ m.v 26 → m.v 26 ≤ m.v 34 → ¬ m.v 17 ≤ m.v 34 → False := neg_trans

theorem c6865 (m : Model) : m.v 17 ≤ m.v 26 → m.v 26 ≤ m.v 41 → ¬ m.v 17 ≤ m.v 41 → False := neg_trans

theorem c6876 (m : Model) : m.v 17 ≤ m.v 26 → m.v 26 ≤ m.v 180 → ¬ m.v 17 ≤ m.v 180 → False := neg_trans

theorem c6897 (m : Model) : m.v 17 ≤ m.v 27 → m.v 27 ≤ m.v 123 → ¬ m.v 17 ≤ m.v 123 → False := neg_trans

theorem c6911 (m : Model) : m.v 17 ≤ m.v 33 → m.v 33 ≤ m.v 19 → ¬ m.v 17 ≤ m.v 19 → False := neg_trans

theorem c6912 (m : Model) : m.v 17 ≤ m.v 33 → m.v 33 ≤ m.v 20 → ¬ m.v 17 ≤ m.v 20 → False := neg_trans

theorem c6913 (m : Model) : m.v 17 ≤ m.v 33 → m.v 33 ≤ m.v 25 → ¬ m.v 17 ≤ m.v 25 → False := neg_trans

theorem c6914 (m : Model) : m.v 17 ≤ m.v 33 → m.v 33 ≤ m.v 26 → ¬ m.v 17 ≤ m.v 26 → False := neg_trans

theorem c6915 (m : Model) : m.v 17 ≤ m.v 33 → m.v 33 ≤ m.v 27 → ¬ m.v 17 ≤ m.v 27 → False := neg_trans

theorem c6917 (m : Model) : m.v 17 ≤ m.v 33 → m.v 33 ≤ m.v 41 → ¬ m.v 17 ≤ m.v 41 → False := neg_trans

theorem c6920 (m : Model) : m.v 17 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 17 ≤ m.v 74 → False := neg_trans

theorem c6927 (m : Model) : m.v 17 ≤ m.v 33 → m.v 33 ≤ m.v 180 → ¬ m.v 17 ≤ m.v 180 → False := neg_trans

theorem c6932 (m : Model) : m.v 17 ≤ m.v 34 → m.v 34 ≤ m.v 11 → ¬ m.v 17 ≤ m.v 11 → False := neg_trans

theorem c6937 (m : Model) : m.v 17 ≤ m.v 34 → m.v 34 ≤ m.v 20 → ¬ m.v 17 ≤ m.v 20 → False := neg_trans

theorem c6942 (m : Model) : m.v 17 ≤ m.v 34 → m.v 34 ≤ m.v 41 → ¬ m.v 17 ≤ m.v 41 → False := neg_trans

theorem c6952 (m : Model) : m.v 17 ≤ m.v 34 → m.v 34 ≤ m.v 180 → ¬ m.v 17 ≤ m.v 180 → False := neg_trans

theorem c6953 (m : Model) : m.v 17 ≤ m.v 34 → m.v 34 ≤ m.v 181 → ¬ m.v 17 ≤ m.v 181 → False := neg_trans

theorem c6959 (m : Model) : m.v 17 ≤ m.v 41 → m.v 41 ≤ m.v 13 → ¬ m.v 17 ≤ m.v 13 → False := neg_trans

theorem c6960 (m : Model) : m.v 17 ≤ m.v 41 → m.v 41 ≤ m.v 18 → ¬ m.v 17 ≤ m.v 18 → False := neg_trans

theorem c6962 (m : Model) : m.v 17 ≤ m.v 41 → m.v 41 ≤ m.v 20 → ¬ m.v 17 ≤ m.v 20 → False := neg_trans

theorem c6963 (m : Model) : m.v 17 ≤ m.v 41 → m.v 41 ≤ m.v 25 → ¬ m.v 17 ≤ m.v 25 → False := neg_trans

theorem c6964 (m : Model) : m.v 17 ≤ m.v 41 → m.v 41 ≤ m.v 26 → ¬ m.v 17 ≤ m.v 26 → False := neg_trans

theorem c6965 (m : Model) : m.v 17 ≤ m.v 41 → m.v 41 ≤ m.v 27 → ¬ m.v 17 ≤ m.v 27 → False := neg_trans

theorem c6968 (m : Model) : m.v 17 ≤ m.v 41 → m.v 41 ≤ m.v 68 → ¬ m.v 17 ≤ m.v 68 → False := neg_trans

theorem c6969 (m : Model) : m.v 17 ≤ m.v 41 → m.v 41 ≤ m.v 69 → ¬ m.v 17 ≤ m.v 69 → False := neg_trans

theorem c6972 (m : Model) : m.v 17 ≤ m.v 41 → m.v 41 ≤ m.v 124 → ¬ m.v 17 ≤ m.v 124 → False := neg_trans

theorem c6973 (m : Model) : m.v 17 ≤ m.v 41 → m.v 41 ≤ m.v 125 → ¬ m.v 17 ≤ m.v 125 → False := neg_trans

theorem c6974 (m : Model) : m.v 17 ≤ m.v 41 → m.v 41 ≤ m.v 131 → ¬ m.v 17 ≤ m.v 131 → False := neg_trans

theorem c6976 (m : Model) : m.v 17 ≤ m.v 41 → m.v 41 ≤ m.v 139 → ¬ m.v 17 ≤ m.v 139 → False := neg_trans

theorem c6977 (m : Model) : m.v 17 ≤ m.v 41 → m.v 41 ≤ m.v 180 → ¬ m.v 17 ≤ m.v 180 → False := neg_trans

theorem c6978 (m : Model) : m.v 17 ≤ m.v 41 → m.v 41 ≤ m.v 181 → ¬ m.v 17 ≤ m.v 181 → False := neg_trans

theorem c7011 (m : Model) : m.v 17 ≤ m.v 67 → m.v 67 ≤ m.v 18 → ¬ m.v 17 ≤ m.v 18 → False := neg_trans

theorem c7024 (m : Model) : m.v 17 ≤ m.v 67 → m.v 67 ≤ m.v 124 → ¬ m.v 17 ≤ m.v 124 → False := neg_trans

theorem c7037 (m : Model) : m.v 17 ≤ m.v 68 → m.v 68 ≤ m.v 19 → ¬ m.v 17 ≤ m.v 19 → False := neg_trans

theorem c7044 (m : Model) : m.v 17 ≤ m.v 68 → m.v 68 ≤ m.v 69 → ¬ m.v 17 ≤ m.v 69 → False := neg_trans

theorem c7046 (m : Model) : m.v 17 ≤ m.v 68 → m.v 68 ≤ m.v 75 → ¬ m.v 17 ≤ m.v 75 → False := neg_trans

theorem c7049 (m : Model) : m.v 17 ≤ m.v 68 → m.v 68 ≤ m.v 124 → ¬ m.v 17 ≤ m.v 124 → False := neg_trans

theorem c7051 (m : Model) : m.v 17 ≤ m.v 68 → m.v 68 ≤ m.v 131 → ¬ m.v 17 ≤ m.v 131 → False := neg_trans

theorem c7052 (m : Model) : m.v 17 ≤ m.v 68 → m.v 68 ≤ m.v 132 → ¬ m.v 17 ≤ m.v 132 → False := neg_trans

theorem c7061 (m : Model) : m.v 17 ≤ m.v 69 → m.v 69 ≤ m.v 18 → ¬ m.v 17 ≤ m.v 18 → False := neg_trans

theorem c7063 (m : Model) : m.v 17 ≤ m.v 69 → m.v 69 ≤ m.v 20 → ¬ m.v 17 ≤ m.v 20 → False := neg_trans

theorem c7067 (m : Model) : m.v 17 ≤ m.v 69 → m.v 69 ≤ m.v 66 → ¬ m.v 17 ≤ m.v 66 → False := neg_trans

theorem c7078 (m : Model) : m.v 17 ≤ m.v 69 → m.v 69 ≤ m.v 139 → ¬ m.v 17 ≤ m.v 139 → False := neg_trans

theorem c7080 (m : Model) : m.v 17 ≤ m.v 69 → m.v 69 ≤ m.v 188 → ¬ m.v 17 ≤ m.v 188 → False := neg_trans

theorem c7087 (m : Model) : m.v 17 ≤ m.v 74 → m.v 74 ≤ m.v 25 → ¬ m.v 17 ≤ m.v 25 → False := neg_trans

theorem c7099 (m : Model) : m.v 17 ≤ m.v 74 → m.v 74 ≤ m.v 124 → ¬ m.v 17 ≤ m.v 124 → False := neg_trans

theorem c7114 (m : Model) : m.v 17 ≤ m.v 75 → m.v 75 ≤ m.v 27 → ¬ m.v 17 ≤ m.v 27 → False := neg_trans

theorem c7124 (m : Model) : m.v 17 ≤ m.v 75 → m.v 75 ≤ m.v 124 → ¬ m.v 17 ≤ m.v 124 → False := neg_trans

theorem c7128 (m : Model) : m.v 17 ≤ m.v 75 → m.v 75 ≤ m.v 180 → ¬ m.v 17 ≤ m.v 180 → False := neg_trans

theorem c7129 (m : Model) : m.v 17 ≤ m.v 75 → m.v 75 ≤ m.v 181 → ¬ m.v 17 ≤ m.v 181 → False := neg_trans

theorem c7130 (m : Model) : m.v 17 ≤ m.v 75 → m.v 75 ≤ m.v 188 → ¬ m.v 17 ≤ m.v 188 → False := neg_trans

theorem c7136 (m : Model) : m.v 17 ≤ m.v 76 → m.v 76 ≤ m.v 20 → ¬ m.v 17 ≤ m.v 20 → False := neg_trans

theorem c7137 (m : Model) : m.v 17 ≤ m.v 76 → m.v 76 ≤ m.v 25 → ¬ m.v 17 ≤ m.v 25 → False := neg_trans

theorem c7139 (m : Model) : m.v 17 ≤ m.v 76 → m.v 76 ≤ m.v 27 → ¬ m.v 17 ≤ m.v 27 → False := neg_trans

theorem c7152 (m : Model) : m.v 17 ≤ m.v 76 → m.v 76 ≤ m.v 139 → ¬ m.v 17 ≤ m.v 139 → False := neg_trans

theorem c7205 (m : Model) : m.v 17 ≤ m.v 124 → m.v 124 ≤ m.v 180 → ¬ m.v 17 ≤ m.v 180 → False := neg_trans

theorem c7238 (m : Model) : m.v 17 ≤ m.v 131 → m.v 131 ≤ m.v 19 → ¬ m.v 17 ≤ m.v 19 → False := neg_trans

theorem c7239 (m : Model) : m.v 17 ≤ m.v 131 → m.v 131 ≤ m.v 20 → ¬ m.v 17 ≤ m.v 20 → False := neg_trans

theorem c7243 (m : Model) : m.v 17 ≤ m.v 131 → m.v 131 ≤ m.v 34 → ¬ m.v 17 ≤ m.v 34 → False := neg_trans

theorem c7245 (m : Model) : m.v 17 ≤ m.v 131 → m.v 131 ≤ m.v 66 → ¬ m.v 17 ≤ m.v 66 → False := neg_trans

theorem c7247 (m : Model) : m.v 17 ≤ m.v 131 → m.v 131 ≤ m.v 68 → ¬ m.v 17 ≤ m.v 68 → False := neg_trans

theorem c7253 (m : Model) : m.v 17 ≤ m.v 131 → m.v 131 ≤ m.v 125 → ¬ m.v 17 ≤ m.v 125 → False := neg_trans

theorem c7254 (m : Model) : m.v 17 ≤ m.v 131 → m.v 131 ≤ m.v 132 → ¬ m.v 17 ≤ m.v 132 → False := neg_trans

theorem c7256 (m : Model) : m.v 17 ≤ m.v 131 → m.v 131 ≤ m.v 180 → ¬ m.v 17 ≤ m.v 180 → False := neg_trans

theorem c7257 (m : Model) : m.v 17 ≤ m.v 131 → m.v 131 ≤ m.v 181 → ¬ m.v 17 ≤ m.v 181 → False := neg_trans

theorem c7261 (m : Model) : m.v 17 ≤ m.v 132 → m.v 132 ≤ m.v 13 → ¬ m.v 17 ≤ m.v 13 → False := neg_trans

theorem c7264 (m : Model) : m.v 17 ≤ m.v 132 → m.v 132 ≤ m.v 20 → ¬ m.v 17 ≤ m.v 20 → False := neg_trans

theorem c7269 (m : Model) : m.v 17 ≤ m.v 132 → m.v 132 ≤ m.v 41 → ¬ m.v 17 ≤ m.v 41 → False := neg_trans

theorem c7270 (m : Model) : m.v 17 ≤ m.v 132 → m.v 132 ≤ m.v 66 → ¬ m.v 17 ≤ m.v 66 → False := neg_trans

theorem c7273 (m : Model) : m.v 17 ≤ m.v 132 → m.v 132 ≤ m.v 69 → ¬ m.v 17 ≤ m.v 69 → False := neg_trans

theorem c7280 (m : Model) : m.v 17 ≤ m.v 132 → m.v 132 ≤ m.v 139 → ¬ m.v 17 ≤ m.v 139 → False := neg_trans

theorem c7281 (m : Model) : m.v 17 ≤ m.v 132 → m.v 132 ≤ m.v 180 → ¬ m.v 17 ≤ m.v 180 → False := neg_trans

theorem c7282 (m : Model) : m.v 17 ≤ m.v 132 → m.v 132 ≤ m.v 181 → ¬ m.v 17 ≤ m.v 181 → False := neg_trans

theorem c7283 (m : Model) : m.v 17 ≤ m.v 132 → m.v 132 ≤ m.v 188 → ¬ m.v 17 ≤ m.v 188 → False := neg_trans

theorem c7285 (m : Model) : m.v 17 ≤ m.v 139 → m.v 139 ≤ m.v 12 → ¬ m.v 17 ≤ m.v 12 → False := neg_trans

theorem c7286 (m : Model) : m.v 17 ≤ m.v 139 → m.v 139 ≤ m.v 13 → ¬ m.v 17 ≤ m.v 13 → False := neg_trans

theorem c7287 (m : Model) : m.v 17 ≤ m.v 139 → m.v 139 ≤ m.v 18 → ¬ m.v 17 ≤ m.v 18 → False := neg_trans

theorem c7289 (m : Model) : m.v 17 ≤ m.v 139 → m.v 139 ≤ m.v 20 → ¬ m.v 17 ≤ m.v 20 → False := neg_trans

theorem c7295 (m : Model) : m.v 17 ≤ m.v 139 → m.v 139 ≤ m.v 66 → ¬ m.v 17 ≤ m.v 66 → False := neg_trans

theorem c7296 (m : Model) : m.v 17 ≤ m.v 139 → m.v 139 ≤ m.v 67 → ¬ m.v 17 ≤ m.v 67 → False := neg_trans

theorem c7306 (m : Model) : m.v 17 ≤ m.v 139 → m.v 139 ≤ m.v 180 → ¬ m.v 17 ≤ m.v 180 → False := neg_trans

theorem c7307 (m : Model) : m.v 17 ≤ m.v 139 → m.v 139 ≤ m.v 181 → ¬ m.v 17 ≤ m.v 181 → False := neg_trans

theorem c7308 (m : Model) : m.v 17 ≤ m.v 139 → m.v 139 ≤ m.v 188 → ¬ m.v 17 ≤ m.v 188 → False := neg_trans

theorem c7310 (m : Model) : m.v 17 ≤ m.v 180 → m.v 180 ≤ m.v 11 → ¬ m.v 17 ≤ m.v 11 → False := neg_trans

theorem c7311 (m : Model) : m.v 17 ≤ m.v 180 → m.v 180 ≤ m.v 12 → ¬ m.v 17 ≤ m.v 12 → False := neg_trans

theorem c7312 (m : Model) : m.v 17 ≤ m.v 180 → m.v 180 ≤ m.v 18 → ¬ m.v 17 ≤ m.v 18 → False := neg_trans

theorem c7315 (m : Model) : m.v 17 ≤ m.v 180 → m.v 180 ≤ m.v 26 → ¬ m.v 17 ≤ m.v 26 → False := neg_trans

theorem c7316 (m : Model) : m.v 17 ≤ m.v 180 → m.v 180 ≤ m.v 27 → ¬ m.v 17 ≤ m.v 27 → False := neg_trans

theorem c7318 (m : Model) : m.v 17 ≤ m.v 180 → m.v 180 ≤ m.v 34 → ¬ m.v 17 ≤ m.v 34 → False := neg_trans

theorem c7319 (m : Model) : m.v 17 ≤ m.v 180 → m.v 180 ≤ m.v 41 → ¬ m.v 17 ≤ m.v 41 → False := neg_trans

theorem c7320 (m : Model) : m.v 17 ≤ m.v 180 → m.v 180 ≤ m.v 66 → ¬ m.v 17 ≤ m.v 66 → False := neg_trans

theorem c7321 (m : Model) : m.v 17 ≤ m.v 180 → m.v 180 ≤ m.v 67 → ¬ m.v 17 ≤ m.v 67 → False := neg_trans

theorem c7325 (m : Model) : m.v 17 ≤ m.v 180 → m.v 180 ≤ m.v 76 → ¬ m.v 17 ≤ m.v 76 → False := neg_trans

theorem c7328 (m : Model) : m.v 17 ≤ m.v 180 → m.v 180 ≤ m.v 125 → ¬ m.v 17 ≤ m.v 125 → False := neg_trans

theorem c7330 (m : Model) : m.v 17 ≤ m.v 180 → m.v 180 ≤ m.v 132 → ¬ m.v 17 ≤ m.v 132 → False := neg_trans

theorem c7331 (m : Model) : m.v 17 ≤ m.v 180 → m.v 180 ≤ m.v 139 → ¬ m.v 17 ≤ m.v 139 → False := neg_trans

theorem c7332 (m : Model) : m.v 17 ≤ m.v 180 → m.v 180 ≤ m.v 181 → ¬ m.v 17 ≤ m.v 181 → False := neg_trans

theorem c7333 (m : Model) : m.v 17 ≤ m.v 180 → m.v 180 ≤ m.v 188 → ¬ m.v 17 ≤ m.v 188 → False := neg_trans

theorem c7335 (m : Model) : m.v 17 ≤ m.v 181 → m.v 181 ≤ m.v 11 → ¬ m.v 17 ≤ m.v 11 → False := neg_trans

theorem c7336 (m : Model) : m.v 17 ≤ m.v 181 → m.v 181 ≤ m.v 13 → ¬ m.v 17 ≤ m.v 13 → False := neg_trans

theorem c7337 (m : Model) : m.v 17 ≤ m.v 181 → m.v 181 ≤ m.v 18 → ¬ m.v 17 ≤ m.v 18 → False := neg_trans

theorem c7338 (m : Model) : m.v 17 ≤ m.v 181 → m.v 181 ≤ m.v 20 → ¬ m.v 17 ≤ m.v 20 → False := neg_trans

theorem c7344 (m : Model) : m.v 17 ≤ m.v 181 → m.v 181 ≤ m.v 41 → ¬ m.v 17 ≤ m.v 41 → False := neg_trans

theorem c7345 (m : Model) : m.v 17 ≤ m.v 181 → m.v 181 ≤ m.v 66 → ¬ m.v 17 ≤ m.v 66 → False := neg_trans

theorem c7346 (m : Model) : m.v 17 ≤ m.v 181 → m.v 181 ≤ m.v 67 → ¬ m.v 17 ≤ m.v 67 → False := neg_trans

theorem c7347 (m : Model) : m.v 17 ≤ m.v 181 → m.v 181 ≤ m.v 69 → ¬ m.v 17 ≤ m.v 69 → False := neg_trans

theorem c7356 (m : Model) : m.v 17 ≤ m.v 181 → m.v 181 ≤ m.v 139 → ¬ m.v 17 ≤ m.v 139 → False := neg_trans

theorem c7358 (m : Model) : m.v 17 ≤ m.v 181 → m.v 181 ≤ m.v 188 → ¬ m.v 17 ≤ m.v 188 → False := neg_trans

theorem c7360 (m : Model) : m.v 17 ≤ m.v 188 → m.v 188 ≤ m.v 12 → ¬ m.v 17 ≤ m.v 12 → False := neg_trans

theorem c7361 (m : Model) : m.v 17 ≤ m.v 188 → m.v 188 ≤ m.v 13 → ¬ m.v 17 ≤ m.v 13 → False := neg_trans

theorem c7370 (m : Model) : m.v 17 ≤ m.v 188 → m.v 188 ≤ m.v 66 → ¬ m.v 17 ≤ m.v 66 → False := neg_trans

theorem c7371 (m : Model) : m.v 17 ≤ m.v 188 → m.v 188 ≤ m.v 68 → ¬ m.v 17 ≤ m.v 68 → False := neg_trans

theorem c7372 (m : Model) : m.v 17 ≤ m.v 188 → m.v 188 ≤ m.v 69 → ¬ m.v 17 ≤ m.v 69 → False := neg_trans

theorem c7395 (m : Model) : m.v 18 ≤ m.v 9 → m.v 9 ≤ m.v 34 → ¬ m.v 18 ≤ m.v 34 → False := neg_trans

theorem c7407 (m : Model) : m.v 18 ≤ m.v 9 → m.v 9 ≤ m.v 131 → ¬ m.v 18 ≤ m.v 131 → False := neg_trans

theorem c7408 (m : Model) : m.v 18 ≤ m.v 9 → m.v 9 ≤ m.v 132 → ¬ m.v 18 ≤ m.v 132 → False := neg_trans

theorem c7410 (m : Model) : m.v 18 ≤ m.v 10 → m.v 10 ≤ m.v 9 → ¬ m.v 18 ≤ m.v 9 → False := neg_trans

theorem c7424 (m : Model) : m.v 18 ≤ m.v 10 → m.v 10 ≤ m.v 67 → ¬ m.v 18 ≤ m.v 67 → False := neg_trans

theorem c7429 (m : Model) : m.v 18 ≤ m.v 10 → m.v 10 ≤ m.v 83 → ¬ m.v 18 ≤ m.v 83 → False := neg_trans

theorem c7438 (m : Model) : m.v 18 ≤ m.v 11 → m.v 11 ≤ m.v 13 → ¬ m.v 18 ≤ m.v 13 → False := neg_trans

theorem c7440 (m : Model) : m.v 18 ≤ m.v 11 → m.v 11 ≤ m.v 19 → ¬ m.v 18 ≤ m.v 19 → False := neg_trans

theorem c7441 (m : Model) : m.v 18 ≤ m.v 11 → m.v 11 ≤ m.v 20 → ¬ m.v 18 ≤ m.v 20 → False := neg_trans

theorem c7444 (m : Model) : m.v 18 ≤ m.v 11 → m.v 11 ≤ m.v 27 → ¬ m.v 18 ≤ m.v 27 → False := neg_trans

theorem c7448 (m : Model) : m.v 18 ≤ m.v 11 → m.v 11 ≤ m.v 66 → ¬ m.v 18 ≤ m.v 66 → False := neg_trans

theorem c7450 (m : Model) : m.v 18 ≤ m.v 11 → m.v 11 ≤ m.v 68 → ¬ m.v 18 ≤ m.v 68 → False := neg_trans

theorem c7456 (m : Model) : m.v 18 ≤ m.v 11 → m.v 11 ≤ m.v 131 → ¬ m.v 18 ≤ m.v 131 → False := neg_trans

theorem c7457 (m : Model) : m.v 18 ≤ m.v 11 → m.v 11 ≤ m.v 132 → ¬ m.v 18 ≤ m.v 132 → False := neg_trans

theorem c7458 (m : Model) : m.v 18 ≤ m.v 11 → m.v 11 ≤ m.v 180 → ¬ m.v 18 ≤ m.v 180 → False := neg_trans

theorem c7464 (m : Model) : m.v 18 ≤ m.v 12 → m.v 12 ≤ m.v 13 → ¬ m.v 18 ≤ m.v 13 → False := neg_trans

theorem c7467 (m : Model) : m.v 18 ≤ m.v 12 → m.v 12 ≤ m.v 20 → ¬ m.v 18 ≤ m.v 20 → False := neg_trans

theorem c7468 (m : Model) : m.v 18 ≤ m.v 12 → m.v 12 ≤ m.v 25 → ¬ m.v 18 ≤ m.v 25 → False := neg_trans

theorem c7474 (m : Model) : m.v 18 ≤ m.v 12 → m.v 12 ≤ m.v 66 → ¬ m.v 18 ≤ m.v 66 → False := neg_trans

theorem c7477 (m : Model) : m.v 18 ≤ m.v 12 → m.v 12 ≤ m.v 69 → ¬ m.v 18 ≤ m.v 69 → False := neg_trans

theorem c7480 (m : Model) : m.v 18 ≤ m.v 12 → m.v 12 ≤ m.v 83 → ¬ m.v 18 ≤ m.v 83 → False := neg_trans

theorem c7491 (m : Model) : m.v 18 ≤ m.v 13 → m.v 13 ≤ m.v 19 → ¬ m.v 18 ≤ m.v 19 → False := neg_trans

theorem c7493 (m : Model) : m.v 18 ≤ m.v 13 → m.v 13 ≤ m.v 25 → ¬ m.v 18 ≤ m.v 25 → False := neg_trans

theorem c7500 (m : Model) : m.v 18 ≤ m.v 13 → m.v 13 ≤ m.v 67 → ¬ m.v 18 ≤ m.v 67 → False := neg_trans

theorem c7503 (m : Model) : m.v 18 ≤ m.v 13 → m.v 13 ≤ m.v 74 → ¬ m.v 18 ≤ m.v 74 → False := neg_trans

theorem c7511 (m : Model) : m.v 18 ≤ m.v 17 → m.v 17 ≤ m.v 9 → ¬ m.v 18 ≤ m.v 9 → False := neg_trans

theorem c7512 (m : Model) : m.v 18 ≤ m.v 17 → m.v 17 ≤ m.v 10 → ¬ m.v 18 ≤ m.v 10 → False := neg_trans

theorem c7514 (m : Model) : m.v 18 ≤ m.v 17 → m.v 17 ≤ m.v 12 → ¬ m.v 18 ≤ m.v 12 → False := neg_trans

theorem c7520 (m : Model) : m.v 18 ≤ m.v 17 → m.v 17 ≤ m.v 27 → ¬ m.v 18 ≤ m.v 27 → False := neg_trans

theorem c7522 (m : Model) : m.v 18 ≤ m.v 17 → m.v 17 ≤ m.v 34 → ¬ m.v 18 ≤ m.v 34 → False := neg_trans

theorem c7523 (m : Model) : m.v 18 ≤ m.v 17 → m.v 17 ≤ m.v 41 → ¬ m.v 18 ≤ m.v 41 → False := neg_trans

theorem c7525 (m : Model) : m.v 18 ≤ m.v 17 → m.v 17 ≤ m.v 67 → ¬ m.v 18 ≤ m.v 67 → False := neg_trans

theorem c7532 (m : Model) : m.v 18 ≤ m.v 17 → m.v 17 ≤ m.v 131 → ¬ m.v 18 ≤ m.v 131 → False := neg_trans

theorem c7533 (m : Model) : m.v 18 ≤ m.v 17 → m.v 17 ≤ m.v 132 → ¬ m.v 18 ≤ m.v 132 → False := neg_trans

theorem c7535 (m : Model) : m.v 18 ≤ m.v 17 → m.v 17 ≤ m.v 180 → ¬ m.v 18 ≤ m.v 180 → False := neg_trans

theorem c7536 (m : Model) : m.v 18 ≤ m.v 17 → m.v 17 ≤ m.v 181 → ¬ m.v 18 ≤ m.v 181 → False := neg_trans

theorem c7540 (m : Model) : m.v 18 ≤ m.v 19 → m.v 19 ≤ m.v 12 → ¬ m.v 18 ≤ m.v 12 → False := neg_trans

theorem c7541 (m : Model) : m.v 18 ≤ m.v 19 → m.v 19 ≤ m.v 13 → ¬ m.v 18 ≤ m.v 13 → False := neg_trans

theorem c7544 (m : Model) : m.v 18 ≤ m.v 19 → m.v 19 ≤ m.v 25 → ¬ m.v 18 ≤ m.v 25 → False := neg_trans

theorem c7545 (m : Model) : m.v 18 ≤ m.v 19 → m.v 19 ≤ m.v 26 → ¬ m.v 18 ≤ m.v 26 → False := neg_trans

theorem c7546 (m : Model) : m.v 18 ≤ m.v 19 → m.v 19 ≤ m.v 27 → ¬ m.v 18 ≤ m.v 27 → False := neg_trans

theorem c7550 (m : Model) : m.v 18 ≤ m.v 19 → m.v 19 ≤ m.v 66 → ¬ m.v 18 ≤ m.v 66 → False := neg_trans

theorem c7553 (m : Model) : m.v 18 ≤ m.v 19 → m.v 19 ≤ m.v 69 → ¬ m.v 18 ≤ m.v 69 → False := neg_trans

theorem c7555 (m : Model) : m.v 18 ≤ m.v 19 → m.v 19 ≤ m.v 123 → ¬ m.v 18 ≤ m.v 123 → False := neg_trans

theorem c7556 (m : Model) : m.v 18 ≤ m.v 19 → m.v 19 ≤ m.v 124 → ¬ m.v 18 ≤ m.v 124 → False := neg_trans

theorem c7566 (m : Model) : m.v 18 ≤ m.v 20 → m.v 20 ≤ m.v 12 → ¬ m.v 18 ≤ m.v 12 → False := neg_trans

theorem c7570 (m : Model) : m.v 18 ≤ m.v 20 → m.v 20 ≤ m.v 25 → ¬ m.v 18 ≤ m.v 25 → False := neg_trans

theorem c7572 (m : Model) : m.v 18 ≤ m.v 20 → m.v 20 ≤ m.v 27 → ¬ m.v 18 ≤ m.v 27 → False := neg_trans

theorem c7573 (m : Model) : m.v 18 ≤ m.v 20 → m.v 20 ≤ m.v 33 → ¬ m.v 18 ≤ m.v 33 → False := neg_trans

theorem c7575 (m : Model) : m.v 18 ≤ m.v 20 → m.v 20 ≤ m.v 41 → ¬ m.v 18 ≤ m.v 41 → False := neg_trans

theorem c7577 (m : Model) : m.v 18 ≤ m.v 20 → m.v 20 ≤ m.v 67 → ¬ m.v 18 ≤ m.v 67 → False := neg_trans

theorem c7580 (m : Model) : m.v 18 ≤ m.v 20 → m.v 20 ≤ m.v 83 → ¬ m.v 18 ≤ m.v 83 → False := neg_trans

theorem c7581 (m : Model) : m.v 18 ≤ m.v 20 → m.v 20 ≤ m.v 123 → ¬ m.v 18 ≤ m.v 123 → False := neg_trans

theorem c7584 (m : Model) : m.v 18 ≤ m.v 20 → m.v 20 ≤ m.v 131 → ¬ m.v 18 ≤ m.v 131 → False := neg_trans

theorem c7589 (m : Model) : m.v 18 ≤ m.v 25 → m.v 25 ≤ m.v 9 → ¬ m.v 18 ≤ m.v 9 → False := neg_trans

theorem c7618 (m : Model) : m.v 18 ≤ m.v 26 → m.v 26 ≤ m.v 12 → ¬ m.v 18 ≤ m.v 12 → False := neg_trans

theorem c7624 (m : Model) : m.v 18 ≤ m.v 26 → m.v 26 ≤ m.v 27 → ¬ m.v 18 ≤ m.v 27 → False := neg_trans

theorem c7629 (m : Model) : m.v 18 ≤ m.v 26 → m.v 26 ≤ m.v 68 → ¬ m.v 18 ≤ m.v 68 → False := neg_trans

theorem c7634 (m : Model) : m.v 18 ≤ m.v 26 → m.v 26 ≤ m.v 125 → ¬ m.v 18 ≤ m.v 125 → False := neg_trans

theorem c7641 (m : Model) : m.v 18 ≤ m.v 27 → m.v 27 ≤ m.v 10 → ¬ m.v 18 ≤ m.v 10 → False := neg_trans

theorem c7644 (m : Model) : m.v 18 ≤ m.v 27 → m.v 27 ≤ m.v 13 → ¬ m.v 18 ≤ m.v 13 → False := neg_trans

theorem c7646 (m : Model) : m.v 18 ≤ m.v 27 → m.v 27 ≤ m.v 19 → ¬ m.v 18 ≤ m.v 19 → False := neg_trans

theorem c7647 (m : Model) : m.v 18 ≤ m.v 27 → m.v 27 ≤ m.v 20 → ¬ m.v 18 ≤ m.v 20 → False := neg_trans

theorem c7648 (m : Model) : m.v 18 ≤ m.v 27 → m.v 27 ≤ m.v 25 → ¬ m.v 18 ≤ m.v 25 → False := neg_trans

theorem c7650 (m : Model) : m.v 18 ≤ m.v 27 → m.v 27 ≤ m.v 33 → ¬ m.v 18 ≤ m.v 33 → False := neg_trans

theorem c7651 (m : Model) : m.v 18 ≤ m.v 27 → m.v 27 ≤ m.v 34 → ¬ m.v 18 ≤ m.v 34 → False := neg_trans

theorem c7654 (m : Model) : m.v 18 ≤ m.v 27 → m.v 27 ≤ m.v 69 → ¬ m.v 18 ≤ m.v 69 → False := neg_trans

theorem c7657 (m : Model) : m.v 18 ≤ m.v 27 → m.v 27 ≤ m.v 123 → ¬ m.v 18 ≤ m.v 123 → False := neg_trans

theorem c7660 (m : Model) : m.v 18 ≤ m.v 27 → m.v 27 ≤ m.v 132 → ¬ m.v 18 ≤ m.v 132 → False := neg_trans

theorem c7661 (m : Model) : m.v 18 ≤ m.v 27 → m.v 27 ≤ m.v 139 → ¬ m.v 18 ≤ m.v 139 → False := neg_trans

theorem c7673 (m : Model) : m.v 18 ≤ m.v 33 → m.v 33 ≤ m.v 25 → ¬ m.v 18 ≤ m.v 25 → False := neg_trans

theorem c7675 (m : Model) : m.v 18 ≤ m.v 33 → m.v 33 ≤ m.v 27 → ¬ m.v 18 ≤ m.v 27 → False := neg_trans

theorem c7678 (m : Model) : m.v 18 ≤ m.v 33 → m.v 33 ≤ m.v 67 → ¬ m.v 18 ≤ m.v 67 → False := neg_trans

theorem c7680 (m : Model) : m.v 18 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 18 ≤ m.v 74 → False := neg_trans

theorem c7681 (m : Model) : m.v 18 ≤ m.v 33 → m.v 33 ≤ m.v 82 → ¬ m.v 18 ≤ m.v 82 → False := neg_trans

theorem c7682 (m : Model) : m.v 18 ≤ m.v 33 → m.v 33 ≤ m.v 83 → ¬ m.v 18 ≤ m.v 83 → False := neg_trans

theorem c7683 (m : Model) : m.v 18 ≤ m.v 33 → m.v 33 ≤ m.v 123 → ¬ m.v 18 ≤ m.v 123 → False := neg_trans

theorem c7688 (m : Model) : m.v 18 ≤ m.v 33 → m.v 33 ≤ m.v 180 → ¬ m.v 18 ≤ m.v 180 → False := neg_trans

theorem c7695 (m : Model) : m.v 18 ≤ m.v 34 → m.v 34 ≤ m.v 13 → ¬ m.v 18 ≤ m.v 13 → False := neg_trans

theorem c7703 (m : Model) : m.v 18 ≤ m.v 34 → m.v 34 ≤ m.v 41 → ¬ m.v 18 ≤ m.v 41 → False := neg_trans

theorem c7704 (m : Model) : m.v 18 ≤ m.v 34 → m.v 34 ≤ m.v 67 → ¬ m.v 18 ≤ m.v 67 → False := neg_trans

theorem c7708 (m : Model) : m.v 18 ≤ m.v 34 → m.v 34 ≤ m.v 83 → ¬ m.v 18 ≤ m.v 83 → False := neg_trans

theorem c7715 (m : Model) : m.v 18 ≤ m.v 34 → m.v 34 ≤ m.v 181 → ¬ m.v 18 ≤ m.v 181 → False := neg_trans

theorem c7721 (m : Model) : m.v 18 ≤ m.v 41 → m.v 41 ≤ m.v 13 → ¬ m.v 18 ≤ m.v 13 → False := neg_trans

theorem c7742 (m : Model) : m.v 18 ≤ m.v 66 → m.v 66 ≤ m.v 9 → ¬ m.v 18 ≤ m.v 9 → False := neg_trans

theorem c7745 (m : Model) : m.v 18 ≤ m.v 66 → m.v 66 ≤ m.v 12 → ¬ m.v 18 ≤ m.v 12 → False := neg_trans

theorem c7746 (m : Model) : m.v 18 ≤ m.v 66 → m.v 66 ≤ m.v 13 → ¬ m.v 18 ≤ m.v 13 → False := neg_trans

theorem c7747 (m : Model) : m.v 18 ≤ m.v 66 → m.v 66 ≤ m.v 17 → ¬ m.v 18 ≤ m.v 17 → False := neg_trans

theorem c7748 (m : Model) : m.v 18 ≤ m.v 66 → m.v 66 ≤ m.v 19 → ¬ m.v 18 ≤ m.v 19 → False := neg_trans

theorem c7749 (m : Model) : m.v 18 ≤ m.v 66 → m.v 66 ≤ m.v 20 → ¬ m.v 18 ≤ m.v 20 → False := neg_trans

theorem c7750 (m : Model) : m.v 18 ≤ m.v 66 → m.v 66 ≤ m.v 25 → ¬ m.v 18 ≤ m.v 25 → False := neg_trans

theorem c7751 (m : Model) : m.v 18 ≤ m.v 66 → m.v 66 ≤ m.v 26 → ¬ m.v 18 ≤ m.v 26 → False := neg_trans

theorem c7752 (m : Model) : m.v 18 ≤ m.v 66 → m.v 66 ≤ m.v 27 → ¬ m.v 18 ≤ m.v 27 → False := neg_trans

theorem c7753 (m : Model) : m.v 18 ≤ m.v 66 → m.v 66 ≤ m.v 67 → ¬ m.v 18 ≤ m.v 67 → False := neg_trans

theorem c7757 (m : Model) : m.v 18 ≤ m.v 66 → m.v 66 ≤ m.v 82 → ¬ m.v 18 ≤ m.v 82 → False := neg_trans

theorem c7758 (m : Model) : m.v 18 ≤ m.v 66 → m.v 66 ≤ m.v 83 → ¬ m.v 18 ≤ m.v 83 → False := neg_trans

theorem c7764 (m : Model) : m.v 18 ≤ m.v 66 → m.v 66 ≤ m.v 139 → ¬ m.v 18 ≤ m.v 139 → False := neg_trans

theorem c7765 (m : Model) : m.v 18 ≤ m.v 66 → m.v 66 ≤ m.v 180 → ¬ m.v 18 ≤ m.v 180 → False := neg_trans

theorem c7766 (m : Model) : m.v 18 ≤ m.v 66 → m.v 66 ≤ m.v 181 → ¬ m.v 18 ≤ m.v 181 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
