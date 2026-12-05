import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c7796 (m : Model) : m.v 18 ≤ m.v 68 → m.v 68 ≤ m.v 12 → ¬ m.v 18 ≤ m.v 12 → False := neg_trans

theorem c7798 (m : Model) : m.v 18 ≤ m.v 68 → m.v 68 ≤ m.v 17 → ¬ m.v 18 ≤ m.v 17 → False := neg_trans

theorem c7799 (m : Model) : m.v 18 ≤ m.v 68 → m.v 68 ≤ m.v 19 → ¬ m.v 18 ≤ m.v 19 → False := neg_trans

theorem c7801 (m : Model) : m.v 18 ≤ m.v 68 → m.v 68 ≤ m.v 26 → ¬ m.v 18 ≤ m.v 26 → False := neg_trans

theorem c7808 (m : Model) : m.v 18 ≤ m.v 68 → m.v 68 ≤ m.v 82 → ¬ m.v 18 ≤ m.v 82 → False := neg_trans

theorem c7813 (m : Model) : m.v 18 ≤ m.v 68 → m.v 68 ≤ m.v 131 → ¬ m.v 18 ≤ m.v 131 → False := neg_trans

theorem c7816 (m : Model) : m.v 18 ≤ m.v 68 → m.v 68 ≤ m.v 180 → ¬ m.v 18 ≤ m.v 180 → False := neg_trans

theorem c7825 (m : Model) : m.v 18 ≤ m.v 69 → m.v 69 ≤ m.v 20 → ¬ m.v 18 ≤ m.v 20 → False := neg_trans

theorem c7826 (m : Model) : m.v 18 ≤ m.v 69 → m.v 69 ≤ m.v 27 → ¬ m.v 18 ≤ m.v 27 → False := neg_trans

theorem c7828 (m : Model) : m.v 18 ≤ m.v 69 → m.v 69 ≤ m.v 41 → ¬ m.v 18 ≤ m.v 41 → False := neg_trans

theorem c7833 (m : Model) : m.v 18 ≤ m.v 69 → m.v 69 ≤ m.v 82 → ¬ m.v 18 ≤ m.v 82 → False := neg_trans

theorem c7834 (m : Model) : m.v 18 ≤ m.v 69 → m.v 69 ≤ m.v 83 → ¬ m.v 18 ≤ m.v 83 → False := neg_trans

theorem c7839 (m : Model) : m.v 18 ≤ m.v 69 → m.v 69 ≤ m.v 132 → ¬ m.v 18 ≤ m.v 132 → False := neg_trans

theorem c7852 (m : Model) : m.v 18 ≤ m.v 74 → m.v 74 ≤ m.v 33 → ¬ m.v 18 ≤ m.v 33 → False := neg_trans

theorem c7860 (m : Model) : m.v 18 ≤ m.v 74 → m.v 74 ≤ m.v 123 → ¬ m.v 18 ≤ m.v 123 → False := neg_trans

theorem c7874 (m : Model) : m.v 18 ≤ m.v 82 → m.v 82 ≤ m.v 25 → ¬ m.v 18 ≤ m.v 25 → False := neg_trans

theorem c7875 (m : Model) : m.v 18 ≤ m.v 82 → m.v 82 ≤ m.v 26 → ¬ m.v 18 ≤ m.v 26 → False := neg_trans

theorem c7876 (m : Model) : m.v 18 ≤ m.v 82 → m.v 82 ≤ m.v 33 → ¬ m.v 18 ≤ m.v 33 → False := neg_trans

theorem c7882 (m : Model) : m.v 18 ≤ m.v 82 → m.v 82 ≤ m.v 69 → ¬ m.v 18 ≤ m.v 69 → False := neg_trans

theorem c7887 (m : Model) : m.v 18 ≤ m.v 82 → m.v 82 ≤ m.v 131 → ¬ m.v 18 ≤ m.v 131 → False := neg_trans

theorem c7890 (m : Model) : m.v 18 ≤ m.v 82 → m.v 82 ≤ m.v 180 → ¬ m.v 18 ≤ m.v 180 → False := neg_trans

theorem c7898 (m : Model) : m.v 18 ≤ m.v 83 → m.v 83 ≤ m.v 20 → ¬ m.v 18 ≤ m.v 20 → False := neg_trans

theorem c7899 (m : Model) : m.v 18 ≤ m.v 83 → m.v 83 ≤ m.v 25 → ¬ m.v 18 ≤ m.v 25 → False := neg_trans

theorem c7902 (m : Model) : m.v 18 ≤ m.v 83 → m.v 83 ≤ m.v 34 → ¬ m.v 18 ≤ m.v 34 → False := neg_trans

theorem c7913 (m : Model) : m.v 18 ≤ m.v 83 → m.v 83 ≤ m.v 132 → ¬ m.v 18 ≤ m.v 132 → False := neg_trans

theorem c7914 (m : Model) : m.v 18 ≤ m.v 83 → m.v 83 ≤ m.v 139 → ¬ m.v 18 ≤ m.v 139 → False := neg_trans

theorem c7916 (m : Model) : m.v 18 ≤ m.v 83 → m.v 83 ≤ m.v 181 → ¬ m.v 18 ≤ m.v 181 → False := neg_trans

theorem c7948 (m : Model) : m.v 18 ≤ m.v 124 → m.v 124 ≤ m.v 19 → ¬ m.v 18 ≤ m.v 19 → False := neg_trans

theorem c7949 (m : Model) : m.v 18 ≤ m.v 124 → m.v 124 ≤ m.v 20 → ¬ m.v 18 ≤ m.v 20 → False := neg_trans

theorem c7950 (m : Model) : m.v 18 ≤ m.v 124 → m.v 124 ≤ m.v 25 → ¬ m.v 18 ≤ m.v 25 → False := neg_trans

theorem c7951 (m : Model) : m.v 18 ≤ m.v 124 → m.v 124 ≤ m.v 26 → ¬ m.v 18 ≤ m.v 26 → False := neg_trans

theorem c7952 (m : Model) : m.v 18 ≤ m.v 124 → m.v 124 ≤ m.v 27 → ¬ m.v 18 ≤ m.v 27 → False := neg_trans

theorem c7956 (m : Model) : m.v 18 ≤ m.v 124 → m.v 124 ≤ m.v 67 → ¬ m.v 18 ≤ m.v 67 → False := neg_trans

theorem c7957 (m : Model) : m.v 18 ≤ m.v 124 → m.v 124 ≤ m.v 68 → ¬ m.v 18 ≤ m.v 68 → False := neg_trans

theorem c7958 (m : Model) : m.v 18 ≤ m.v 124 → m.v 124 ≤ m.v 69 → ¬ m.v 18 ≤ m.v 69 → False := neg_trans

theorem c7960 (m : Model) : m.v 18 ≤ m.v 124 → m.v 124 ≤ m.v 82 → ¬ m.v 18 ≤ m.v 82 → False := neg_trans

theorem c7962 (m : Model) : m.v 18 ≤ m.v 124 → m.v 124 ≤ m.v 125 → ¬ m.v 18 ≤ m.v 125 → False := neg_trans

theorem c7971 (m : Model) : m.v 18 ≤ m.v 125 → m.v 125 ≤ m.v 13 → ¬ m.v 18 ≤ m.v 13 → False := neg_trans

theorem c7972 (m : Model) : m.v 18 ≤ m.v 125 → m.v 125 ≤ m.v 17 → ¬ m.v 18 ≤ m.v 17 → False := neg_trans

theorem c7973 (m : Model) : m.v 18 ≤ m.v 125 → m.v 125 ≤ m.v 19 → ¬ m.v 18 ≤ m.v 19 → False := neg_trans

theorem c7974 (m : Model) : m.v 18 ≤ m.v 125 → m.v 125 ≤ m.v 20 → ¬ m.v 18 ≤ m.v 20 → False := neg_trans

theorem c7975 (m : Model) : m.v 18 ≤ m.v 125 → m.v 125 ≤ m.v 25 → ¬ m.v 18 ≤ m.v 25 → False := neg_trans

theorem c7976 (m : Model) : m.v 18 ≤ m.v 125 → m.v 125 ≤ m.v 26 → ¬ m.v 18 ≤ m.v 26 → False := neg_trans

theorem c7977 (m : Model) : m.v 18 ≤ m.v 125 → m.v 125 ≤ m.v 27 → ¬ m.v 18 ≤ m.v 27 → False := neg_trans

theorem c7981 (m : Model) : m.v 18 ≤ m.v 125 → m.v 125 ≤ m.v 67 → ¬ m.v 18 ≤ m.v 67 → False := neg_trans

theorem c7982 (m : Model) : m.v 18 ≤ m.v 125 → m.v 125 ≤ m.v 68 → ¬ m.v 18 ≤ m.v 68 → False := neg_trans

theorem c7983 (m : Model) : m.v 18 ≤ m.v 125 → m.v 125 ≤ m.v 69 → ¬ m.v 18 ≤ m.v 69 → False := neg_trans

theorem c7984 (m : Model) : m.v 18 ≤ m.v 125 → m.v 125 ≤ m.v 74 → ¬ m.v 18 ≤ m.v 74 → False := neg_trans

theorem c7985 (m : Model) : m.v 18 ≤ m.v 125 → m.v 125 ≤ m.v 83 → ¬ m.v 18 ≤ m.v 83 → False := neg_trans

theorem c7989 (m : Model) : m.v 18 ≤ m.v 125 → m.v 125 ≤ m.v 132 → ¬ m.v 18 ≤ m.v 132 → False := neg_trans

theorem c8008 (m : Model) : m.v 18 ≤ m.v 131 → m.v 131 ≤ m.v 69 → ¬ m.v 18 ≤ m.v 69 → False := neg_trans

theorem c8042 (m : Model) : m.v 18 ≤ m.v 132 → m.v 132 ≤ m.v 139 → ¬ m.v 18 ≤ m.v 139 → False := neg_trans

theorem c8051 (m : Model) : m.v 18 ≤ m.v 139 → m.v 139 ≤ m.v 20 → ¬ m.v 18 ≤ m.v 20 → False := neg_trans

theorem c8058 (m : Model) : m.v 18 ≤ m.v 139 → m.v 139 ≤ m.v 67 → ¬ m.v 18 ≤ m.v 67 → False := neg_trans

theorem c8072 (m : Model) : m.v 18 ≤ m.v 180 → m.v 180 ≤ m.v 11 → ¬ m.v 18 ≤ m.v 11 → False := neg_trans

theorem c8075 (m : Model) : m.v 18 ≤ m.v 180 → m.v 180 ≤ m.v 19 → ¬ m.v 18 ≤ m.v 19 → False := neg_trans

theorem c8078 (m : Model) : m.v 18 ≤ m.v 180 → m.v 180 ≤ m.v 27 → ¬ m.v 18 ≤ m.v 27 → False := neg_trans

theorem c8079 (m : Model) : m.v 18 ≤ m.v 180 → m.v 180 ≤ m.v 33 → ¬ m.v 18 ≤ m.v 33 → False := neg_trans

theorem c8080 (m : Model) : m.v 18 ≤ m.v 180 → m.v 180 ≤ m.v 34 → ¬ m.v 18 ≤ m.v 34 → False := neg_trans

theorem c8081 (m : Model) : m.v 18 ≤ m.v 180 → m.v 180 ≤ m.v 41 → ¬ m.v 18 ≤ m.v 41 → False := neg_trans

theorem c8083 (m : Model) : m.v 18 ≤ m.v 180 → m.v 180 ≤ m.v 67 → ¬ m.v 18 ≤ m.v 67 → False := neg_trans

theorem c8087 (m : Model) : m.v 18 ≤ m.v 180 → m.v 180 ≤ m.v 83 → ¬ m.v 18 ≤ m.v 83 → False := neg_trans

theorem c8092 (m : Model) : m.v 18 ≤ m.v 180 → m.v 180 ≤ m.v 132 → ¬ m.v 18 ≤ m.v 132 → False := neg_trans

theorem c8094 (m : Model) : m.v 18 ≤ m.v 180 → m.v 180 ≤ m.v 181 → ¬ m.v 18 ≤ m.v 181 → False := neg_trans

theorem c8095 (m : Model) : m.v 18 ≤ m.v 180 → m.v 180 ≤ m.v 237 → ¬ m.v 18 ≤ m.v 237 → False := neg_trans

theorem c8098 (m : Model) : m.v 18 ≤ m.v 181 → m.v 181 ≤ m.v 13 → ¬ m.v 18 ≤ m.v 13 → False := neg_trans

theorem c8100 (m : Model) : m.v 18 ≤ m.v 181 → m.v 181 ≤ m.v 20 → ¬ m.v 18 ≤ m.v 20 → False := neg_trans

theorem c8106 (m : Model) : m.v 18 ≤ m.v 181 → m.v 181 ≤ m.v 41 → ¬ m.v 18 ≤ m.v 41 → False := neg_trans

theorem c8107 (m : Model) : m.v 18 ≤ m.v 181 → m.v 181 ≤ m.v 66 → ¬ m.v 18 ≤ m.v 66 → False := neg_trans

theorem c8108 (m : Model) : m.v 18 ≤ m.v 181 → m.v 181 ≤ m.v 67 → ¬ m.v 18 ≤ m.v 67 → False := neg_trans

theorem c8118 (m : Model) : m.v 18 ≤ m.v 181 → m.v 181 ≤ m.v 139 → ¬ m.v 18 ≤ m.v 139 → False := neg_trans

theorem c8132 (m : Model) : m.v 18 ≤ m.v 237 → m.v 237 ≤ m.v 67 → ¬ m.v 18 ≤ m.v 67 → False := neg_trans

theorem c8154 (m : Model) : m.v 19 ≤ m.v 9 → m.v 9 ≤ m.v 26 → ¬ m.v 19 ≤ m.v 26 → False := neg_trans

theorem c8158 (m : Model) : m.v 19 ≤ m.v 9 → m.v 9 ≤ m.v 41 → ¬ m.v 19 ≤ m.v 41 → False := neg_trans

theorem c8171 (m : Model) : m.v 19 ≤ m.v 9 → m.v 9 ≤ m.v 139 → ¬ m.v 19 ≤ m.v 139 → False := neg_trans

theorem c8172 (m : Model) : m.v 19 ≤ m.v 10 → m.v 10 ≤ m.v 9 → ¬ m.v 19 ≤ m.v 9 → False := neg_trans

theorem c8175 (m : Model) : m.v 19 ≤ m.v 10 → m.v 10 ≤ m.v 13 → ¬ m.v 19 ≤ m.v 13 → False := neg_trans

theorem c8184 (m : Model) : m.v 19 ≤ m.v 10 → m.v 10 ≤ m.v 41 → ¬ m.v 19 ≤ m.v 41 → False := neg_trans

theorem c8203 (m : Model) : m.v 19 ≤ m.v 11 → m.v 11 ≤ m.v 20 → ¬ m.v 19 ≤ m.v 20 → False := neg_trans

theorem c8209 (m : Model) : m.v 19 ≤ m.v 11 → m.v 11 ≤ m.v 41 → ¬ m.v 19 ≤ m.v 41 → False := neg_trans

theorem c8213 (m : Model) : m.v 19 ≤ m.v 11 → m.v 11 ≤ m.v 69 → ¬ m.v 19 ≤ m.v 69 → False := neg_trans

theorem c8219 (m : Model) : m.v 19 ≤ m.v 11 → m.v 11 ≤ m.v 132 → ¬ m.v 19 ≤ m.v 132 → False := neg_trans

theorem c8223 (m : Model) : m.v 19 ≤ m.v 12 → m.v 12 ≤ m.v 10 → ¬ m.v 19 ≤ m.v 10 → False := neg_trans

theorem c8224 (m : Model) : m.v 19 ≤ m.v 12 → m.v 12 ≤ m.v 11 → ¬ m.v 19 ≤ m.v 11 → False := neg_trans

theorem c8225 (m : Model) : m.v 19 ≤ m.v 12 → m.v 12 ≤ m.v 13 → ¬ m.v 19 ≤ m.v 13 → False := neg_trans

theorem c8226 (m : Model) : m.v 19 ≤ m.v 12 → m.v 12 ≤ m.v 17 → ¬ m.v 19 ≤ m.v 17 → False := neg_trans

theorem c8227 (m : Model) : m.v 19 ≤ m.v 12 → m.v 12 ≤ m.v 18 → ¬ m.v 19 ≤ m.v 18 → False := neg_trans

theorem c8228 (m : Model) : m.v 19 ≤ m.v 12 → m.v 12 ≤ m.v 20 → ¬ m.v 19 ≤ m.v 20 → False := neg_trans

theorem c8229 (m : Model) : m.v 19 ≤ m.v 12 → m.v 12 ≤ m.v 25 → ¬ m.v 19 ≤ m.v 25 → False := neg_trans

theorem c8231 (m : Model) : m.v 19 ≤ m.v 12 → m.v 12 ≤ m.v 27 → ¬ m.v 19 ≤ m.v 27 → False := neg_trans

theorem c8233 (m : Model) : m.v 19 ≤ m.v 12 → m.v 12 ≤ m.v 34 → ¬ m.v 19 ≤ m.v 34 → False := neg_trans

theorem c8235 (m : Model) : m.v 19 ≤ m.v 12 → m.v 12 ≤ m.v 66 → ¬ m.v 19 ≤ m.v 66 → False := neg_trans

theorem c8236 (m : Model) : m.v 19 ≤ m.v 12 → m.v 12 ≤ m.v 67 → ¬ m.v 19 ≤ m.v 67 → False := neg_trans

theorem c8238 (m : Model) : m.v 19 ≤ m.v 12 → m.v 12 ≤ m.v 69 → ¬ m.v 19 ≤ m.v 69 → False := neg_trans

theorem c8242 (m : Model) : m.v 19 ≤ m.v 12 → m.v 12 ≤ m.v 124 → ¬ m.v 19 ≤ m.v 124 → False := neg_trans

theorem c8243 (m : Model) : m.v 19 ≤ m.v 12 → m.v 12 ≤ m.v 131 → ¬ m.v 19 ≤ m.v 131 → False := neg_trans

theorem c8244 (m : Model) : m.v 19 ≤ m.v 12 → m.v 12 ≤ m.v 139 → ¬ m.v 19 ≤ m.v 139 → False := neg_trans

theorem c8245 (m : Model) : m.v 19 ≤ m.v 12 → m.v 12 ≤ m.v 180 → ¬ m.v 19 ≤ m.v 180 → False := neg_trans

theorem c8252 (m : Model) : m.v 19 ≤ m.v 13 → m.v 13 ≤ m.v 17 → ¬ m.v 19 ≤ m.v 17 → False := neg_trans

theorem c8253 (m : Model) : m.v 19 ≤ m.v 13 → m.v 13 ≤ m.v 18 → ¬ m.v 19 ≤ m.v 18 → False := neg_trans

theorem c8255 (m : Model) : m.v 19 ≤ m.v 13 → m.v 13 ≤ m.v 25 → ¬ m.v 19 ≤ m.v 25 → False := neg_trans

theorem c8256 (m : Model) : m.v 19 ≤ m.v 13 → m.v 13 ≤ m.v 26 → ¬ m.v 19 ≤ m.v 26 → False := neg_trans

theorem c8261 (m : Model) : m.v 19 ≤ m.v 13 → m.v 13 ≤ m.v 66 → ¬ m.v 19 ≤ m.v 66 → False := neg_trans

theorem c8262 (m : Model) : m.v 19 ≤ m.v 13 → m.v 13 ≤ m.v 67 → ¬ m.v 19 ≤ m.v 67 → False := neg_trans

theorem c8264 (m : Model) : m.v 19 ≤ m.v 13 → m.v 13 ≤ m.v 69 → ¬ m.v 19 ≤ m.v 69 → False := neg_trans

theorem c8265 (m : Model) : m.v 19 ≤ m.v 13 → m.v 13 ≤ m.v 75 → ¬ m.v 19 ≤ m.v 75 → False := neg_trans

theorem c8269 (m : Model) : m.v 19 ≤ m.v 13 → m.v 13 ≤ m.v 132 → ¬ m.v 19 ≤ m.v 132 → False := neg_trans

theorem c8273 (m : Model) : m.v 19 ≤ m.v 17 → m.v 17 ≤ m.v 9 → ¬ m.v 19 ≤ m.v 9 → False := neg_trans

theorem c8274 (m : Model) : m.v 19 ≤ m.v 17 → m.v 17 ≤ m.v 10 → ¬ m.v 19 ≤ m.v 10 → False := neg_trans

theorem c8279 (m : Model) : m.v 19 ≤ m.v 17 → m.v 17 ≤ m.v 20 → ¬ m.v 19 ≤ m.v 20 → False := neg_trans

theorem c8285 (m : Model) : m.v 19 ≤ m.v 17 → m.v 17 ≤ m.v 41 → ¬ m.v 19 ≤ m.v 41 → False := neg_trans

theorem c8288 (m : Model) : m.v 19 ≤ m.v 17 → m.v 17 ≤ m.v 68 → ¬ m.v 19 ≤ m.v 68 → False := neg_trans

theorem c8296 (m : Model) : m.v 19 ≤ m.v 17 → m.v 17 ≤ m.v 139 → ¬ m.v 19 ≤ m.v 139 → False := neg_trans

theorem c8297 (m : Model) : m.v 19 ≤ m.v 17 → m.v 17 ≤ m.v 180 → ¬ m.v 19 ≤ m.v 180 → False := neg_trans

theorem c8305 (m : Model) : m.v 19 ≤ m.v 18 → m.v 18 ≤ m.v 20 → ¬ m.v 19 ≤ m.v 20 → False := neg_trans

theorem c8307 (m : Model) : m.v 19 ≤ m.v 18 → m.v 18 ≤ m.v 26 → ¬ m.v 19 ≤ m.v 26 → False := neg_trans

theorem c8308 (m : Model) : m.v 19 ≤ m.v 18 → m.v 18 ≤ m.v 27 → ¬ m.v 19 ≤ m.v 27 → False := neg_trans

theorem c8310 (m : Model) : m.v 19 ≤ m.v 18 → m.v 18 ≤ m.v 34 → ¬ m.v 19 ≤ m.v 34 → False := neg_trans

theorem c8311 (m : Model) : m.v 19 ≤ m.v 18 → m.v 18 ≤ m.v 41 → ¬ m.v 19 ≤ m.v 41 → False := neg_trans

theorem c8314 (m : Model) : m.v 19 ≤ m.v 18 → m.v 18 ≤ m.v 68 → ¬ m.v 19 ≤ m.v 68 → False := neg_trans

theorem c8315 (m : Model) : m.v 19 ≤ m.v 18 → m.v 18 ≤ m.v 69 → ¬ m.v 19 ≤ m.v 69 → False := neg_trans

theorem c8318 (m : Model) : m.v 19 ≤ m.v 18 → m.v 18 ≤ m.v 124 → ¬ m.v 19 ≤ m.v 124 → False := neg_trans

theorem c8319 (m : Model) : m.v 19 ≤ m.v 18 → m.v 18 ≤ m.v 125 → ¬ m.v 19 ≤ m.v 125 → False := neg_trans

theorem c8322 (m : Model) : m.v 19 ≤ m.v 18 → m.v 18 ≤ m.v 139 → ¬ m.v 19 ≤ m.v 139 → False := neg_trans

theorem c8323 (m : Model) : m.v 19 ≤ m.v 18 → m.v 18 ≤ m.v 180 → ¬ m.v 19 ≤ m.v 180 → False := neg_trans

theorem c8326 (m : Model) : m.v 19 ≤ m.v 20 → m.v 20 ≤ m.v 10 → ¬ m.v 19 ≤ m.v 10 → False := neg_trans

theorem c8328 (m : Model) : m.v 19 ≤ m.v 20 → m.v 20 ≤ m.v 12 → ¬ m.v 19 ≤ m.v 12 → False := neg_trans

theorem c8329 (m : Model) : m.v 19 ≤ m.v 20 → m.v 20 ≤ m.v 13 → ¬ m.v 19 ≤ m.v 13 → False := neg_trans

theorem c8332 (m : Model) : m.v 19 ≤ m.v 20 → m.v 20 ≤ m.v 25 → ¬ m.v 19 ≤ m.v 25 → False := neg_trans

theorem c8333 (m : Model) : m.v 19 ≤ m.v 20 → m.v 20 ≤ m.v 26 → ¬ m.v 19 ≤ m.v 26 → False := neg_trans

theorem c8334 (m : Model) : m.v 19 ≤ m.v 20 → m.v 20 ≤ m.v 27 → ¬ m.v 19 ≤ m.v 27 → False := neg_trans

theorem c8335 (m : Model) : m.v 19 ≤ m.v 20 → m.v 20 ≤ m.v 33 → ¬ m.v 19 ≤ m.v 33 → False := neg_trans

theorem c8336 (m : Model) : m.v 19 ≤ m.v 20 → m.v 20 ≤ m.v 34 → ¬ m.v 19 ≤ m.v 34 → False := neg_trans

theorem c8340 (m : Model) : m.v 19 ≤ m.v 20 → m.v 20 ≤ m.v 68 → ¬ m.v 19 ≤ m.v 68 → False := neg_trans

theorem c8342 (m : Model) : m.v 19 ≤ m.v 20 → m.v 20 ≤ m.v 90 → ¬ m.v 19 ≤ m.v 90 → False := neg_trans

theorem c8343 (m : Model) : m.v 19 ≤ m.v 20 → m.v 20 ≤ m.v 123 → ¬ m.v 19 ≤ m.v 123 → False := neg_trans

theorem c8344 (m : Model) : m.v 19 ≤ m.v 20 → m.v 20 ≤ m.v 124 → ¬ m.v 19 ≤ m.v 124 → False := neg_trans

theorem c8346 (m : Model) : m.v 19 ≤ m.v 20 → m.v 20 ≤ m.v 131 → ¬ m.v 19 ≤ m.v 131 → False := neg_trans

theorem c8347 (m : Model) : m.v 19 ≤ m.v 20 → m.v 20 ≤ m.v 132 → ¬ m.v 19 ≤ m.v 132 → False := neg_trans

theorem c8357 (m : Model) : m.v 19 ≤ m.v 25 → m.v 25 ≤ m.v 18 → ¬ m.v 19 ≤ m.v 18 → False := neg_trans

theorem c8358 (m : Model) : m.v 19 ≤ m.v 25 → m.v 25 ≤ m.v 20 → ¬ m.v 19 ≤ m.v 20 → False := neg_trans

theorem c8365 (m : Model) : m.v 19 ≤ m.v 25 → m.v 25 ≤ m.v 67 → ¬ m.v 19 ≤ m.v 67 → False := neg_trans

theorem c8368 (m : Model) : m.v 19 ≤ m.v 25 → m.v 25 ≤ m.v 123 → ¬ m.v 19 ≤ m.v 123 → False := neg_trans

theorem c8370 (m : Model) : m.v 19 ≤ m.v 25 → m.v 25 ≤ m.v 125 → ¬ m.v 19 ≤ m.v 125 → False := neg_trans

theorem c8372 (m : Model) : m.v 19 ≤ m.v 25 → m.v 25 ≤ m.v 132 → ¬ m.v 19 ≤ m.v 132 → False := neg_trans

theorem c8376 (m : Model) : m.v 19 ≤ m.v 26 → m.v 26 ≤ m.v 9 → ¬ m.v 19 ≤ m.v 9 → False := neg_trans

theorem c8382 (m : Model) : m.v 19 ≤ m.v 26 → m.v 26 ≤ m.v 18 → ¬ m.v 19 ≤ m.v 18 → False := neg_trans

theorem c8385 (m : Model) : m.v 19 ≤ m.v 26 → m.v 26 ≤ m.v 27 → ¬ m.v 19 ≤ m.v 27 → False := neg_trans

theorem c8390 (m : Model) : m.v 19 ≤ m.v 26 → m.v 26 ≤ m.v 68 → ¬ m.v 19 ≤ m.v 68 → False := neg_trans

theorem c8402 (m : Model) : m.v 19 ≤ m.v 27 → m.v 27 ≤ m.v 9 → ¬ m.v 19 ≤ m.v 9 → False := neg_trans

theorem c8407 (m : Model) : m.v 19 ≤ m.v 27 → m.v 27 ≤ m.v 17 → ¬ m.v 19 ≤ m.v 17 → False := neg_trans

theorem c8408 (m : Model) : m.v 19 ≤ m.v 27 → m.v 27 ≤ m.v 18 → ¬ m.v 19 ≤ m.v 18 → False := neg_trans

theorem c8412 (m : Model) : m.v 19 ≤ m.v 27 → m.v 27 ≤ m.v 33 → ¬ m.v 19 ≤ m.v 33 → False := neg_trans

theorem c8413 (m : Model) : m.v 19 ≤ m.v 27 → m.v 27 ≤ m.v 34 → ¬ m.v 19 ≤ m.v 34 → False := neg_trans

theorem c8415 (m : Model) : m.v 19 ≤ m.v 27 → m.v 27 ≤ m.v 66 → ¬ m.v 19 ≤ m.v 66 → False := neg_trans

theorem c8416 (m : Model) : m.v 19 ≤ m.v 27 → m.v 27 ≤ m.v 69 → ¬ m.v 19 ≤ m.v 69 → False := neg_trans

theorem c8422 (m : Model) : m.v 19 ≤ m.v 27 → m.v 27 ≤ m.v 132 → ¬ m.v 19 ≤ m.v 132 → False := neg_trans

theorem c8437 (m : Model) : m.v 19 ≤ m.v 33 → m.v 33 ≤ m.v 27 → ¬ m.v 19 ≤ m.v 27 → False := neg_trans

theorem c8441 (m : Model) : m.v 19 ≤ m.v 33 → m.v 33 ≤ m.v 68 → ¬ m.v 19 ≤ m.v 68 → False := neg_trans

theorem c8444 (m : Model) : m.v 19 ≤ m.v 33 → m.v 33 ≤ m.v 90 → ¬ m.v 19 ≤ m.v 90 → False := neg_trans

theorem c8450 (m : Model) : m.v 19 ≤ m.v 33 → m.v 33 ≤ m.v 180 → ¬ m.v 19 ≤ m.v 180 → False := neg_trans

theorem c8455 (m : Model) : m.v 19 ≤ m.v 34 → m.v 34 ≤ m.v 11 → ¬ m.v 19 ≤ m.v 11 → False := neg_trans

theorem c8457 (m : Model) : m.v 19 ≤ m.v 34 → m.v 34 ≤ m.v 13 → ¬ m.v 19 ≤ m.v 13 → False := neg_trans

theorem c8463 (m : Model) : m.v 19 ≤ m.v 34 → m.v 34 ≤ m.v 27 → ¬ m.v 19 ≤ m.v 27 → False := neg_trans

theorem c8465 (m : Model) : m.v 19 ≤ m.v 34 → m.v 34 ≤ m.v 41 → ¬ m.v 19 ≤ m.v 41 → False := neg_trans

theorem c8466 (m : Model) : m.v 19 ≤ m.v 34 → m.v 34 ≤ m.v 67 → ¬ m.v 19 ≤ m.v 67 → False := neg_trans

theorem c8467 (m : Model) : m.v 19 ≤ m.v 34 → m.v 34 ≤ m.v 69 → ¬ m.v 19 ≤ m.v 69 → False := neg_trans

theorem c8475 (m : Model) : m.v 19 ≤ m.v 34 → m.v 34 ≤ m.v 180 → ¬ m.v 19 ≤ m.v 180 → False := neg_trans

theorem c8491 (m : Model) : m.v 19 ≤ m.v 41 → m.v 41 ≤ m.v 68 → ¬ m.v 19 ≤ m.v 68 → False := neg_trans

theorem c8501 (m : Model) : m.v 19 ≤ m.v 41 → m.v 41 ≤ m.v 180 → ¬ m.v 19 ≤ m.v 180 → False := neg_trans

theorem c8504 (m : Model) : m.v 19 ≤ m.v 66 → m.v 66 ≤ m.v 9 → ¬ m.v 19 ≤ m.v 9 → False := neg_trans

theorem c8508 (m : Model) : m.v 19 ≤ m.v 66 → m.v 66 ≤ m.v 13 → ¬ m.v 19 ≤ m.v 13 → False := neg_trans

theorem c8509 (m : Model) : m.v 19 ≤ m.v 66 → m.v 66 ≤ m.v 17 → ¬ m.v 19 ≤ m.v 17 → False := neg_trans

theorem c8510 (m : Model) : m.v 19 ≤ m.v 66 → m.v 66 ≤ m.v 18 → ¬ m.v 19 ≤ m.v 18 → False := neg_trans

theorem c8511 (m : Model) : m.v 19 ≤ m.v 66 → m.v 66 ≤ m.v 20 → ¬ m.v 19 ≤ m.v 20 → False := neg_trans

theorem c8512 (m : Model) : m.v 19 ≤ m.v 66 → m.v 66 ≤ m.v 25 → ¬ m.v 19 ≤ m.v 25 → False := neg_trans

theorem c8514 (m : Model) : m.v 19 ≤ m.v 66 → m.v 66 ≤ m.v 27 → ¬ m.v 19 ≤ m.v 27 → False := neg_trans

theorem c8516 (m : Model) : m.v 19 ≤ m.v 66 → m.v 66 ≤ m.v 68 → ¬ m.v 19 ≤ m.v 68 → False := neg_trans

theorem c8520 (m : Model) : m.v 19 ≤ m.v 66 → m.v 66 ≤ m.v 90 → ¬ m.v 19 ≤ m.v 90 → False := neg_trans

theorem c8526 (m : Model) : m.v 19 ≤ m.v 66 → m.v 66 ≤ m.v 139 → ¬ m.v 19 ≤ m.v 139 → False := neg_trans

theorem c8527 (m : Model) : m.v 19 ≤ m.v 66 → m.v 66 ≤ m.v 180 → ¬ m.v 19 ≤ m.v 180 → False := neg_trans

theorem c8536 (m : Model) : m.v 19 ≤ m.v 67 → m.v 67 ≤ m.v 20 → ¬ m.v 19 ≤ m.v 20 → False := neg_trans

theorem c8537 (m : Model) : m.v 19 ≤ m.v 67 → m.v 67 ≤ m.v 25 → ¬ m.v 19 ≤ m.v 25 → False := neg_trans

theorem c8538 (m : Model) : m.v 19 ≤ m.v 67 → m.v 67 ≤ m.v 33 → ¬ m.v 19 ≤ m.v 33 → False := neg_trans

theorem c8539 (m : Model) : m.v 19 ≤ m.v 67 → m.v 67 ≤ m.v 34 → ¬ m.v 19 ≤ m.v 34 → False := neg_trans

theorem c8540 (m : Model) : m.v 19 ≤ m.v 67 → m.v 67 ≤ m.v 66 → ¬ m.v 19 ≤ m.v 66 → False := neg_trans

theorem c8541 (m : Model) : m.v 19 ≤ m.v 67 → m.v 67 ≤ m.v 68 → ¬ m.v 19 ≤ m.v 68 → False := neg_trans

theorem c8542 (m : Model) : m.v 19 ≤ m.v 67 → m.v 67 ≤ m.v 69 → ¬ m.v 19 ≤ m.v 69 → False := neg_trans

theorem c8545 (m : Model) : m.v 19 ≤ m.v 67 → m.v 67 ≤ m.v 90 → ¬ m.v 19 ≤ m.v 90 → False := neg_trans

theorem c8548 (m : Model) : m.v 19 ≤ m.v 67 → m.v 67 ≤ m.v 125 → ¬ m.v 19 ≤ m.v 125 → False := neg_trans

theorem c8552 (m : Model) : m.v 19 ≤ m.v 67 → m.v 67 ≤ m.v 180 → ¬ m.v 19 ≤ m.v 180 → False := neg_trans

theorem c8562 (m : Model) : m.v 19 ≤ m.v 68 → m.v 68 ≤ m.v 26 → ¬ m.v 19 ≤ m.v 26 → False := neg_trans

theorem c8586 (m : Model) : m.v 19 ≤ m.v 69 → m.v 69 ≤ m.v 18 → ¬ m.v 19 ≤ m.v 18 → False := neg_trans

theorem c8587 (m : Model) : m.v 19 ≤ m.v 69 → m.v 69 ≤ m.v 20 → ¬ m.v 19 ≤ m.v 20 → False := neg_trans

theorem c8588 (m : Model) : m.v 19 ≤ m.v 69 → m.v 69 ≤ m.v 27 → ¬ m.v 19 ≤ m.v 27 → False := neg_trans

theorem c8590 (m : Model) : m.v 19 ≤ m.v 69 → m.v 69 ≤ m.v 41 → ¬ m.v 19 ≤ m.v 41 → False := neg_trans

theorem c8592 (m : Model) : m.v 19 ≤ m.v 69 → m.v 69 ≤ m.v 67 → ¬ m.v 19 ≤ m.v 67 → False := neg_trans

theorem c8595 (m : Model) : m.v 19 ≤ m.v 69 → m.v 69 ≤ m.v 82 → ¬ m.v 19 ≤ m.v 82 → False := neg_trans

theorem c8600 (m : Model) : m.v 19 ≤ m.v 69 → m.v 69 ≤ m.v 131 → ¬ m.v 19 ≤ m.v 131 → False := neg_trans

theorem c8602 (m : Model) : m.v 19 ≤ m.v 69 → m.v 69 ≤ m.v 139 → ¬ m.v 19 ≤ m.v 139 → False := neg_trans

theorem c8612 (m : Model) : m.v 19 ≤ m.v 75 → m.v 75 ≤ m.v 26 → ¬ m.v 19 ≤ m.v 26 → False := neg_trans

theorem c8623 (m : Model) : m.v 19 ≤ m.v 75 → m.v 75 ≤ m.v 124 → ¬ m.v 19 ≤ m.v 124 → False := neg_trans

theorem c8635 (m : Model) : m.v 19 ≤ m.v 82 → m.v 82 ≤ m.v 18 → ¬ m.v 19 ≤ m.v 18 → False := neg_trans

theorem c8636 (m : Model) : m.v 19 ≤ m.v 82 → m.v 82 ≤ m.v 25 → ¬ m.v 19 ≤ m.v 25 → False := neg_trans

theorem c8637 (m : Model) : m.v 19 ≤ m.v 82 → m.v 82 ≤ m.v 26 → ¬ m.v 19 ≤ m.v 26 → False := neg_trans

theorem c8638 (m : Model) : m.v 19 ≤ m.v 82 → m.v 82 ≤ m.v 33 → ¬ m.v 19 ≤ m.v 33 → False := neg_trans

theorem c8644 (m : Model) : m.v 19 ≤ m.v 82 → m.v 82 ≤ m.v 69 → ¬ m.v 19 ≤ m.v 69 → False := neg_trans

theorem c8649 (m : Model) : m.v 19 ≤ m.v 82 → m.v 82 ≤ m.v 131 → ¬ m.v 19 ≤ m.v 131 → False := neg_trans

theorem c8651 (m : Model) : m.v 19 ≤ m.v 82 → m.v 82 ≤ m.v 139 → ¬ m.v 19 ≤ m.v 139 → False := neg_trans

theorem c8664 (m : Model) : m.v 19 ≤ m.v 90 → m.v 90 ≤ m.v 34 → ¬ m.v 19 ≤ m.v 34 → False := neg_trans

theorem c8665 (m : Model) : m.v 19 ≤ m.v 90 → m.v 90 ≤ m.v 41 → ¬ m.v 19 ≤ m.v 41 → False := neg_trans

theorem c8666 (m : Model) : m.v 19 ≤ m.v 90 → m.v 90 ≤ m.v 66 → ¬ m.v 19 ≤ m.v 66 → False := neg_trans

theorem c8674 (m : Model) : m.v 19 ≤ m.v 90 → m.v 90 ≤ m.v 131 → ¬ m.v 19 ≤ m.v 131 → False := neg_trans

theorem c8676 (m : Model) : m.v 19 ≤ m.v 90 → m.v 90 ≤ m.v 139 → ¬ m.v 19 ≤ m.v 139 → False := neg_trans

theorem c8686 (m : Model) : m.v 19 ≤ m.v 123 → m.v 123 ≤ m.v 25 → ¬ m.v 19 ≤ m.v 25 → False := neg_trans

theorem c8693 (m : Model) : m.v 19 ≤ m.v 123 → m.v 123 ≤ m.v 68 → ¬ m.v 19 ≤ m.v 68 → False := neg_trans

theorem c8696 (m : Model) : m.v 19 ≤ m.v 123 → m.v 123 ≤ m.v 82 → ¬ m.v 19 ≤ m.v 82 → False := neg_trans

theorem c8697 (m : Model) : m.v 19 ≤ m.v 123 → m.v 123 ≤ m.v 124 → ¬ m.v 19 ≤ m.v 124 → False := neg_trans

theorem c8698 (m : Model) : m.v 19 ≤ m.v 123 → m.v 123 ≤ m.v 125 → ¬ m.v 19 ≤ m.v 125 → False := neg_trans

theorem c8705 (m : Model) : m.v 19 ≤ m.v 124 → m.v 124 ≤ m.v 9 → ¬ m.v 19 ≤ m.v 9 → False := neg_trans

theorem c8709 (m : Model) : m.v 19 ≤ m.v 124 → m.v 124 ≤ m.v 18 → ¬ m.v 19 ≤ m.v 18 → False := neg_trans

theorem c8735 (m : Model) : m.v 19 ≤ m.v 125 → m.v 125 ≤ m.v 18 → ¬ m.v 19 ≤ m.v 18 → False := neg_trans

theorem c8737 (m : Model) : m.v 19 ≤ m.v 125 → m.v 125 ≤ m.v 25 → ¬ m.v 19 ≤ m.v 25 → False := neg_trans

theorem c8739 (m : Model) : m.v 19 ≤ m.v 125 → m.v 125 ≤ m.v 27 → ¬ m.v 19 ≤ m.v 27 → False := neg_trans

theorem c8743 (m : Model) : m.v 19 ≤ m.v 125 → m.v 125 ≤ m.v 67 → ¬ m.v 19 ≤ m.v 67 → False := neg_trans

theorem c8744 (m : Model) : m.v 19 ≤ m.v 125 → m.v 125 ≤ m.v 68 → ¬ m.v 19 ≤ m.v 68 → False := neg_trans

theorem c8745 (m : Model) : m.v 19 ≤ m.v 125 → m.v 125 ≤ m.v 69 → ¬ m.v 19 ≤ m.v 69 → False := neg_trans

theorem c8746 (m : Model) : m.v 19 ≤ m.v 125 → m.v 125 ≤ m.v 75 → ¬ m.v 19 ≤ m.v 75 → False := neg_trans

theorem c8751 (m : Model) : m.v 19 ≤ m.v 125 → m.v 125 ≤ m.v 132 → ¬ m.v 19 ≤ m.v 132 → False := neg_trans

theorem c8752 (m : Model) : m.v 19 ≤ m.v 125 → m.v 125 ≤ m.v 139 → ¬ m.v 19 ≤ m.v 139 → False := neg_trans

theorem c8755 (m : Model) : m.v 19 ≤ m.v 125 → m.v 125 ≤ m.v 237 → ¬ m.v 19 ≤ m.v 237 → False := neg_trans

theorem c8770 (m : Model) : m.v 19 ≤ m.v 131 → m.v 131 ≤ m.v 69 → ¬ m.v 19 ≤ m.v 69 → False := neg_trans

theorem c8776 (m : Model) : m.v 19 ≤ m.v 131 → m.v 131 ≤ m.v 125 → ¬ m.v 19 ≤ m.v 125 → False := neg_trans

theorem c8778 (m : Model) : m.v 19 ≤ m.v 131 → m.v 131 ≤ m.v 139 → ¬ m.v 19 ≤ m.v 139 → False := neg_trans

theorem c8788 (m : Model) : m.v 19 ≤ m.v 132 → m.v 132 ≤ m.v 25 → ¬ m.v 19 ≤ m.v 25 → False := neg_trans

theorem c8789 (m : Model) : m.v 19 ≤ m.v 132 → m.v 132 ≤ m.v 27 → ¬ m.v 19 ≤ m.v 27 → False := neg_trans

theorem c8791 (m : Model) : m.v 19 ≤ m.v 132 → m.v 132 ≤ m.v 34 → ¬ m.v 19 ≤ m.v 34 → False := neg_trans

theorem c8795 (m : Model) : m.v 19 ≤ m.v 132 → m.v 132 ≤ m.v 68 → ¬ m.v 19 ≤ m.v 68 → False := neg_trans

theorem c8796 (m : Model) : m.v 19 ≤ m.v 132 → m.v 132 ≤ m.v 69 → ¬ m.v 19 ≤ m.v 69 → False := neg_trans

theorem c8797 (m : Model) : m.v 19 ≤ m.v 132 → m.v 132 ≤ m.v 82 → ¬ m.v 19 ≤ m.v 82 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
