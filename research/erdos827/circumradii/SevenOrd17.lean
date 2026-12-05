import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c11839 (m : Model) : m.v 27 ≤ m.v 139 → m.v 139 ≤ m.v 41 → ¬ m.v 27 ≤ m.v 41 → False := neg_trans

theorem c11840 (m : Model) : m.v 27 ≤ m.v 139 → m.v 139 ≤ m.v 66 → ¬ m.v 27 ≤ m.v 66 → False := neg_trans

theorem c11852 (m : Model) : m.v 27 ≤ m.v 139 → m.v 139 ≤ m.v 188 → ¬ m.v 27 ≤ m.v 188 → False := neg_trans

theorem c11859 (m : Model) : m.v 27 ≤ m.v 180 → m.v 180 ≤ m.v 19 → ¬ m.v 27 ≤ m.v 19 → False := neg_trans

theorem c11860 (m : Model) : m.v 27 ≤ m.v 180 → m.v 180 ≤ m.v 25 → ¬ m.v 27 ≤ m.v 25 → False := neg_trans

theorem c11861 (m : Model) : m.v 27 ≤ m.v 180 → m.v 180 ≤ m.v 26 → ¬ m.v 27 ≤ m.v 26 → False := neg_trans

theorem c11868 (m : Model) : m.v 27 ≤ m.v 180 → m.v 180 ≤ m.v 76 → ¬ m.v 27 ≤ m.v 76 → False := neg_trans

theorem c11869 (m : Model) : m.v 27 ≤ m.v 180 → m.v 180 ≤ m.v 83 → ¬ m.v 27 ≤ m.v 83 → False := neg_trans

theorem c11873 (m : Model) : m.v 27 ≤ m.v 180 → m.v 180 ≤ m.v 125 → ¬ m.v 27 ≤ m.v 125 → False := neg_trans

theorem c11874 (m : Model) : m.v 27 ≤ m.v 180 → m.v 180 ≤ m.v 132 → ¬ m.v 27 ≤ m.v 132 → False := neg_trans

theorem c11876 (m : Model) : m.v 27 ≤ m.v 180 → m.v 180 ≤ m.v 181 → ¬ m.v 27 ≤ m.v 181 → False := neg_trans

theorem c11877 (m : Model) : m.v 27 ≤ m.v 180 → m.v 180 ≤ m.v 188 → ¬ m.v 27 ≤ m.v 188 → False := neg_trans

theorem c11890 (m : Model) : m.v 27 ≤ m.v 181 → m.v 181 ≤ m.v 66 → ¬ m.v 27 ≤ m.v 66 → False := neg_trans

theorem c11896 (m : Model) : m.v 27 ≤ m.v 181 → m.v 181 ≤ m.v 90 → ¬ m.v 27 ≤ m.v 90 → False := neg_trans

theorem c11911 (m : Model) : m.v 27 ≤ m.v 188 → m.v 188 ≤ m.v 25 → ¬ m.v 27 ≤ m.v 25 → False := neg_trans

theorem c11916 (m : Model) : m.v 27 ≤ m.v 188 → m.v 188 ≤ m.v 66 → ¬ m.v 27 ≤ m.v 66 → False := neg_trans

theorem c11918 (m : Model) : m.v 27 ≤ m.v 188 → m.v 188 ≤ m.v 74 → ¬ m.v 27 ≤ m.v 74 → False := neg_trans

theorem c11923 (m : Model) : m.v 27 ≤ m.v 188 → m.v 188 ≤ m.v 123 → ¬ m.v 27 ≤ m.v 123 → False := neg_trans

theorem c11930 (m : Model) : m.v 27 ≤ m.v 188 → m.v 188 ≤ m.v 237 → ¬ m.v 27 ≤ m.v 237 → False := neg_trans

theorem c11943 (m : Model) : m.v 27 ≤ m.v 237 → m.v 237 ≤ m.v 74 → ¬ m.v 27 ≤ m.v 74 → False := neg_trans

theorem c11973 (m : Model) : m.v 33 ≤ m.v 9 → m.v 9 ≤ m.v 82 → ¬ m.v 33 ≤ m.v 82 → False := neg_trans

theorem c11978 (m : Model) : m.v 33 ≤ m.v 9 → m.v 9 ≤ m.v 131 → ¬ m.v 33 ≤ m.v 131 → False := neg_trans

theorem c11983 (m : Model) : m.v 33 ≤ m.v 10 → m.v 10 ≤ m.v 12 → ¬ m.v 33 ≤ m.v 12 → False := neg_trans

theorem c11987 (m : Model) : m.v 33 ≤ m.v 10 → m.v 10 ≤ m.v 19 → ¬ m.v 33 ≤ m.v 19 → False := neg_trans

theorem c11998 (m : Model) : m.v 33 ≤ m.v 10 → m.v 10 ≤ m.v 82 → ¬ m.v 33 ≤ m.v 82 → False := neg_trans

theorem c12003 (m : Model) : m.v 33 ≤ m.v 10 → m.v 10 ≤ m.v 180 → ¬ m.v 33 ≤ m.v 180 → False := neg_trans

theorem c12026 (m : Model) : m.v 33 ≤ m.v 11 → m.v 11 ≤ m.v 123 → ¬ m.v 33 ≤ m.v 123 → False := neg_trans

theorem c12027 (m : Model) : m.v 33 ≤ m.v 11 → m.v 11 ≤ m.v 131 → ¬ m.v 33 ≤ m.v 131 → False := neg_trans

theorem c12028 (m : Model) : m.v 33 ≤ m.v 11 → m.v 11 ≤ m.v 132 → ¬ m.v 33 ≤ m.v 132 → False := neg_trans

theorem c12029 (m : Model) : m.v 33 ≤ m.v 11 → m.v 11 ≤ m.v 180 → ¬ m.v 33 ≤ m.v 180 → False := neg_trans

theorem c12032 (m : Model) : m.v 33 ≤ m.v 12 → m.v 12 ≤ m.v 9 → ¬ m.v 33 ≤ m.v 9 → False := neg_trans

theorem c12033 (m : Model) : m.v 33 ≤ m.v 12 → m.v 12 ≤ m.v 10 → ¬ m.v 33 ≤ m.v 10 → False := neg_trans

theorem c12035 (m : Model) : m.v 33 ≤ m.v 12 → m.v 12 ≤ m.v 13 → ¬ m.v 33 ≤ m.v 13 → False := neg_trans

theorem c12037 (m : Model) : m.v 33 ≤ m.v 12 → m.v 12 ≤ m.v 18 → ¬ m.v 33 ≤ m.v 18 → False := neg_trans

theorem c12040 (m : Model) : m.v 33 ≤ m.v 12 → m.v 12 ≤ m.v 25 → ¬ m.v 33 ≤ m.v 25 → False := neg_trans

theorem c12042 (m : Model) : m.v 33 ≤ m.v 12 → m.v 12 ≤ m.v 27 → ¬ m.v 33 ≤ m.v 27 → False := neg_trans

theorem c12044 (m : Model) : m.v 33 ≤ m.v 12 → m.v 12 ≤ m.v 41 → ¬ m.v 33 ≤ m.v 41 → False := neg_trans

theorem c12052 (m : Model) : m.v 33 ≤ m.v 12 → m.v 12 ≤ m.v 124 → ¬ m.v 33 ≤ m.v 124 → False := neg_trans

theorem c12053 (m : Model) : m.v 33 ≤ m.v 12 → m.v 12 ≤ m.v 131 → ¬ m.v 33 ≤ m.v 131 → False := neg_trans

theorem c12055 (m : Model) : m.v 33 ≤ m.v 12 → m.v 12 ≤ m.v 180 → ¬ m.v 33 ≤ m.v 180 → False := neg_trans

theorem c12064 (m : Model) : m.v 33 ≤ m.v 13 → m.v 13 ≤ m.v 19 → ¬ m.v 33 ≤ m.v 19 → False := neg_trans

theorem c12066 (m : Model) : m.v 33 ≤ m.v 13 → m.v 13 ≤ m.v 25 → ¬ m.v 33 ≤ m.v 25 → False := neg_trans

theorem c12067 (m : Model) : m.v 33 ≤ m.v 13 → m.v 13 ≤ m.v 26 → ¬ m.v 33 ≤ m.v 26 → False := neg_trans

theorem c12075 (m : Model) : m.v 33 ≤ m.v 13 → m.v 13 ≤ m.v 82 → ¬ m.v 33 ≤ m.v 82 → False := neg_trans

theorem c12078 (m : Model) : m.v 33 ≤ m.v 13 → m.v 13 ≤ m.v 132 → ¬ m.v 33 ≤ m.v 132 → False := neg_trans

theorem c12085 (m : Model) : m.v 33 ≤ m.v 17 → m.v 17 ≤ m.v 11 → ¬ m.v 33 ≤ m.v 11 → False := neg_trans

theorem c12086 (m : Model) : m.v 33 ≤ m.v 17 → m.v 17 ≤ m.v 12 → ¬ m.v 33 ≤ m.v 12 → False := neg_trans

theorem c12089 (m : Model) : m.v 33 ≤ m.v 17 → m.v 17 ≤ m.v 19 → ¬ m.v 33 ≤ m.v 19 → False := neg_trans

theorem c12102 (m : Model) : m.v 33 ≤ m.v 17 → m.v 17 ≤ m.v 131 → ¬ m.v 33 ≤ m.v 131 → False := neg_trans

theorem c12105 (m : Model) : m.v 33 ≤ m.v 17 → m.v 17 ≤ m.v 180 → ¬ m.v 33 ≤ m.v 180 → False := neg_trans

theorem c12124 (m : Model) : m.v 33 ≤ m.v 18 → m.v 18 ≤ m.v 82 → ¬ m.v 33 ≤ m.v 82 → False := neg_trans

theorem c12125 (m : Model) : m.v 33 ≤ m.v 18 → m.v 18 ≤ m.v 83 → ¬ m.v 33 ≤ m.v 83 → False := neg_trans

theorem c12131 (m : Model) : m.v 33 ≤ m.v 18 → m.v 18 ≤ m.v 180 → ¬ m.v 33 ≤ m.v 180 → False := neg_trans

theorem c12139 (m : Model) : m.v 33 ≤ m.v 19 → m.v 19 ≤ m.v 17 → ¬ m.v 33 ≤ m.v 17 → False := neg_trans

theorem c12141 (m : Model) : m.v 33 ≤ m.v 19 → m.v 19 ≤ m.v 20 → ¬ m.v 33 ≤ m.v 20 → False := neg_trans

theorem c12142 (m : Model) : m.v 33 ≤ m.v 19 → m.v 19 ≤ m.v 25 → ¬ m.v 33 ≤ m.v 25 → False := neg_trans

theorem c12145 (m : Model) : m.v 33 ≤ m.v 19 → m.v 19 ≤ m.v 34 → ¬ m.v 33 ≤ m.v 34 → False := neg_trans

theorem c12150 (m : Model) : m.v 33 ≤ m.v 19 → m.v 19 ≤ m.v 82 → ¬ m.v 33 ≤ m.v 82 → False := neg_trans

theorem c12152 (m : Model) : m.v 33 ≤ m.v 19 → m.v 19 ≤ m.v 123 → ¬ m.v 33 ≤ m.v 123 → False := neg_trans

theorem c12155 (m : Model) : m.v 33 ≤ m.v 19 → m.v 19 ≤ m.v 132 → ¬ m.v 33 ≤ m.v 132 → False := neg_trans

theorem c12157 (m : Model) : m.v 33 ≤ m.v 19 → m.v 19 ≤ m.v 180 → ¬ m.v 33 ≤ m.v 180 → False := neg_trans

theorem c12163 (m : Model) : m.v 33 ≤ m.v 20 → m.v 20 ≤ m.v 12 → ¬ m.v 33 ≤ m.v 12 → False := neg_trans

theorem c12164 (m : Model) : m.v 33 ≤ m.v 20 → m.v 20 ≤ m.v 13 → ¬ m.v 33 ≤ m.v 13 → False := neg_trans

theorem c12168 (m : Model) : m.v 33 ≤ m.v 20 → m.v 20 ≤ m.v 25 → ¬ m.v 33 ≤ m.v 25 → False := neg_trans

theorem c12169 (m : Model) : m.v 33 ≤ m.v 20 → m.v 20 ≤ m.v 26 → ¬ m.v 33 ≤ m.v 26 → False := neg_trans

theorem c12176 (m : Model) : m.v 33 ≤ m.v 20 → m.v 20 ≤ m.v 90 → ¬ m.v 33 ≤ m.v 90 → False := neg_trans

theorem c12177 (m : Model) : m.v 33 ≤ m.v 20 → m.v 20 ≤ m.v 123 → ¬ m.v 33 ≤ m.v 123 → False := neg_trans

theorem c12178 (m : Model) : m.v 33 ≤ m.v 20 → m.v 20 ≤ m.v 124 → ¬ m.v 33 ≤ m.v 124 → False := neg_trans

theorem c12179 (m : Model) : m.v 33 ≤ m.v 20 → m.v 20 ≤ m.v 131 → ¬ m.v 33 ≤ m.v 131 → False := neg_trans

theorem c12185 (m : Model) : m.v 33 ≤ m.v 25 → m.v 25 ≤ m.v 9 → ¬ m.v 33 ≤ m.v 9 → False := neg_trans

theorem c12187 (m : Model) : m.v 33 ≤ m.v 25 → m.v 25 ≤ m.v 11 → ¬ m.v 33 ≤ m.v 11 → False := neg_trans

theorem c12191 (m : Model) : m.v 33 ≤ m.v 25 → m.v 25 ≤ m.v 18 → ¬ m.v 33 ≤ m.v 18 → False := neg_trans

theorem c12192 (m : Model) : m.v 33 ≤ m.v 25 → m.v 25 ≤ m.v 19 → ¬ m.v 33 ≤ m.v 19 → False := neg_trans

theorem c12196 (m : Model) : m.v 33 ≤ m.v 25 → m.v 25 ≤ m.v 34 → ¬ m.v 33 ≤ m.v 34 → False := neg_trans

theorem c12201 (m : Model) : m.v 33 ≤ m.v 25 → m.v 25 ≤ m.v 82 → ¬ m.v 33 ≤ m.v 82 → False := neg_trans

theorem c12202 (m : Model) : m.v 33 ≤ m.v 25 → m.v 25 ≤ m.v 83 → ¬ m.v 33 ≤ m.v 83 → False := neg_trans

theorem c12205 (m : Model) : m.v 33 ≤ m.v 25 → m.v 25 ≤ m.v 131 → ¬ m.v 33 ≤ m.v 131 → False := neg_trans

theorem c12221 (m : Model) : m.v 33 ≤ m.v 26 → m.v 26 ≤ m.v 27 → ¬ m.v 33 ≤ m.v 27 → False := neg_trans

theorem c12222 (m : Model) : m.v 33 ≤ m.v 26 → m.v 26 ≤ m.v 34 → ¬ m.v 33 ≤ m.v 34 → False := neg_trans

theorem c12227 (m : Model) : m.v 33 ≤ m.v 26 → m.v 26 ≤ m.v 82 → ¬ m.v 33 ≤ m.v 82 → False := neg_trans

theorem c12229 (m : Model) : m.v 33 ≤ m.v 26 → m.v 26 ≤ m.v 123 → ¬ m.v 33 ≤ m.v 123 → False := neg_trans

theorem c12231 (m : Model) : m.v 33 ≤ m.v 26 → m.v 26 ≤ m.v 131 → ¬ m.v 33 ≤ m.v 131 → False := neg_trans

theorem c12239 (m : Model) : m.v 33 ≤ m.v 27 → m.v 27 ≤ m.v 11 → ¬ m.v 33 ≤ m.v 11 → False := neg_trans

theorem c12240 (m : Model) : m.v 33 ≤ m.v 27 → m.v 27 ≤ m.v 12 → ¬ m.v 33 ≤ m.v 12 → False := neg_trans

theorem c12241 (m : Model) : m.v 33 ≤ m.v 27 → m.v 27 ≤ m.v 13 → ¬ m.v 33 ≤ m.v 13 → False := neg_trans

theorem c12242 (m : Model) : m.v 33 ≤ m.v 27 → m.v 27 ≤ m.v 17 → ¬ m.v 33 ≤ m.v 17 → False := neg_trans

theorem c12243 (m : Model) : m.v 33 ≤ m.v 27 → m.v 27 ≤ m.v 18 → ¬ m.v 33 ≤ m.v 18 → False := neg_trans

theorem c12244 (m : Model) : m.v 33 ≤ m.v 27 → m.v 27 ≤ m.v 19 → ¬ m.v 33 ≤ m.v 19 → False := neg_trans

theorem c12245 (m : Model) : m.v 33 ≤ m.v 27 → m.v 27 ≤ m.v 20 → ¬ m.v 33 ≤ m.v 20 → False := neg_trans

theorem c12247 (m : Model) : m.v 33 ≤ m.v 27 → m.v 27 ≤ m.v 26 → ¬ m.v 33 ≤ m.v 26 → False := neg_trans

theorem c12248 (m : Model) : m.v 33 ≤ m.v 27 → m.v 27 ≤ m.v 34 → ¬ m.v 33 ≤ m.v 34 → False := neg_trans

theorem c12250 (m : Model) : m.v 33 ≤ m.v 27 → m.v 27 ≤ m.v 74 → ¬ m.v 33 ≤ m.v 74 → False := neg_trans

theorem c12251 (m : Model) : m.v 33 ≤ m.v 27 → m.v 27 ≤ m.v 75 → ¬ m.v 33 ≤ m.v 75 → False := neg_trans

theorem c12252 (m : Model) : m.v 33 ≤ m.v 27 → m.v 27 ≤ m.v 83 → ¬ m.v 33 ≤ m.v 83 → False := neg_trans

theorem c12254 (m : Model) : m.v 33 ≤ m.v 27 → m.v 27 ≤ m.v 123 → ¬ m.v 33 ≤ m.v 123 → False := neg_trans

theorem c12255 (m : Model) : m.v 33 ≤ m.v 27 → m.v 27 ≤ m.v 124 → ¬ m.v 33 ≤ m.v 124 → False := neg_trans

theorem c12256 (m : Model) : m.v 33 ≤ m.v 27 → m.v 27 ≤ m.v 132 → ¬ m.v 33 ≤ m.v 132 → False := neg_trans

theorem c12262 (m : Model) : m.v 33 ≤ m.v 34 → m.v 34 ≤ m.v 9 → ¬ m.v 33 ≤ m.v 9 → False := neg_trans

theorem c12263 (m : Model) : m.v 33 ≤ m.v 34 → m.v 34 ≤ m.v 10 → ¬ m.v 33 ≤ m.v 10 → False := neg_trans

theorem c12266 (m : Model) : m.v 33 ≤ m.v 34 → m.v 34 ≤ m.v 13 → ¬ m.v 33 ≤ m.v 13 → False := neg_trans

theorem c12267 (m : Model) : m.v 33 ≤ m.v 34 → m.v 34 ≤ m.v 17 → ¬ m.v 33 ≤ m.v 17 → False := neg_trans

theorem c12269 (m : Model) : m.v 33 ≤ m.v 34 → m.v 34 ≤ m.v 19 → ¬ m.v 33 ≤ m.v 19 → False := neg_trans

theorem c12272 (m : Model) : m.v 33 ≤ m.v 34 → m.v 34 ≤ m.v 26 → ¬ m.v 33 ≤ m.v 26 → False := neg_trans

theorem c12276 (m : Model) : m.v 33 ≤ m.v 34 → m.v 34 ≤ m.v 74 → ¬ m.v 33 ≤ m.v 74 → False := neg_trans

theorem c12277 (m : Model) : m.v 33 ≤ m.v 34 → m.v 34 ≤ m.v 82 → ¬ m.v 33 ≤ m.v 82 → False := neg_trans

theorem c12280 (m : Model) : m.v 33 ≤ m.v 34 → m.v 34 ≤ m.v 123 → ¬ m.v 33 ≤ m.v 123 → False := neg_trans

theorem c12281 (m : Model) : m.v 33 ≤ m.v 34 → m.v 34 ≤ m.v 131 → ¬ m.v 33 ≤ m.v 131 → False := neg_trans

theorem c12282 (m : Model) : m.v 33 ≤ m.v 34 → m.v 34 ≤ m.v 132 → ¬ m.v 33 ≤ m.v 132 → False := neg_trans

theorem c12284 (m : Model) : m.v 33 ≤ m.v 34 → m.v 34 ≤ m.v 180 → ¬ m.v 33 ≤ m.v 180 → False := neg_trans

theorem c12285 (m : Model) : m.v 33 ≤ m.v 34 → m.v 34 ≤ m.v 181 → ¬ m.v 33 ≤ m.v 181 → False := neg_trans

theorem c12291 (m : Model) : m.v 33 ≤ m.v 41 → m.v 41 ≤ m.v 12 → ¬ m.v 33 ≤ m.v 12 → False := neg_trans

theorem c12292 (m : Model) : m.v 33 ≤ m.v 41 → m.v 41 ≤ m.v 13 → ¬ m.v 33 ≤ m.v 13 → False := neg_trans

theorem c12293 (m : Model) : m.v 33 ≤ m.v 41 → m.v 41 ≤ m.v 17 → ¬ m.v 33 ≤ m.v 17 → False := neg_trans

theorem c12294 (m : Model) : m.v 33 ≤ m.v 41 → m.v 41 ≤ m.v 18 → ¬ m.v 33 ≤ m.v 18 → False := neg_trans

theorem c12295 (m : Model) : m.v 33 ≤ m.v 41 → m.v 41 ≤ m.v 19 → ¬ m.v 33 ≤ m.v 19 → False := neg_trans

theorem c12296 (m : Model) : m.v 33 ≤ m.v 41 → m.v 41 ≤ m.v 20 → ¬ m.v 33 ≤ m.v 20 → False := neg_trans

theorem c12303 (m : Model) : m.v 33 ≤ m.v 41 → m.v 41 ≤ m.v 82 → ¬ m.v 33 ≤ m.v 82 → False := neg_trans

theorem c12306 (m : Model) : m.v 33 ≤ m.v 41 → m.v 41 ≤ m.v 124 → ¬ m.v 33 ≤ m.v 124 → False := neg_trans

theorem c12307 (m : Model) : m.v 33 ≤ m.v 41 → m.v 41 ≤ m.v 131 → ¬ m.v 33 ≤ m.v 131 → False := neg_trans

theorem c12309 (m : Model) : m.v 33 ≤ m.v 41 → m.v 41 ≤ m.v 139 → ¬ m.v 33 ≤ m.v 139 → False := neg_trans

theorem c12310 (m : Model) : m.v 33 ≤ m.v 41 → m.v 41 ≤ m.v 180 → ¬ m.v 33 ≤ m.v 180 → False := neg_trans

theorem c12321 (m : Model) : m.v 33 ≤ m.v 67 → m.v 67 ≤ m.v 19 → ¬ m.v 33 ≤ m.v 19 → False := neg_trans

theorem c12323 (m : Model) : m.v 33 ≤ m.v 67 → m.v 67 ≤ m.v 25 → ¬ m.v 33 ≤ m.v 25 → False := neg_trans

theorem c12325 (m : Model) : m.v 33 ≤ m.v 67 → m.v 67 ≤ m.v 68 → ¬ m.v 33 ≤ m.v 68 → False := neg_trans

theorem c12328 (m : Model) : m.v 33 ≤ m.v 67 → m.v 67 ≤ m.v 82 → ¬ m.v 33 ≤ m.v 82 → False := neg_trans

theorem c12336 (m : Model) : m.v 33 ≤ m.v 67 → m.v 67 ≤ m.v 180 → ¬ m.v 33 ≤ m.v 180 → False := neg_trans

theorem c12345 (m : Model) : m.v 33 ≤ m.v 68 → m.v 68 ≤ m.v 18 → ¬ m.v 33 ≤ m.v 18 → False := neg_trans

theorem c12346 (m : Model) : m.v 33 ≤ m.v 68 → m.v 68 ≤ m.v 19 → ¬ m.v 33 ≤ m.v 19 → False := neg_trans

theorem c12348 (m : Model) : m.v 33 ≤ m.v 68 → m.v 68 ≤ m.v 26 → ¬ m.v 33 ≤ m.v 26 → False := neg_trans

theorem c12353 (m : Model) : m.v 33 ≤ m.v 68 → m.v 68 ≤ m.v 82 → ¬ m.v 33 ≤ m.v 82 → False := neg_trans

theorem c12358 (m : Model) : m.v 33 ≤ m.v 68 → m.v 68 ≤ m.v 131 → ¬ m.v 33 ≤ m.v 131 → False := neg_trans

theorem c12359 (m : Model) : m.v 33 ≤ m.v 68 → m.v 68 ≤ m.v 132 → ¬ m.v 33 ≤ m.v 132 → False := neg_trans

theorem c12364 (m : Model) : m.v 33 ≤ m.v 74 → m.v 74 ≤ m.v 9 → ¬ m.v 33 ≤ m.v 9 → False := neg_trans

theorem c12365 (m : Model) : m.v 33 ≤ m.v 74 → m.v 74 ≤ m.v 10 → ¬ m.v 33 ≤ m.v 10 → False := neg_trans

theorem c12366 (m : Model) : m.v 33 ≤ m.v 74 → m.v 74 ≤ m.v 11 → ¬ m.v 33 ≤ m.v 11 → False := neg_trans

theorem c12367 (m : Model) : m.v 33 ≤ m.v 74 → m.v 74 ≤ m.v 12 → ¬ m.v 33 ≤ m.v 12 → False := neg_trans

theorem c12369 (m : Model) : m.v 33 ≤ m.v 74 → m.v 74 ≤ m.v 17 → ¬ m.v 33 ≤ m.v 17 → False := neg_trans

theorem c12370 (m : Model) : m.v 33 ≤ m.v 74 → m.v 74 ≤ m.v 18 → ¬ m.v 33 ≤ m.v 18 → False := neg_trans

theorem c12371 (m : Model) : m.v 33 ≤ m.v 74 → m.v 74 ≤ m.v 25 → ¬ m.v 33 ≤ m.v 25 → False := neg_trans

theorem c12372 (m : Model) : m.v 33 ≤ m.v 74 → m.v 74 ≤ m.v 26 → ¬ m.v 33 ≤ m.v 26 → False := neg_trans

theorem c12373 (m : Model) : m.v 33 ≤ m.v 74 → m.v 74 ≤ m.v 27 → ¬ m.v 33 ≤ m.v 27 → False := neg_trans

theorem c12375 (m : Model) : m.v 33 ≤ m.v 74 → m.v 74 ≤ m.v 67 → ¬ m.v 33 ≤ m.v 67 → False := neg_trans

theorem c12377 (m : Model) : m.v 33 ≤ m.v 74 → m.v 74 ≤ m.v 75 → ¬ m.v 33 ≤ m.v 75 → False := neg_trans

theorem c12378 (m : Model) : m.v 33 ≤ m.v 74 → m.v 74 ≤ m.v 82 → ¬ m.v 33 ≤ m.v 82 → False := neg_trans

theorem c12379 (m : Model) : m.v 33 ≤ m.v 74 → m.v 74 ≤ m.v 83 → ¬ m.v 33 ≤ m.v 83 → False := neg_trans

theorem c12380 (m : Model) : m.v 33 ≤ m.v 74 → m.v 74 ≤ m.v 90 → ¬ m.v 33 ≤ m.v 90 → False := neg_trans

theorem c12381 (m : Model) : m.v 33 ≤ m.v 74 → m.v 74 ≤ m.v 123 → ¬ m.v 33 ≤ m.v 123 → False := neg_trans

theorem c12382 (m : Model) : m.v 33 ≤ m.v 74 → m.v 74 ≤ m.v 124 → ¬ m.v 33 ≤ m.v 124 → False := neg_trans

theorem c12383 (m : Model) : m.v 33 ≤ m.v 74 → m.v 74 ≤ m.v 131 → ¬ m.v 33 ≤ m.v 131 → False := neg_trans

theorem c12385 (m : Model) : m.v 33 ≤ m.v 74 → m.v 74 ≤ m.v 180 → ¬ m.v 33 ≤ m.v 180 → False := neg_trans

theorem c12388 (m : Model) : m.v 33 ≤ m.v 74 → m.v 74 ≤ m.v 237 → ¬ m.v 33 ≤ m.v 237 → False := neg_trans

theorem c12389 (m : Model) : m.v 33 ≤ m.v 75 → m.v 75 ≤ m.v 9 → ¬ m.v 33 ≤ m.v 9 → False := neg_trans

theorem c12391 (m : Model) : m.v 33 ≤ m.v 75 → m.v 75 ≤ m.v 11 → ¬ m.v 33 ≤ m.v 11 → False := neg_trans

theorem c12395 (m : Model) : m.v 33 ≤ m.v 75 → m.v 75 ≤ m.v 19 → ¬ m.v 33 ≤ m.v 19 → False := neg_trans

theorem c12396 (m : Model) : m.v 33 ≤ m.v 75 → m.v 75 ≤ m.v 25 → ¬ m.v 33 ≤ m.v 25 → False := neg_trans

theorem c12397 (m : Model) : m.v 33 ≤ m.v 75 → m.v 75 ≤ m.v 26 → ¬ m.v 33 ≤ m.v 26 → False := neg_trans

theorem c12398 (m : Model) : m.v 33 ≤ m.v 75 → m.v 75 ≤ m.v 27 → ¬ m.v 33 ≤ m.v 27 → False := neg_trans

theorem c12403 (m : Model) : m.v 33 ≤ m.v 75 → m.v 75 ≤ m.v 82 → ¬ m.v 33 ≤ m.v 82 → False := neg_trans

theorem c12404 (m : Model) : m.v 33 ≤ m.v 75 → m.v 75 ≤ m.v 83 → ¬ m.v 33 ≤ m.v 83 → False := neg_trans

theorem c12405 (m : Model) : m.v 33 ≤ m.v 75 → m.v 75 ≤ m.v 90 → ¬ m.v 33 ≤ m.v 90 → False := neg_trans

theorem c12411 (m : Model) : m.v 33 ≤ m.v 75 → m.v 75 ≤ m.v 181 → ¬ m.v 33 ≤ m.v 181 → False := neg_trans

theorem c12421 (m : Model) : m.v 33 ≤ m.v 82 → m.v 82 ≤ m.v 25 → ¬ m.v 33 ≤ m.v 25 → False := neg_trans

theorem c12422 (m : Model) : m.v 33 ≤ m.v 82 → m.v 82 ≤ m.v 26 → ¬ m.v 33 ≤ m.v 26 → False := neg_trans

theorem c12439 (m : Model) : m.v 33 ≤ m.v 82 → m.v 82 ≤ m.v 237 → ¬ m.v 33 ≤ m.v 237 → False := neg_trans

theorem c12448 (m : Model) : m.v 33 ≤ m.v 83 → m.v 83 ≤ m.v 27 → ¬ m.v 33 ≤ m.v 27 → False := neg_trans

theorem c12449 (m : Model) : m.v 33 ≤ m.v 83 → m.v 83 ≤ m.v 34 → ¬ m.v 33 ≤ m.v 34 → False := neg_trans

theorem c12451 (m : Model) : m.v 33 ≤ m.v 83 → m.v 83 ≤ m.v 67 → ¬ m.v 33 ≤ m.v 67 → False := neg_trans

theorem c12452 (m : Model) : m.v 33 ≤ m.v 83 → m.v 83 ≤ m.v 68 → ¬ m.v 33 ≤ m.v 68 → False := neg_trans

theorem c12456 (m : Model) : m.v 33 ≤ m.v 83 → m.v 83 ≤ m.v 90 → ¬ m.v 33 ≤ m.v 90 → False := neg_trans

theorem c12459 (m : Model) : m.v 33 ≤ m.v 83 → m.v 83 ≤ m.v 132 → ¬ m.v 33 ≤ m.v 132 → False := neg_trans

theorem c12461 (m : Model) : m.v 33 ≤ m.v 83 → m.v 83 ≤ m.v 180 → ¬ m.v 33 ≤ m.v 180 → False := neg_trans

theorem c12470 (m : Model) : m.v 33 ≤ m.v 90 → m.v 90 ≤ m.v 19 → ¬ m.v 33 ≤ m.v 19 → False := neg_trans

theorem c12472 (m : Model) : m.v 33 ≤ m.v 90 → m.v 90 ≤ m.v 26 → ¬ m.v 33 ≤ m.v 26 → False := neg_trans

theorem c12475 (m : Model) : m.v 33 ≤ m.v 90 → m.v 90 ≤ m.v 41 → ¬ m.v 33 ≤ m.v 41 → False := neg_trans

theorem c12476 (m : Model) : m.v 33 ≤ m.v 90 → m.v 90 ≤ m.v 67 → ¬ m.v 33 ≤ m.v 67 → False := neg_trans

theorem c12483 (m : Model) : m.v 33 ≤ m.v 90 → m.v 90 ≤ m.v 131 → ¬ m.v 33 ≤ m.v 131 → False := neg_trans

theorem c12485 (m : Model) : m.v 33 ≤ m.v 90 → m.v 90 ≤ m.v 139 → ¬ m.v 33 ≤ m.v 139 → False := neg_trans

theorem c12486 (m : Model) : m.v 33 ≤ m.v 90 → m.v 90 ≤ m.v 180 → ¬ m.v 33 ≤ m.v 180 → False := neg_trans

theorem c12489 (m : Model) : m.v 33 ≤ m.v 90 → m.v 90 ≤ m.v 237 → ¬ m.v 33 ≤ m.v 237 → False := neg_trans

theorem c12492 (m : Model) : m.v 33 ≤ m.v 123 → m.v 123 ≤ m.v 11 → ¬ m.v 33 ≤ m.v 11 → False := neg_trans

theorem c12495 (m : Model) : m.v 33 ≤ m.v 123 → m.v 123 ≤ m.v 19 → ¬ m.v 33 ≤ m.v 19 → False := neg_trans

theorem c12497 (m : Model) : m.v 33 ≤ m.v 123 → m.v 123 ≤ m.v 25 → ¬ m.v 33 ≤ m.v 25 → False := neg_trans

theorem c12498 (m : Model) : m.v 33 ≤ m.v 123 → m.v 123 ≤ m.v 26 → ¬ m.v 33 ≤ m.v 26 → False := neg_trans

theorem c12500 (m : Model) : m.v 33 ≤ m.v 123 → m.v 123 ≤ m.v 34 → ¬ m.v 33 ≤ m.v 34 → False := neg_trans

theorem c12505 (m : Model) : m.v 33 ≤ m.v 123 → m.v 123 ≤ m.v 82 → ¬ m.v 33 ≤ m.v 82 → False := neg_trans

theorem c12507 (m : Model) : m.v 33 ≤ m.v 123 → m.v 123 ≤ m.v 124 → ¬ m.v 33 ≤ m.v 124 → False := neg_trans

theorem c12508 (m : Model) : m.v 33 ≤ m.v 123 → m.v 123 ≤ m.v 131 → ¬ m.v 33 ≤ m.v 131 → False := neg_trans

theorem c12509 (m : Model) : m.v 33 ≤ m.v 123 → m.v 123 ≤ m.v 132 → ¬ m.v 33 ≤ m.v 132 → False := neg_trans

theorem c12514 (m : Model) : m.v 33 ≤ m.v 123 → m.v 123 ≤ m.v 237 → ¬ m.v 33 ≤ m.v 237 → False := neg_trans

theorem c12517 (m : Model) : m.v 33 ≤ m.v 124 → m.v 124 ≤ m.v 12 → ¬ m.v 33 ≤ m.v 12 → False := neg_trans

theorem c12519 (m : Model) : m.v 33 ≤ m.v 124 → m.v 124 ≤ m.v 18 → ¬ m.v 33 ≤ m.v 18 → False := neg_trans

theorem c12520 (m : Model) : m.v 33 ≤ m.v 124 → m.v 124 ≤ m.v 19 → ¬ m.v 33 ≤ m.v 19 → False := neg_trans

theorem c12521 (m : Model) : m.v 33 ≤ m.v 124 → m.v 124 ≤ m.v 20 → ¬ m.v 33 ≤ m.v 20 → False := neg_trans

theorem c12522 (m : Model) : m.v 33 ≤ m.v 124 → m.v 124 ≤ m.v 25 → ¬ m.v 33 ≤ m.v 25 → False := neg_trans

theorem c12523 (m : Model) : m.v 33 ≤ m.v 124 → m.v 124 ≤ m.v 26 → ¬ m.v 33 ≤ m.v 26 → False := neg_trans

theorem c12529 (m : Model) : m.v 33 ≤ m.v 124 → m.v 124 ≤ m.v 75 → ¬ m.v 33 ≤ m.v 75 → False := neg_trans

theorem c12530 (m : Model) : m.v 33 ≤ m.v 124 → m.v 124 ≤ m.v 82 → ¬ m.v 33 ≤ m.v 82 → False := neg_trans

theorem c12532 (m : Model) : m.v 33 ≤ m.v 124 → m.v 124 ≤ m.v 123 → ¬ m.v 33 ≤ m.v 123 → False := neg_trans

theorem c12534 (m : Model) : m.v 33 ≤ m.v 124 → m.v 124 ≤ m.v 132 → ¬ m.v 33 ≤ m.v 132 → False := neg_trans

theorem c12541 (m : Model) : m.v 33 ≤ m.v 131 → m.v 131 ≤ m.v 11 → ¬ m.v 33 ≤ m.v 11 → False := neg_trans

theorem c12546 (m : Model) : m.v 33 ≤ m.v 131 → m.v 131 ≤ m.v 20 → ¬ m.v 33 ≤ m.v 20 → False := neg_trans

theorem c12547 (m : Model) : m.v 33 ≤ m.v 131 → m.v 131 ≤ m.v 25 → ¬ m.v 33 ≤ m.v 25 → False := neg_trans

theorem c12548 (m : Model) : m.v 33 ≤ m.v 131 → m.v 131 ≤ m.v 26 → ¬ m.v 33 ≤ m.v 26 → False := neg_trans

theorem c12569 (m : Model) : m.v 33 ≤ m.v 132 → m.v 132 ≤ m.v 17 → ¬ m.v 33 ≤ m.v 17 → False := neg_trans

theorem c12571 (m : Model) : m.v 33 ≤ m.v 132 → m.v 132 ≤ m.v 19 → ¬ m.v 33 ≤ m.v 19 → False := neg_trans

theorem c12573 (m : Model) : m.v 33 ≤ m.v 132 → m.v 132 ≤ m.v 25 → ¬ m.v 33 ≤ m.v 25 → False := neg_trans

theorem c12574 (m : Model) : m.v 33 ≤ m.v 132 → m.v 132 ≤ m.v 27 → ¬ m.v 33 ≤ m.v 27 → False := neg_trans

theorem c12575 (m : Model) : m.v 33 ≤ m.v 132 → m.v 132 ≤ m.v 34 → ¬ m.v 33 ≤ m.v 34 → False := neg_trans

theorem c12578 (m : Model) : m.v 33 ≤ m.v 132 → m.v 132 ≤ m.v 68 → ¬ m.v 33 ≤ m.v 68 → False := neg_trans

theorem c12579 (m : Model) : m.v 33 ≤ m.v 132 → m.v 132 ≤ m.v 74 → ¬ m.v 33 ≤ m.v 74 → False := neg_trans

theorem c12580 (m : Model) : m.v 33 ≤ m.v 132 → m.v 132 ≤ m.v 82 → ¬ m.v 33 ≤ m.v 82 → False := neg_trans

theorem c12587 (m : Model) : m.v 33 ≤ m.v 132 → m.v 132 ≤ m.v 180 → ¬ m.v 33 ≤ m.v 180 → False := neg_trans

theorem c12595 (m : Model) : m.v 33 ≤ m.v 139 → m.v 139 ≤ m.v 18 → ¬ m.v 33 ≤ m.v 18 → False := neg_trans

theorem c12600 (m : Model) : m.v 33 ≤ m.v 139 → m.v 139 ≤ m.v 34 → ¬ m.v 33 ≤ m.v 34 → False := neg_trans

theorem c12601 (m : Model) : m.v 33 ≤ m.v 139 → m.v 139 ≤ m.v 41 → ¬ m.v 33 ≤ m.v 41 → False := neg_trans

theorem c12612 (m : Model) : m.v 33 ≤ m.v 139 → m.v 139 ≤ m.v 180 → ¬ m.v 33 ≤ m.v 180 → False := neg_trans

theorem c12615 (m : Model) : m.v 33 ≤ m.v 139 → m.v 139 ≤ m.v 237 → ¬ m.v 33 ≤ m.v 237 → False := neg_trans

theorem c12618 (m : Model) : m.v 33 ≤ m.v 180 → m.v 180 ≤ m.v 12 → ¬ m.v 33 ≤ m.v 12 → False := neg_trans

theorem c12619 (m : Model) : m.v 33 ≤ m.v 180 → m.v 180 ≤ m.v 17 → ¬ m.v 33 ≤ m.v 17 → False := neg_trans

theorem c12620 (m : Model) : m.v 33 ≤ m.v 180 → m.v 180 ≤ m.v 18 → ¬ m.v 33 ≤ m.v 18 → False := neg_trans

theorem c12624 (m : Model) : m.v 33 ≤ m.v 180 → m.v 180 ≤ m.v 27 → ¬ m.v 33 ≤ m.v 27 → False := neg_trans

theorem c12626 (m : Model) : m.v 33 ≤ m.v 180 → m.v 180 ≤ m.v 41 → ¬ m.v 33 ≤ m.v 41 → False := neg_trans

theorem c12627 (m : Model) : m.v 33 ≤ m.v 180 → m.v 180 ≤ m.v 67 → ¬ m.v 33 ≤ m.v 67 → False := neg_trans

theorem c12628 (m : Model) : m.v 33 ≤ m.v 180 → m.v 180 ≤ m.v 68 → ¬ m.v 33 ≤ m.v 68 → False := neg_trans

theorem c12632 (m : Model) : m.v 33 ≤ m.v 180 → m.v 180 ≤ m.v 83 → ¬ m.v 33 ≤ m.v 83 → False := neg_trans

theorem c12637 (m : Model) : m.v 33 ≤ m.v 180 → m.v 180 ≤ m.v 132 → ¬ m.v 33 ≤ m.v 132 → False := neg_trans

theorem c12639 (m : Model) : m.v 33 ≤ m.v 180 → m.v 180 ≤ m.v 181 → ¬ m.v 33 ≤ m.v 181 → False := neg_trans

theorem c12640 (m : Model) : m.v 33 ≤ m.v 180 → m.v 180 ≤ m.v 188 → ¬ m.v 33 ≤ m.v 188 → False := neg_trans

theorem c12643 (m : Model) : m.v 33 ≤ m.v 181 → m.v 181 ≤ m.v 11 → ¬ m.v 33 ≤ m.v 11 → False := neg_trans

theorem c12651 (m : Model) : m.v 33 ≤ m.v 181 → m.v 181 ≤ m.v 34 → ¬ m.v 33 ≤ m.v 34 → False := neg_trans

theorem c12656 (m : Model) : m.v 33 ≤ m.v 181 → m.v 181 ≤ m.v 82 → ¬ m.v 33 ≤ m.v 82 → False := neg_trans

theorem c12666 (m : Model) : m.v 33 ≤ m.v 181 → m.v 181 ≤ m.v 237 → ¬ m.v 33 ≤ m.v 237 → False := neg_trans

theorem c12668 (m : Model) : m.v 33 ≤ m.v 188 → m.v 188 ≤ m.v 12 → ¬ m.v 33 ≤ m.v 12 → False := neg_trans

theorem c12676 (m : Model) : m.v 33 ≤ m.v 188 → m.v 188 ≤ m.v 34 → ¬ m.v 33 ≤ m.v 34 → False := neg_trans

theorem c12691 (m : Model) : m.v 33 ≤ m.v 188 → m.v 188 ≤ m.v 237 → ¬ m.v 33 ≤ m.v 237 → False := neg_trans

theorem c12729 (m : Model) : m.v 34 ≤ m.v 9 → m.v 9 ≤ m.v 33 → ¬ m.v 34 ≤ m.v 33 → False := neg_trans

theorem c12736 (m : Model) : m.v 34 ≤ m.v 9 → m.v 9 ≤ m.v 83 → ¬ m.v 34 ≤ m.v 83 → False := neg_trans

theorem c12741 (m : Model) : m.v 34 ≤ m.v 9 → m.v 9 ≤ m.v 132 → ¬ m.v 34 ≤ m.v 132 → False := neg_trans

theorem c12743 (m : Model) : m.v 34 ≤ m.v 10 → m.v 10 ≤ m.v 9 → ¬ m.v 34 ≤ m.v 9 → False := neg_trans

theorem c12746 (m : Model) : m.v 34 ≤ m.v 10 → m.v 10 ≤ m.v 13 → ¬ m.v 34 ≤ m.v 13 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
