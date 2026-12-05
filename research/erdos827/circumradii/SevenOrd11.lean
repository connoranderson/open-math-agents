import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c5944 (m : Model) : m.v 13 ≤ m.v 12 → m.v 12 ≤ m.v 20 → ¬ m.v 13 ≤ m.v 20 → False := neg_trans

theorem c5945 (m : Model) : m.v 13 ≤ m.v 12 → m.v 12 ≤ m.v 25 → ¬ m.v 13 ≤ m.v 25 → False := neg_trans

theorem c5947 (m : Model) : m.v 13 ≤ m.v 12 → m.v 12 ≤ m.v 27 → ¬ m.v 13 ≤ m.v 27 → False := neg_trans

theorem c5949 (m : Model) : m.v 13 ≤ m.v 12 → m.v 12 ≤ m.v 34 → ¬ m.v 13 ≤ m.v 34 → False := neg_trans

theorem c5951 (m : Model) : m.v 13 ≤ m.v 12 → m.v 12 ≤ m.v 66 → ¬ m.v 13 ≤ m.v 66 → False := neg_trans

theorem c5952 (m : Model) : m.v 13 ≤ m.v 12 → m.v 12 ≤ m.v 67 → ¬ m.v 13 ≤ m.v 67 → False := neg_trans

theorem c5954 (m : Model) : m.v 13 ≤ m.v 12 → m.v 12 ≤ m.v 69 → ¬ m.v 13 ≤ m.v 69 → False := neg_trans

theorem c5957 (m : Model) : m.v 13 ≤ m.v 12 → m.v 12 ≤ m.v 76 → ¬ m.v 13 ≤ m.v 76 → False := neg_trans

theorem c5959 (m : Model) : m.v 13 ≤ m.v 12 → m.v 12 ≤ m.v 83 → ¬ m.v 13 ≤ m.v 83 → False := neg_trans

theorem c5961 (m : Model) : m.v 13 ≤ m.v 12 → m.v 12 ≤ m.v 139 → ¬ m.v 13 ≤ m.v 139 → False := neg_trans

theorem c5964 (m : Model) : m.v 13 ≤ m.v 17 → m.v 17 ≤ m.v 9 → ¬ m.v 13 ≤ m.v 9 → False := neg_trans

theorem c5965 (m : Model) : m.v 13 ≤ m.v 17 → m.v 17 ≤ m.v 10 → ¬ m.v 13 ≤ m.v 10 → False := neg_trans

theorem c5966 (m : Model) : m.v 13 ≤ m.v 17 → m.v 17 ≤ m.v 11 → ¬ m.v 13 ≤ m.v 11 → False := neg_trans

theorem c5967 (m : Model) : m.v 13 ≤ m.v 17 → m.v 17 ≤ m.v 12 → ¬ m.v 13 ≤ m.v 12 → False := neg_trans

theorem c5974 (m : Model) : m.v 13 ≤ m.v 17 → m.v 17 ≤ m.v 33 → ¬ m.v 13 ≤ m.v 33 → False := neg_trans

theorem c5975 (m : Model) : m.v 13 ≤ m.v 17 → m.v 17 ≤ m.v 34 → ¬ m.v 13 ≤ m.v 34 → False := neg_trans

theorem c5976 (m : Model) : m.v 13 ≤ m.v 17 → m.v 17 ≤ m.v 41 → ¬ m.v 13 ≤ m.v 41 → False := neg_trans

theorem c5980 (m : Model) : m.v 13 ≤ m.v 17 → m.v 17 ≤ m.v 69 → ¬ m.v 13 ≤ m.v 69 → False := neg_trans

theorem c5983 (m : Model) : m.v 13 ≤ m.v 17 → m.v 17 ≤ m.v 76 → ¬ m.v 13 ≤ m.v 76 → False := neg_trans

theorem c5985 (m : Model) : m.v 13 ≤ m.v 17 → m.v 17 ≤ m.v 132 → ¬ m.v 13 ≤ m.v 132 → False := neg_trans

theorem c5986 (m : Model) : m.v 13 ≤ m.v 17 → m.v 17 ≤ m.v 139 → ¬ m.v 13 ≤ m.v 139 → False := neg_trans

theorem c5987 (m : Model) : m.v 13 ≤ m.v 17 → m.v 17 ≤ m.v 181 → ¬ m.v 13 ≤ m.v 181 → False := neg_trans

theorem c5988 (m : Model) : m.v 13 ≤ m.v 17 → m.v 17 ≤ m.v 188 → ¬ m.v 13 ≤ m.v 188 → False := neg_trans

theorem c5991 (m : Model) : m.v 13 ≤ m.v 18 → m.v 18 ≤ m.v 11 → ¬ m.v 13 ≤ m.v 11 → False := neg_trans

theorem c5992 (m : Model) : m.v 13 ≤ m.v 18 → m.v 18 ≤ m.v 12 → ¬ m.v 13 ≤ m.v 12 → False := neg_trans

theorem c5993 (m : Model) : m.v 13 ≤ m.v 18 → m.v 18 ≤ m.v 17 → ¬ m.v 13 ≤ m.v 17 → False := neg_trans

theorem c5994 (m : Model) : m.v 13 ≤ m.v 18 → m.v 18 ≤ m.v 19 → ¬ m.v 13 ≤ m.v 19 → False := neg_trans

theorem c5995 (m : Model) : m.v 13 ≤ m.v 18 → m.v 18 ≤ m.v 20 → ¬ m.v 13 ≤ m.v 20 → False := neg_trans

theorem c5998 (m : Model) : m.v 13 ≤ m.v 18 → m.v 18 ≤ m.v 27 → ¬ m.v 13 ≤ m.v 27 → False := neg_trans

theorem c6001 (m : Model) : m.v 13 ≤ m.v 18 → m.v 18 ≤ m.v 41 → ¬ m.v 13 ≤ m.v 41 → False := neg_trans

theorem c6002 (m : Model) : m.v 13 ≤ m.v 18 → m.v 18 ≤ m.v 66 → ¬ m.v 13 ≤ m.v 66 → False := neg_trans

theorem c6005 (m : Model) : m.v 13 ≤ m.v 18 → m.v 18 ≤ m.v 69 → ¬ m.v 13 ≤ m.v 69 → False := neg_trans

theorem c6008 (m : Model) : m.v 13 ≤ m.v 18 → m.v 18 ≤ m.v 83 → ¬ m.v 13 ≤ m.v 83 → False := neg_trans

theorem c6011 (m : Model) : m.v 13 ≤ m.v 18 → m.v 18 ≤ m.v 139 → ¬ m.v 13 ≤ m.v 139 → False := neg_trans

theorem c6012 (m : Model) : m.v 13 ≤ m.v 18 → m.v 18 ≤ m.v 181 → ¬ m.v 13 ≤ m.v 181 → False := neg_trans

theorem c6015 (m : Model) : m.v 13 ≤ m.v 19 → m.v 19 ≤ m.v 10 → ¬ m.v 13 ≤ m.v 10 → False := neg_trans

theorem c6017 (m : Model) : m.v 13 ≤ m.v 19 → m.v 19 ≤ m.v 12 → ¬ m.v 13 ≤ m.v 12 → False := neg_trans

theorem c6018 (m : Model) : m.v 13 ≤ m.v 19 → m.v 19 ≤ m.v 17 → ¬ m.v 13 ≤ m.v 17 → False := neg_trans

theorem c6019 (m : Model) : m.v 13 ≤ m.v 19 → m.v 19 ≤ m.v 18 → ¬ m.v 13 ≤ m.v 18 → False := neg_trans

theorem c6020 (m : Model) : m.v 13 ≤ m.v 19 → m.v 19 ≤ m.v 20 → ¬ m.v 13 ≤ m.v 20 → False := neg_trans

theorem c6023 (m : Model) : m.v 13 ≤ m.v 19 → m.v 19 ≤ m.v 27 → ¬ m.v 13 ≤ m.v 27 → False := neg_trans

theorem c6026 (m : Model) : m.v 13 ≤ m.v 19 → m.v 19 ≤ m.v 41 → ¬ m.v 13 ≤ m.v 41 → False := neg_trans

theorem c6027 (m : Model) : m.v 13 ≤ m.v 19 → m.v 19 ≤ m.v 66 → ¬ m.v 13 ≤ m.v 66 → False := neg_trans

theorem c6028 (m : Model) : m.v 13 ≤ m.v 19 → m.v 19 ≤ m.v 67 → ¬ m.v 13 ≤ m.v 67 → False := neg_trans

theorem c6067 (m : Model) : m.v 13 ≤ m.v 25 → m.v 25 ≤ m.v 11 → ¬ m.v 13 ≤ m.v 11 → False := neg_trans

theorem c6071 (m : Model) : m.v 13 ≤ m.v 25 → m.v 25 ≤ m.v 19 → ¬ m.v 13 ≤ m.v 19 → False := neg_trans

theorem c6072 (m : Model) : m.v 13 ≤ m.v 25 → m.v 25 ≤ m.v 20 → ¬ m.v 13 ≤ m.v 20 → False := neg_trans

theorem c6073 (m : Model) : m.v 13 ≤ m.v 25 → m.v 25 ≤ m.v 26 → ¬ m.v 13 ≤ m.v 26 → False := neg_trans

theorem c6074 (m : Model) : m.v 13 ≤ m.v 25 → m.v 25 ≤ m.v 27 → ¬ m.v 13 ≤ m.v 27 → False := neg_trans

theorem c6077 (m : Model) : m.v 13 ≤ m.v 25 → m.v 25 ≤ m.v 41 → ¬ m.v 13 ≤ m.v 41 → False := neg_trans

theorem c6080 (m : Model) : m.v 13 ≤ m.v 25 → m.v 25 ≤ m.v 74 → ¬ m.v 13 ≤ m.v 74 → False := neg_trans

theorem c6082 (m : Model) : m.v 13 ≤ m.v 25 → m.v 25 ≤ m.v 76 → ¬ m.v 13 ≤ m.v 76 → False := neg_trans

theorem c6093 (m : Model) : m.v 13 ≤ m.v 26 → m.v 26 ≤ m.v 12 → ¬ m.v 13 ≤ m.v 12 → False := neg_trans

theorem c6096 (m : Model) : m.v 13 ≤ m.v 26 → m.v 26 ≤ m.v 19 → ¬ m.v 13 ≤ m.v 19 → False := neg_trans

theorem c6097 (m : Model) : m.v 13 ≤ m.v 26 → m.v 26 ≤ m.v 20 → ¬ m.v 13 ≤ m.v 20 → False := neg_trans

theorem c6099 (m : Model) : m.v 13 ≤ m.v 26 → m.v 26 ≤ m.v 27 → ¬ m.v 13 ≤ m.v 27 → False := neg_trans

theorem c6100 (m : Model) : m.v 13 ≤ m.v 26 → m.v 26 ≤ m.v 33 → ¬ m.v 13 ≤ m.v 33 → False := neg_trans

theorem c6101 (m : Model) : m.v 13 ≤ m.v 26 → m.v 26 ≤ m.v 34 → ¬ m.v 13 ≤ m.v 34 → False := neg_trans

theorem c6102 (m : Model) : m.v 13 ≤ m.v 26 → m.v 26 ≤ m.v 41 → ¬ m.v 13 ≤ m.v 41 → False := neg_trans

theorem c6103 (m : Model) : m.v 13 ≤ m.v 26 → m.v 26 ≤ m.v 66 → ¬ m.v 13 ≤ m.v 66 → False := neg_trans

theorem c6106 (m : Model) : m.v 13 ≤ m.v 26 → m.v 26 ≤ m.v 75 → ¬ m.v 13 ≤ m.v 75 → False := neg_trans

theorem c6109 (m : Model) : m.v 13 ≤ m.v 26 → m.v 26 ≤ m.v 90 → ¬ m.v 13 ≤ m.v 90 → False := neg_trans

theorem c6117 (m : Model) : m.v 13 ≤ m.v 27 → m.v 27 ≤ m.v 11 → ¬ m.v 13 ≤ m.v 11 → False := neg_trans

theorem c6118 (m : Model) : m.v 13 ≤ m.v 27 → m.v 27 ≤ m.v 12 → ¬ m.v 13 ≤ m.v 12 → False := neg_trans

theorem c6127 (m : Model) : m.v 13 ≤ m.v 27 → m.v 27 ≤ m.v 41 → ¬ m.v 13 ≤ m.v 41 → False := neg_trans

theorem c6144 (m : Model) : m.v 13 ≤ m.v 33 → m.v 33 ≤ m.v 12 → ¬ m.v 13 ≤ m.v 12 → False := neg_trans

theorem c6151 (m : Model) : m.v 13 ≤ m.v 33 → m.v 33 ≤ m.v 27 → ¬ m.v 13 ≤ m.v 27 → False := neg_trans

theorem c6152 (m : Model) : m.v 13 ≤ m.v 33 → m.v 33 ≤ m.v 34 → ¬ m.v 13 ≤ m.v 34 → False := neg_trans

theorem c6153 (m : Model) : m.v 13 ≤ m.v 33 → m.v 33 ≤ m.v 41 → ¬ m.v 13 ≤ m.v 41 → False := neg_trans

theorem c6158 (m : Model) : m.v 13 ≤ m.v 33 → m.v 33 ≤ m.v 82 → ¬ m.v 13 ≤ m.v 82 → False := neg_trans

theorem c6159 (m : Model) : m.v 13 ≤ m.v 33 → m.v 33 ≤ m.v 83 → ¬ m.v 13 ≤ m.v 83 → False := neg_trans

theorem c6169 (m : Model) : m.v 13 ≤ m.v 34 → m.v 34 ≤ m.v 12 → ¬ m.v 13 ≤ m.v 12 → False := neg_trans

theorem c6170 (m : Model) : m.v 13 ≤ m.v 34 → m.v 34 ≤ m.v 17 → ¬ m.v 13 ≤ m.v 17 → False := neg_trans

theorem c6172 (m : Model) : m.v 13 ≤ m.v 34 → m.v 34 ≤ m.v 19 → ¬ m.v 13 ≤ m.v 19 → False := neg_trans

theorem c6185 (m : Model) : m.v 13 ≤ m.v 34 → m.v 34 ≤ m.v 90 → ¬ m.v 13 ≤ m.v 90 → False := neg_trans

theorem c6196 (m : Model) : m.v 13 ≤ m.v 41 → m.v 41 ≤ m.v 17 → ¬ m.v 13 ≤ m.v 17 → False := neg_trans

theorem c6197 (m : Model) : m.v 13 ≤ m.v 41 → m.v 41 ≤ m.v 18 → ¬ m.v 13 ≤ m.v 18 → False := neg_trans

theorem c6200 (m : Model) : m.v 13 ≤ m.v 41 → m.v 41 ≤ m.v 25 → ¬ m.v 13 ≤ m.v 25 → False := neg_trans

theorem c6214 (m : Model) : m.v 13 ≤ m.v 41 → m.v 41 ≤ m.v 139 → ¬ m.v 13 ≤ m.v 139 → False := neg_trans

theorem c6215 (m : Model) : m.v 13 ≤ m.v 41 → m.v 41 ≤ m.v 181 → ¬ m.v 13 ≤ m.v 181 → False := neg_trans

theorem c6218 (m : Model) : m.v 13 ≤ m.v 66 → m.v 66 ≤ m.v 9 → ¬ m.v 13 ≤ m.v 9 → False := neg_trans

theorem c6219 (m : Model) : m.v 13 ≤ m.v 66 → m.v 66 ≤ m.v 10 → ¬ m.v 13 ≤ m.v 10 → False := neg_trans

theorem c6220 (m : Model) : m.v 13 ≤ m.v 66 → m.v 66 ≤ m.v 11 → ¬ m.v 13 ≤ m.v 11 → False := neg_trans

theorem c6221 (m : Model) : m.v 13 ≤ m.v 66 → m.v 66 ≤ m.v 12 → ¬ m.v 13 ≤ m.v 12 → False := neg_trans

theorem c6222 (m : Model) : m.v 13 ≤ m.v 66 → m.v 66 ≤ m.v 17 → ¬ m.v 13 ≤ m.v 17 → False := neg_trans

theorem c6223 (m : Model) : m.v 13 ≤ m.v 66 → m.v 66 ≤ m.v 18 → ¬ m.v 13 ≤ m.v 18 → False := neg_trans

theorem c6224 (m : Model) : m.v 13 ≤ m.v 66 → m.v 66 ≤ m.v 19 → ¬ m.v 13 ≤ m.v 19 → False := neg_trans

theorem c6225 (m : Model) : m.v 13 ≤ m.v 66 → m.v 66 ≤ m.v 20 → ¬ m.v 13 ≤ m.v 20 → False := neg_trans

theorem c6226 (m : Model) : m.v 13 ≤ m.v 66 → m.v 66 ≤ m.v 25 → ¬ m.v 13 ≤ m.v 25 → False := neg_trans

theorem c6227 (m : Model) : m.v 13 ≤ m.v 66 → m.v 66 ≤ m.v 26 → ¬ m.v 13 ≤ m.v 26 → False := neg_trans

theorem c6228 (m : Model) : m.v 13 ≤ m.v 66 → m.v 66 ≤ m.v 27 → ¬ m.v 13 ≤ m.v 27 → False := neg_trans

theorem c6234 (m : Model) : m.v 13 ≤ m.v 66 → m.v 66 ≤ m.v 76 → ¬ m.v 13 ≤ m.v 76 → False := neg_trans

theorem c6236 (m : Model) : m.v 13 ≤ m.v 66 → m.v 66 ≤ m.v 83 → ¬ m.v 13 ≤ m.v 83 → False := neg_trans

theorem c6237 (m : Model) : m.v 13 ≤ m.v 66 → m.v 66 ≤ m.v 90 → ¬ m.v 13 ≤ m.v 90 → False := neg_trans

theorem c6238 (m : Model) : m.v 13 ≤ m.v 66 → m.v 66 ≤ m.v 125 → ¬ m.v 13 ≤ m.v 125 → False := neg_trans

theorem c6239 (m : Model) : m.v 13 ≤ m.v 66 → m.v 66 ≤ m.v 132 → ¬ m.v 13 ≤ m.v 132 → False := neg_trans

theorem c6241 (m : Model) : m.v 13 ≤ m.v 66 → m.v 66 ≤ m.v 181 → ¬ m.v 13 ≤ m.v 181 → False := neg_trans

theorem c6242 (m : Model) : m.v 13 ≤ m.v 66 → m.v 66 ≤ m.v 188 → ¬ m.v 13 ≤ m.v 188 → False := neg_trans

theorem c6249 (m : Model) : m.v 13 ≤ m.v 67 → m.v 67 ≤ m.v 19 → ¬ m.v 13 ≤ m.v 19 → False := neg_trans

theorem c6259 (m : Model) : m.v 13 ≤ m.v 67 → m.v 67 ≤ m.v 76 → ¬ m.v 13 ≤ m.v 76 → False := neg_trans

theorem c6262 (m : Model) : m.v 13 ≤ m.v 67 → m.v 67 ≤ m.v 90 → ¬ m.v 13 ≤ m.v 90 → False := neg_trans

theorem c6271 (m : Model) : m.v 13 ≤ m.v 68 → m.v 68 ≤ m.v 12 → ¬ m.v 13 ≤ m.v 12 → False := neg_trans

theorem c6274 (m : Model) : m.v 13 ≤ m.v 68 → m.v 68 ≤ m.v 19 → ¬ m.v 13 ≤ m.v 19 → False := neg_trans

theorem c6275 (m : Model) : m.v 13 ≤ m.v 68 → m.v 68 ≤ m.v 20 → ¬ m.v 13 ≤ m.v 20 → False := neg_trans

theorem c6281 (m : Model) : m.v 13 ≤ m.v 68 → m.v 68 ≤ m.v 69 → ¬ m.v 13 ≤ m.v 69 → False := neg_trans

theorem c6287 (m : Model) : m.v 13 ≤ m.v 68 → m.v 68 ≤ m.v 90 → ¬ m.v 13 ≤ m.v 90 → False := neg_trans

theorem c6312 (m : Model) : m.v 13 ≤ m.v 69 → m.v 69 ≤ m.v 90 → ¬ m.v 13 ≤ m.v 90 → False := neg_trans

theorem c6319 (m : Model) : m.v 13 ≤ m.v 74 → m.v 74 ≤ m.v 9 → ¬ m.v 13 ≤ m.v 9 → False := neg_trans

theorem c6321 (m : Model) : m.v 13 ≤ m.v 74 → m.v 74 ≤ m.v 11 → ¬ m.v 13 ≤ m.v 11 → False := neg_trans

theorem c6322 (m : Model) : m.v 13 ≤ m.v 74 → m.v 74 ≤ m.v 12 → ¬ m.v 13 ≤ m.v 12 → False := neg_trans

theorem c6324 (m : Model) : m.v 13 ≤ m.v 74 → m.v 74 ≤ m.v 18 → ¬ m.v 13 ≤ m.v 18 → False := neg_trans

theorem c6326 (m : Model) : m.v 13 ≤ m.v 74 → m.v 74 ≤ m.v 26 → ¬ m.v 13 ≤ m.v 26 → False := neg_trans

theorem c6327 (m : Model) : m.v 13 ≤ m.v 74 → m.v 74 ≤ m.v 27 → ¬ m.v 13 ≤ m.v 27 → False := neg_trans

theorem c6333 (m : Model) : m.v 13 ≤ m.v 74 → m.v 74 ≤ m.v 69 → ¬ m.v 13 ≤ m.v 69 → False := neg_trans

theorem c6335 (m : Model) : m.v 13 ≤ m.v 74 → m.v 74 ≤ m.v 76 → ¬ m.v 13 ≤ m.v 76 → False := neg_trans

theorem c6337 (m : Model) : m.v 13 ≤ m.v 74 → m.v 74 ≤ m.v 83 → ¬ m.v 13 ≤ m.v 83 → False := neg_trans

theorem c6347 (m : Model) : m.v 13 ≤ m.v 75 → m.v 75 ≤ m.v 12 → ¬ m.v 13 ≤ m.v 12 → False := neg_trans

theorem c6349 (m : Model) : m.v 13 ≤ m.v 75 → m.v 75 ≤ m.v 19 → ¬ m.v 13 ≤ m.v 19 → False := neg_trans

theorem c6353 (m : Model) : m.v 13 ≤ m.v 75 → m.v 75 ≤ m.v 33 → ¬ m.v 13 ≤ m.v 33 → False := neg_trans

theorem c6357 (m : Model) : m.v 13 ≤ m.v 75 → m.v 75 ≤ m.v 68 → ¬ m.v 13 ≤ m.v 68 → False := neg_trans

theorem c6358 (m : Model) : m.v 13 ≤ m.v 75 → m.v 75 ≤ m.v 69 → ¬ m.v 13 ≤ m.v 69 → False := neg_trans

theorem c6360 (m : Model) : m.v 13 ≤ m.v 75 → m.v 75 ≤ m.v 76 → ¬ m.v 13 ≤ m.v 76 → False := neg_trans

theorem c6371 (m : Model) : m.v 13 ≤ m.v 76 → m.v 76 ≤ m.v 11 → ¬ m.v 13 ≤ m.v 11 → False := neg_trans

theorem c6388 (m : Model) : m.v 13 ≤ m.v 76 → m.v 76 ≤ m.v 90 → ¬ m.v 13 ≤ m.v 90 → False := neg_trans

theorem c6398 (m : Model) : m.v 13 ≤ m.v 82 → m.v 82 ≤ m.v 12 → ¬ m.v 13 ≤ m.v 12 → False := neg_trans

theorem c6403 (m : Model) : m.v 13 ≤ m.v 82 → m.v 82 ≤ m.v 33 → ¬ m.v 13 ≤ m.v 33 → False := neg_trans

theorem c6406 (m : Model) : m.v 13 ≤ m.v 82 → m.v 82 ≤ m.v 66 → ¬ m.v 13 ≤ m.v 66 → False := neg_trans

theorem c6413 (m : Model) : m.v 13 ≤ m.v 82 → m.v 82 ≤ m.v 83 → ¬ m.v 13 ≤ m.v 83 → False := neg_trans

theorem c6414 (m : Model) : m.v 13 ≤ m.v 82 → m.v 82 ≤ m.v 90 → ¬ m.v 13 ≤ m.v 90 → False := neg_trans

theorem c6423 (m : Model) : m.v 13 ≤ m.v 83 → m.v 83 ≤ m.v 12 → ¬ m.v 13 ≤ m.v 12 → False := neg_trans

theorem c6431 (m : Model) : m.v 13 ≤ m.v 83 → m.v 83 ≤ m.v 66 → ¬ m.v 13 ≤ m.v 66 → False := neg_trans

theorem c6441 (m : Model) : m.v 13 ≤ m.v 83 → m.v 83 ≤ m.v 132 → ¬ m.v 13 ≤ m.v 132 → False := neg_trans

theorem c6443 (m : Model) : m.v 13 ≤ m.v 83 → m.v 83 ≤ m.v 181 → ¬ m.v 13 ≤ m.v 181 → False := neg_trans

theorem c6458 (m : Model) : m.v 13 ≤ m.v 90 → m.v 90 ≤ m.v 67 → ¬ m.v 13 ≤ m.v 67 → False := neg_trans

theorem c6468 (m : Model) : m.v 13 ≤ m.v 90 → m.v 90 ≤ m.v 139 → ¬ m.v 13 ≤ m.v 139 → False := neg_trans

theorem c6469 (m : Model) : m.v 13 ≤ m.v 90 → m.v 90 ≤ m.v 181 → ¬ m.v 13 ≤ m.v 181 → False := neg_trans

theorem c6470 (m : Model) : m.v 13 ≤ m.v 90 → m.v 90 ≤ m.v 188 → ¬ m.v 13 ≤ m.v 188 → False := neg_trans

theorem c6480 (m : Model) : m.v 13 ≤ m.v 125 → m.v 125 ≤ m.v 27 → ¬ m.v 13 ≤ m.v 27 → False := neg_trans

theorem c6481 (m : Model) : m.v 13 ≤ m.v 125 → m.v 125 ≤ m.v 34 → ¬ m.v 13 ≤ m.v 34 → False := neg_trans

theorem c6482 (m : Model) : m.v 13 ≤ m.v 125 → m.v 125 ≤ m.v 41 → ¬ m.v 13 ≤ m.v 41 → False := neg_trans

theorem c6489 (m : Model) : m.v 13 ≤ m.v 125 → m.v 125 ≤ m.v 76 → ¬ m.v 13 ≤ m.v 76 → False := neg_trans

theorem c6490 (m : Model) : m.v 13 ≤ m.v 125 → m.v 125 ≤ m.v 83 → ¬ m.v 13 ≤ m.v 83 → False := neg_trans

theorem c6499 (m : Model) : m.v 13 ≤ m.v 132 → m.v 132 ≤ m.v 17 → ¬ m.v 13 ≤ m.v 17 → False := neg_trans

theorem c6501 (m : Model) : m.v 13 ≤ m.v 132 → m.v 132 ≤ m.v 19 → ¬ m.v 13 ≤ m.v 19 → False := neg_trans

theorem c6503 (m : Model) : m.v 13 ≤ m.v 132 → m.v 132 ≤ m.v 25 → ¬ m.v 13 ≤ m.v 25 → False := neg_trans

theorem c6505 (m : Model) : m.v 13 ≤ m.v 132 → m.v 132 ≤ m.v 33 → ¬ m.v 13 ≤ m.v 33 → False := neg_trans

theorem c6506 (m : Model) : m.v 13 ≤ m.v 132 → m.v 132 ≤ m.v 34 → ¬ m.v 13 ≤ m.v 34 → False := neg_trans

theorem c6508 (m : Model) : m.v 13 ≤ m.v 132 → m.v 132 ≤ m.v 66 → ¬ m.v 13 ≤ m.v 66 → False := neg_trans

theorem c6515 (m : Model) : m.v 13 ≤ m.v 132 → m.v 132 ≤ m.v 83 → ¬ m.v 13 ≤ m.v 83 → False := neg_trans

theorem c6516 (m : Model) : m.v 13 ≤ m.v 132 → m.v 132 ≤ m.v 90 → ¬ m.v 13 ≤ m.v 90 → False := neg_trans

theorem c6518 (m : Model) : m.v 13 ≤ m.v 132 → m.v 132 ≤ m.v 139 → ¬ m.v 13 ≤ m.v 139 → False := neg_trans

theorem c6519 (m : Model) : m.v 13 ≤ m.v 132 → m.v 132 ≤ m.v 181 → ¬ m.v 13 ≤ m.v 181 → False := neg_trans

theorem c6524 (m : Model) : m.v 13 ≤ m.v 139 → m.v 139 ≤ m.v 17 → ¬ m.v 13 ≤ m.v 17 → False := neg_trans

theorem c6532 (m : Model) : m.v 13 ≤ m.v 139 → m.v 139 ≤ m.v 41 → ¬ m.v 13 ≤ m.v 41 → False := neg_trans

theorem c6533 (m : Model) : m.v 13 ≤ m.v 139 → m.v 139 ≤ m.v 66 → ¬ m.v 13 ≤ m.v 66 → False := neg_trans

theorem c6534 (m : Model) : m.v 13 ≤ m.v 139 → m.v 139 ≤ m.v 67 → ¬ m.v 13 ≤ m.v 67 → False := neg_trans

theorem c6541 (m : Model) : m.v 13 ≤ m.v 139 → m.v 139 ≤ m.v 90 → ¬ m.v 13 ≤ m.v 90 → False := neg_trans

theorem c6544 (m : Model) : m.v 13 ≤ m.v 139 → m.v 139 ≤ m.v 181 → ¬ m.v 13 ≤ m.v 181 → False := neg_trans

theorem c6545 (m : Model) : m.v 13 ≤ m.v 139 → m.v 139 ≤ m.v 188 → ¬ m.v 13 ≤ m.v 188 → False := neg_trans

theorem c6547 (m : Model) : m.v 13 ≤ m.v 181 → m.v 181 ≤ m.v 10 → ¬ m.v 13 ≤ m.v 10 → False := neg_trans

theorem c6548 (m : Model) : m.v 13 ≤ m.v 181 → m.v 181 ≤ m.v 11 → ¬ m.v 13 ≤ m.v 11 → False := neg_trans

theorem c6549 (m : Model) : m.v 13 ≤ m.v 181 → m.v 181 ≤ m.v 17 → ¬ m.v 13 ≤ m.v 17 → False := neg_trans

theorem c6550 (m : Model) : m.v 13 ≤ m.v 181 → m.v 181 ≤ m.v 18 → ¬ m.v 13 ≤ m.v 18 → False := neg_trans

theorem c6551 (m : Model) : m.v 13 ≤ m.v 181 → m.v 181 ≤ m.v 20 → ¬ m.v 13 ≤ m.v 20 → False := neg_trans

theorem c6557 (m : Model) : m.v 13 ≤ m.v 181 → m.v 181 ≤ m.v 41 → ¬ m.v 13 ≤ m.v 41 → False := neg_trans

theorem c6558 (m : Model) : m.v 13 ≤ m.v 181 → m.v 181 ≤ m.v 66 → ¬ m.v 13 ≤ m.v 66 → False := neg_trans

theorem c6559 (m : Model) : m.v 13 ≤ m.v 181 → m.v 181 ≤ m.v 67 → ¬ m.v 13 ≤ m.v 67 → False := neg_trans

theorem c6560 (m : Model) : m.v 13 ≤ m.v 181 → m.v 181 ≤ m.v 69 → ¬ m.v 13 ≤ m.v 69 → False := neg_trans

theorem c6566 (m : Model) : m.v 13 ≤ m.v 181 → m.v 181 ≤ m.v 90 → ¬ m.v 13 ≤ m.v 90 → False := neg_trans

theorem c6569 (m : Model) : m.v 13 ≤ m.v 181 → m.v 181 ≤ m.v 139 → ¬ m.v 13 ≤ m.v 139 → False := neg_trans

theorem c6570 (m : Model) : m.v 13 ≤ m.v 181 → m.v 181 ≤ m.v 188 → ¬ m.v 13 ≤ m.v 188 → False := neg_trans

theorem c6571 (m : Model) : m.v 13 ≤ m.v 181 → m.v 181 ≤ m.v 237 → ¬ m.v 13 ≤ m.v 237 → False := neg_trans

theorem c6574 (m : Model) : m.v 13 ≤ m.v 188 → m.v 188 ≤ m.v 17 → ¬ m.v 13 ≤ m.v 17 → False := neg_trans

theorem c6575 (m : Model) : m.v 13 ≤ m.v 188 → m.v 188 ≤ m.v 19 → ¬ m.v 13 ≤ m.v 19 → False := neg_trans

theorem c6576 (m : Model) : m.v 13 ≤ m.v 188 → m.v 188 ≤ m.v 20 → ¬ m.v 13 ≤ m.v 20 → False := neg_trans

theorem c6583 (m : Model) : m.v 13 ≤ m.v 188 → m.v 188 ≤ m.v 66 → ¬ m.v 13 ≤ m.v 66 → False := neg_trans

theorem c6585 (m : Model) : m.v 13 ≤ m.v 188 → m.v 188 ≤ m.v 69 → ¬ m.v 13 ≤ m.v 69 → False := neg_trans

theorem c6586 (m : Model) : m.v 13 ≤ m.v 188 → m.v 188 ≤ m.v 74 → ¬ m.v 13 ≤ m.v 74 → False := neg_trans

theorem c6601 (m : Model) : m.v 13 ≤ m.v 237 → m.v 237 ≤ m.v 20 → ¬ m.v 13 ≤ m.v 20 → False := neg_trans

theorem c6604 (m : Model) : m.v 13 ≤ m.v 237 → m.v 237 ≤ m.v 27 → ¬ m.v 13 ≤ m.v 27 → False := neg_trans

theorem c6608 (m : Model) : m.v 13 ≤ m.v 237 → m.v 237 ≤ m.v 67 → ¬ m.v 13 ≤ m.v 67 → False := neg_trans

theorem c6610 (m : Model) : m.v 13 ≤ m.v 237 → m.v 237 ≤ m.v 69 → ¬ m.v 13 ≤ m.v 69 → False := neg_trans

theorem c6611 (m : Model) : m.v 13 ≤ m.v 237 → m.v 237 ≤ m.v 74 → ¬ m.v 13 ≤ m.v 74 → False := neg_trans

theorem c6613 (m : Model) : m.v 13 ≤ m.v 237 → m.v 237 ≤ m.v 76 → ¬ m.v 13 ≤ m.v 76 → False := neg_trans

theorem c6617 (m : Model) : m.v 13 ≤ m.v 237 → m.v 237 ≤ m.v 125 → ¬ m.v 13 ≤ m.v 125 → False := neg_trans

theorem c6626 (m : Model) : m.v 17 ≤ m.v 9 → m.v 9 ≤ m.v 18 → ¬ m.v 17 ≤ m.v 18 → False := neg_trans

theorem c6627 (m : Model) : m.v 17 ≤ m.v 9 → m.v 9 ≤ m.v 19 → ¬ m.v 17 ≤ m.v 19 → False := neg_trans

theorem c6628 (m : Model) : m.v 17 ≤ m.v 9 → m.v 9 ≤ m.v 20 → ¬ m.v 17 ≤ m.v 20 → False := neg_trans

theorem c6629 (m : Model) : m.v 17 ≤ m.v 9 → m.v 9 ≤ m.v 25 → ¬ m.v 17 ≤ m.v 25 → False := neg_trans

theorem c6630 (m : Model) : m.v 17 ≤ m.v 9 → m.v 9 ≤ m.v 26 → ¬ m.v 17 ≤ m.v 26 → False := neg_trans

theorem c6631 (m : Model) : m.v 17 ≤ m.v 9 → m.v 9 ≤ m.v 27 → ¬ m.v 17 ≤ m.v 27 → False := neg_trans

theorem c6632 (m : Model) : m.v 17 ≤ m.v 9 → m.v 9 ≤ m.v 33 → ¬ m.v 17 ≤ m.v 33 → False := neg_trans

theorem c6633 (m : Model) : m.v 17 ≤ m.v 9 → m.v 9 ≤ m.v 34 → ¬ m.v 17 ≤ m.v 34 → False := neg_trans

theorem c6634 (m : Model) : m.v 17 ≤ m.v 9 → m.v 9 ≤ m.v 41 → ¬ m.v 17 ≤ m.v 41 → False := neg_trans

theorem c6642 (m : Model) : m.v 17 ≤ m.v 9 → m.v 9 ≤ m.v 123 → ¬ m.v 17 ≤ m.v 123 → False := neg_trans

theorem c6643 (m : Model) : m.v 17 ≤ m.v 9 → m.v 9 ≤ m.v 124 → ¬ m.v 17 ≤ m.v 124 → False := neg_trans

theorem c6644 (m : Model) : m.v 17 ≤ m.v 9 → m.v 9 ≤ m.v 125 → ¬ m.v 17 ≤ m.v 125 → False := neg_trans

theorem c6645 (m : Model) : m.v 17 ≤ m.v 9 → m.v 9 ≤ m.v 131 → ¬ m.v 17 ≤ m.v 131 → False := neg_trans

theorem c6646 (m : Model) : m.v 17 ≤ m.v 9 → m.v 9 ≤ m.v 132 → ¬ m.v 17 ≤ m.v 132 → False := neg_trans

theorem c6647 (m : Model) : m.v 17 ≤ m.v 9 → m.v 9 ≤ m.v 139 → ¬ m.v 17 ≤ m.v 139 → False := neg_trans

theorem c6650 (m : Model) : m.v 17 ≤ m.v 10 → m.v 10 ≤ m.v 12 → ¬ m.v 17 ≤ m.v 12 → False := neg_trans

theorem c6651 (m : Model) : m.v 17 ≤ m.v 10 → m.v 10 ≤ m.v 13 → ¬ m.v 17 ≤ m.v 13 → False := neg_trans

theorem c6652 (m : Model) : m.v 17 ≤ m.v 10 → m.v 10 ≤ m.v 18 → ¬ m.v 17 ≤ m.v 18 → False := neg_trans

theorem c6653 (m : Model) : m.v 17 ≤ m.v 10 → m.v 10 ≤ m.v 19 → ¬ m.v 17 ≤ m.v 19 → False := neg_trans

theorem c6654 (m : Model) : m.v 17 ≤ m.v 10 → m.v 10 ≤ m.v 20 → ¬ m.v 17 ≤ m.v 20 → False := neg_trans

theorem c6659 (m : Model) : m.v 17 ≤ m.v 10 → m.v 10 ≤ m.v 34 → ¬ m.v 17 ≤ m.v 34 → False := neg_trans

theorem c6663 (m : Model) : m.v 17 ≤ m.v 10 → m.v 10 ≤ m.v 68 → ¬ m.v 17 ≤ m.v 68 → False := neg_trans

theorem c6668 (m : Model) : m.v 17 ≤ m.v 10 → m.v 10 ≤ m.v 123 → ¬ m.v 17 ≤ m.v 123 → False := neg_trans

theorem c6669 (m : Model) : m.v 17 ≤ m.v 10 → m.v 10 ≤ m.v 124 → ¬ m.v 17 ≤ m.v 124 → False := neg_trans

theorem c6670 (m : Model) : m.v 17 ≤ m.v 10 → m.v 10 ≤ m.v 125 → ¬ m.v 17 ≤ m.v 125 → False := neg_trans

theorem c6671 (m : Model) : m.v 17 ≤ m.v 10 → m.v 10 ≤ m.v 180 → ¬ m.v 17 ≤ m.v 180 → False := neg_trans

theorem c6672 (m : Model) : m.v 17 ≤ m.v 10 → m.v 10 ≤ m.v 181 → ¬ m.v 17 ≤ m.v 181 → False := neg_trans

theorem c6673 (m : Model) : m.v 17 ≤ m.v 10 → m.v 10 ≤ m.v 188 → ¬ m.v 17 ≤ m.v 188 → False := neg_trans

theorem c6676 (m : Model) : m.v 17 ≤ m.v 11 → m.v 11 ≤ m.v 12 → ¬ m.v 17 ≤ m.v 12 → False := neg_trans

theorem c6677 (m : Model) : m.v 17 ≤ m.v 11 → m.v 11 ≤ m.v 13 → ¬ m.v 17 ≤ m.v 13 → False := neg_trans

theorem c6679 (m : Model) : m.v 17 ≤ m.v 11 → m.v 11 ≤ m.v 19 → ¬ m.v 17 ≤ m.v 19 → False := neg_trans

theorem c6680 (m : Model) : m.v 17 ≤ m.v 11 → m.v 11 ≤ m.v 20 → ¬ m.v 17 ≤ m.v 20 → False := neg_trans

theorem c6682 (m : Model) : m.v 17 ≤ m.v 11 → m.v 11 ≤ m.v 26 → ¬ m.v 17 ≤ m.v 26 → False := neg_trans

theorem c6683 (m : Model) : m.v 17 ≤ m.v 11 → m.v 11 ≤ m.v 27 → ¬ m.v 17 ≤ m.v 27 → False := neg_trans

theorem c6684 (m : Model) : m.v 17 ≤ m.v 11 → m.v 11 ≤ m.v 33 → ¬ m.v 17 ≤ m.v 33 → False := neg_trans

theorem c6685 (m : Model) : m.v 17 ≤ m.v 11 → m.v 11 ≤ m.v 34 → ¬ m.v 17 ≤ m.v 34 → False := neg_trans

theorem c6686 (m : Model) : m.v 17 ≤ m.v 11 → m.v 11 ≤ m.v 41 → ¬ m.v 17 ≤ m.v 41 → False := neg_trans

theorem c6687 (m : Model) : m.v 17 ≤ m.v 11 → m.v 11 ≤ m.v 66 → ¬ m.v 17 ≤ m.v 66 → False := neg_trans

theorem c6689 (m : Model) : m.v 17 ≤ m.v 11 → m.v 11 ≤ m.v 68 → ¬ m.v 17 ≤ m.v 68 → False := neg_trans

theorem c6690 (m : Model) : m.v 17 ≤ m.v 11 → m.v 11 ≤ m.v 69 → ¬ m.v 17 ≤ m.v 69 → False := neg_trans

theorem c6692 (m : Model) : m.v 17 ≤ m.v 11 → m.v 11 ≤ m.v 75 → ¬ m.v 17 ≤ m.v 75 → False := neg_trans

theorem c6693 (m : Model) : m.v 17 ≤ m.v 11 → m.v 11 ≤ m.v 76 → ¬ m.v 17 ≤ m.v 76 → False := neg_trans

theorem c6695 (m : Model) : m.v 17 ≤ m.v 11 → m.v 11 ≤ m.v 131 → ¬ m.v 17 ≤ m.v 131 → False := neg_trans

theorem c6696 (m : Model) : m.v 17 ≤ m.v 11 → m.v 11 ≤ m.v 132 → ¬ m.v 17 ≤ m.v 132 → False := neg_trans

theorem c6697 (m : Model) : m.v 17 ≤ m.v 11 → m.v 11 ≤ m.v 180 → ¬ m.v 17 ≤ m.v 180 → False := neg_trans

theorem c6698 (m : Model) : m.v 17 ≤ m.v 11 → m.v 11 ≤ m.v 181 → ¬ m.v 17 ≤ m.v 181 → False := neg_trans

theorem c6701 (m : Model) : m.v 17 ≤ m.v 12 → m.v 12 ≤ m.v 11 → ¬ m.v 17 ≤ m.v 11 → False := neg_trans

theorem c6702 (m : Model) : m.v 17 ≤ m.v 12 → m.v 12 ≤ m.v 13 → ¬ m.v 17 ≤ m.v 13 → False := neg_trans

theorem c6703 (m : Model) : m.v 17 ≤ m.v 12 → m.v 12 ≤ m.v 18 → ¬ m.v 17 ≤ m.v 18 → False := neg_trans

theorem c6705 (m : Model) : m.v 17 ≤ m.v 12 → m.v 12 ≤ m.v 20 → ¬ m.v 17 ≤ m.v 20 → False := neg_trans

theorem c6706 (m : Model) : m.v 17 ≤ m.v 12 → m.v 12 ≤ m.v 25 → ¬ m.v 17 ≤ m.v 25 → False := neg_trans

theorem c6708 (m : Model) : m.v 17 ≤ m.v 12 → m.v 12 ≤ m.v 27 → ¬ m.v 17 ≤ m.v 27 → False := neg_trans

theorem c6709 (m : Model) : m.v 17 ≤ m.v 12 → m.v 12 ≤ m.v 33 → ¬ m.v 17 ≤ m.v 33 → False := neg_trans

theorem c6710 (m : Model) : m.v 17 ≤ m.v 12 → m.v 12 ≤ m.v 34 → ¬ m.v 17 ≤ m.v 34 → False := neg_trans

theorem c6711 (m : Model) : m.v 17 ≤ m.v 12 → m.v 12 ≤ m.v 41 → ¬ m.v 17 ≤ m.v 41 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
