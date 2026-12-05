import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c21000 (m : Model) : m.v 83 ≤ m.v 180 → m.v 180 ≤ m.v 12 → ¬ m.v 83 ≤ m.v 12 → False := neg_trans

theorem c21001 (m : Model) : m.v 83 ≤ m.v 180 → m.v 180 ≤ m.v 18 → ¬ m.v 83 ≤ m.v 18 → False := neg_trans

theorem c21003 (m : Model) : m.v 83 ≤ m.v 180 → m.v 180 ≤ m.v 27 → ¬ m.v 83 ≤ m.v 27 → False := neg_trans

theorem c21004 (m : Model) : m.v 83 ≤ m.v 180 → m.v 180 ≤ m.v 33 → ¬ m.v 83 ≤ m.v 33 → False := neg_trans

theorem c21005 (m : Model) : m.v 83 ≤ m.v 180 → m.v 180 ≤ m.v 34 → ¬ m.v 83 ≤ m.v 34 → False := neg_trans

theorem c21006 (m : Model) : m.v 83 ≤ m.v 180 → m.v 180 ≤ m.v 41 → ¬ m.v 83 ≤ m.v 41 → False := neg_trans

theorem c21007 (m : Model) : m.v 83 ≤ m.v 180 → m.v 180 ≤ m.v 66 → ¬ m.v 83 ≤ m.v 66 → False := neg_trans

theorem c21008 (m : Model) : m.v 83 ≤ m.v 180 → m.v 180 ≤ m.v 67 → ¬ m.v 83 ≤ m.v 67 → False := neg_trans

theorem c21009 (m : Model) : m.v 83 ≤ m.v 180 → m.v 180 ≤ m.v 68 → ¬ m.v 83 ≤ m.v 68 → False := neg_trans

theorem c21010 (m : Model) : m.v 83 ≤ m.v 180 → m.v 180 ≤ m.v 74 → ¬ m.v 83 ≤ m.v 74 → False := neg_trans

theorem c21012 (m : Model) : m.v 83 ≤ m.v 180 → m.v 180 ≤ m.v 76 → ¬ m.v 83 ≤ m.v 76 → False := neg_trans

theorem c21013 (m : Model) : m.v 83 ≤ m.v 180 → m.v 180 ≤ m.v 82 → ¬ m.v 83 ≤ m.v 82 → False := neg_trans

theorem c21016 (m : Model) : m.v 83 ≤ m.v 180 → m.v 180 ≤ m.v 125 → ¬ m.v 83 ≤ m.v 125 → False := neg_trans

theorem c21018 (m : Model) : m.v 83 ≤ m.v 180 → m.v 180 ≤ m.v 132 → ¬ m.v 83 ≤ m.v 132 → False := neg_trans

theorem c21020 (m : Model) : m.v 83 ≤ m.v 180 → m.v 180 ≤ m.v 181 → ¬ m.v 83 ≤ m.v 181 → False := neg_trans

theorem c21021 (m : Model) : m.v 83 ≤ m.v 180 → m.v 180 ≤ m.v 188 → ¬ m.v 83 ≤ m.v 188 → False := neg_trans

theorem c21022 (m : Model) : m.v 83 ≤ m.v 180 → m.v 180 ≤ m.v 237 → ¬ m.v 83 ≤ m.v 237 → False := neg_trans

theorem c21024 (m : Model) : m.v 83 ≤ m.v 181 → m.v 181 ≤ m.v 11 → ¬ m.v 83 ≤ m.v 11 → False := neg_trans

theorem c21025 (m : Model) : m.v 83 ≤ m.v 181 → m.v 181 ≤ m.v 13 → ¬ m.v 83 ≤ m.v 13 → False := neg_trans

theorem c21026 (m : Model) : m.v 83 ≤ m.v 181 → m.v 181 ≤ m.v 18 → ¬ m.v 83 ≤ m.v 18 → False := neg_trans

theorem c21027 (m : Model) : m.v 83 ≤ m.v 181 → m.v 181 ≤ m.v 20 → ¬ m.v 83 ≤ m.v 20 → False := neg_trans

theorem c21033 (m : Model) : m.v 83 ≤ m.v 181 → m.v 181 ≤ m.v 66 → ¬ m.v 83 ≤ m.v 66 → False := neg_trans

theorem c21039 (m : Model) : m.v 83 ≤ m.v 181 → m.v 181 ≤ m.v 82 → ¬ m.v 83 ≤ m.v 82 → False := neg_trans

theorem c21047 (m : Model) : m.v 83 ≤ m.v 181 → m.v 181 ≤ m.v 188 → ¬ m.v 83 ≤ m.v 188 → False := neg_trans

theorem c21048 (m : Model) : m.v 83 ≤ m.v 181 → m.v 181 ≤ m.v 237 → ¬ m.v 83 ≤ m.v 237 → False := neg_trans

theorem c21050 (m : Model) : m.v 83 ≤ m.v 188 → m.v 188 ≤ m.v 12 → ¬ m.v 83 ≤ m.v 12 → False := neg_trans

theorem c21051 (m : Model) : m.v 83 ≤ m.v 188 → m.v 188 ≤ m.v 13 → ¬ m.v 83 ≤ m.v 13 → False := neg_trans

theorem c21052 (m : Model) : m.v 83 ≤ m.v 188 → m.v 188 ≤ m.v 20 → ¬ m.v 83 ≤ m.v 20 → False := neg_trans

theorem c21053 (m : Model) : m.v 83 ≤ m.v 188 → m.v 188 ≤ m.v 25 → ¬ m.v 83 ≤ m.v 25 → False := neg_trans

theorem c21056 (m : Model) : m.v 83 ≤ m.v 188 → m.v 188 ≤ m.v 34 → ¬ m.v 83 ≤ m.v 34 → False := neg_trans

theorem c21058 (m : Model) : m.v 83 ≤ m.v 188 → m.v 188 ≤ m.v 66 → ¬ m.v 83 ≤ m.v 66 → False := neg_trans

theorem c21064 (m : Model) : m.v 83 ≤ m.v 188 → m.v 188 ≤ m.v 82 → ¬ m.v 83 ≤ m.v 82 → False := neg_trans

theorem c21073 (m : Model) : m.v 83 ≤ m.v 188 → m.v 188 ≤ m.v 237 → ¬ m.v 83 ≤ m.v 237 → False := neg_trans

theorem c21074 (m : Model) : m.v 83 ≤ m.v 237 → m.v 237 ≤ m.v 11 → ¬ m.v 83 ≤ m.v 11 → False := neg_trans

theorem c21076 (m : Model) : m.v 83 ≤ m.v 237 → m.v 237 ≤ m.v 13 → ¬ m.v 83 ≤ m.v 13 → False := neg_trans

theorem c21077 (m : Model) : m.v 83 ≤ m.v 237 → m.v 237 ≤ m.v 18 → ¬ m.v 83 ≤ m.v 18 → False := neg_trans

theorem c21078 (m : Model) : m.v 83 ≤ m.v 237 → m.v 237 ≤ m.v 20 → ¬ m.v 83 ≤ m.v 20 → False := neg_trans

theorem c21079 (m : Model) : m.v 83 ≤ m.v 237 → m.v 237 ≤ m.v 25 → ¬ m.v 83 ≤ m.v 25 → False := neg_trans

theorem c21080 (m : Model) : m.v 83 ≤ m.v 237 → m.v 237 ≤ m.v 27 → ¬ m.v 83 ≤ m.v 27 → False := neg_trans

theorem c21110 (m : Model) : m.v 90 ≤ m.v 9 → m.v 9 ≤ m.v 41 → ¬ m.v 90 ≤ m.v 41 → False := neg_trans

theorem c21118 (m : Model) : m.v 90 ≤ m.v 9 → m.v 9 ≤ m.v 82 → ¬ m.v 90 ≤ m.v 82 → False := neg_trans

theorem c21134 (m : Model) : m.v 90 ≤ m.v 10 → m.v 10 ≤ m.v 34 → ¬ m.v 90 ≤ m.v 34 → False := neg_trans

theorem c21135 (m : Model) : m.v 90 ≤ m.v 10 → m.v 10 ≤ m.v 41 → ¬ m.v 90 ≤ m.v 41 → False := neg_trans

theorem c21144 (m : Model) : m.v 90 ≤ m.v 10 → m.v 10 ≤ m.v 83 → ¬ m.v 90 ≤ m.v 83 → False := neg_trans

theorem c21145 (m : Model) : m.v 90 ≤ m.v 10 → m.v 10 ≤ m.v 124 → ¬ m.v 90 ≤ m.v 124 → False := neg_trans

theorem c21147 (m : Model) : m.v 90 ≤ m.v 10 → m.v 10 ≤ m.v 180 → ¬ m.v 90 ≤ m.v 180 → False := neg_trans

theorem c21160 (m : Model) : m.v 90 ≤ m.v 11 → m.v 11 ≤ m.v 41 → ¬ m.v 90 ≤ m.v 41 → False := neg_trans

theorem c21161 (m : Model) : m.v 90 ≤ m.v 11 → m.v 11 ≤ m.v 66 → ¬ m.v 90 ≤ m.v 66 → False := neg_trans

theorem c21172 (m : Model) : m.v 90 ≤ m.v 11 → m.v 11 ≤ m.v 180 → ¬ m.v 90 ≤ m.v 180 → False := neg_trans

theorem c21173 (m : Model) : m.v 90 ≤ m.v 11 → m.v 11 ≤ m.v 181 → ¬ m.v 90 ≤ m.v 181 → False := neg_trans

theorem c21177 (m : Model) : m.v 90 ≤ m.v 12 → m.v 12 ≤ m.v 11 → ¬ m.v 90 ≤ m.v 11 → False := neg_trans

theorem c21186 (m : Model) : m.v 90 ≤ m.v 12 → m.v 12 ≤ m.v 66 → ¬ m.v 90 ≤ m.v 66 → False := neg_trans

theorem c21203 (m : Model) : m.v 90 ≤ m.v 13 → m.v 13 ≤ m.v 11 → ¬ m.v 90 ≤ m.v 11 → False := neg_trans

theorem c21212 (m : Model) : m.v 90 ≤ m.v 13 → m.v 13 ≤ m.v 66 → ¬ m.v 90 ≤ m.v 66 → False := neg_trans

theorem c21214 (m : Model) : m.v 90 ≤ m.v 13 → m.v 13 ≤ m.v 68 → ¬ m.v 90 ≤ m.v 68 → False := neg_trans

theorem c21216 (m : Model) : m.v 90 ≤ m.v 13 → m.v 13 ≤ m.v 74 → ¬ m.v 90 ≤ m.v 74 → False := neg_trans

theorem c21217 (m : Model) : m.v 90 ≤ m.v 13 → m.v 13 ≤ m.v 75 → ¬ m.v 90 ≤ m.v 75 → False := neg_trans

theorem c21219 (m : Model) : m.v 90 ≤ m.v 13 → m.v 13 ≤ m.v 82 → ¬ m.v 90 ≤ m.v 82 → False := neg_trans

theorem c21224 (m : Model) : m.v 90 ≤ m.v 13 → m.v 13 ≤ m.v 181 → ¬ m.v 90 ≤ m.v 181 → False := neg_trans

theorem c21230 (m : Model) : m.v 90 ≤ m.v 19 → m.v 19 ≤ m.v 12 → ¬ m.v 90 ≤ m.v 12 → False := neg_trans

theorem c21232 (m : Model) : m.v 90 ≤ m.v 19 → m.v 19 ≤ m.v 20 → ¬ m.v 90 ≤ m.v 20 → False := neg_trans

theorem c21234 (m : Model) : m.v 90 ≤ m.v 19 → m.v 19 ≤ m.v 27 → ¬ m.v 90 ≤ m.v 27 → False := neg_trans

theorem c21235 (m : Model) : m.v 90 ≤ m.v 19 → m.v 19 ≤ m.v 33 → ¬ m.v 90 ≤ m.v 33 → False := neg_trans

theorem c21236 (m : Model) : m.v 90 ≤ m.v 19 → m.v 19 ≤ m.v 34 → ¬ m.v 90 ≤ m.v 34 → False := neg_trans

theorem c21237 (m : Model) : m.v 90 ≤ m.v 19 → m.v 19 ≤ m.v 41 → ¬ m.v 90 ≤ m.v 41 → False := neg_trans

theorem c21238 (m : Model) : m.v 90 ≤ m.v 19 → m.v 19 ≤ m.v 66 → ¬ m.v 90 ≤ m.v 66 → False := neg_trans

theorem c21239 (m : Model) : m.v 90 ≤ m.v 19 → m.v 19 ≤ m.v 67 → ¬ m.v 90 ≤ m.v 67 → False := neg_trans

theorem c21241 (m : Model) : m.v 90 ≤ m.v 19 → m.v 19 ≤ m.v 69 → ¬ m.v 90 ≤ m.v 69 → False := neg_trans

theorem c21245 (m : Model) : m.v 90 ≤ m.v 19 → m.v 19 ≤ m.v 125 → ¬ m.v 90 ≤ m.v 125 → False := neg_trans

theorem c21247 (m : Model) : m.v 90 ≤ m.v 19 → m.v 19 ≤ m.v 132 → ¬ m.v 90 ≤ m.v 132 → False := neg_trans

theorem c21249 (m : Model) : m.v 90 ≤ m.v 19 → m.v 19 ≤ m.v 180 → ¬ m.v 90 ≤ m.v 180 → False := neg_trans

theorem c21256 (m : Model) : m.v 90 ≤ m.v 20 → m.v 20 ≤ m.v 13 → ¬ m.v 90 ≤ m.v 13 → False := neg_trans

theorem c21261 (m : Model) : m.v 90 ≤ m.v 20 → m.v 20 ≤ m.v 34 → ¬ m.v 90 ≤ m.v 34 → False := neg_trans

theorem c21262 (m : Model) : m.v 90 ≤ m.v 20 → m.v 20 ≤ m.v 41 → ¬ m.v 90 ≤ m.v 41 → False := neg_trans

theorem c21263 (m : Model) : m.v 90 ≤ m.v 20 → m.v 20 ≤ m.v 66 → ¬ m.v 90 ≤ m.v 66 → False := neg_trans

theorem c21274 (m : Model) : m.v 90 ≤ m.v 20 → m.v 20 ≤ m.v 181 → ¬ m.v 90 ≤ m.v 181 → False := neg_trans

theorem c21280 (m : Model) : m.v 90 ≤ m.v 26 → m.v 26 ≤ m.v 12 → ¬ m.v 90 ≤ m.v 12 → False := neg_trans

theorem c21284 (m : Model) : m.v 90 ≤ m.v 26 → m.v 26 ≤ m.v 27 → ¬ m.v 90 ≤ m.v 27 → False := neg_trans

theorem c21286 (m : Model) : m.v 90 ≤ m.v 26 → m.v 26 ≤ m.v 34 → ¬ m.v 90 ≤ m.v 34 → False := neg_trans

theorem c21287 (m : Model) : m.v 90 ≤ m.v 26 → m.v 26 ≤ m.v 41 → ¬ m.v 90 ≤ m.v 41 → False := neg_trans

theorem c21289 (m : Model) : m.v 90 ≤ m.v 26 → m.v 26 ≤ m.v 68 → ¬ m.v 90 ≤ m.v 68 → False := neg_trans

theorem c21290 (m : Model) : m.v 90 ≤ m.v 26 → m.v 26 ≤ m.v 74 → ¬ m.v 90 ≤ m.v 74 → False := neg_trans

theorem c21293 (m : Model) : m.v 90 ≤ m.v 26 → m.v 26 ≤ m.v 82 → ¬ m.v 90 ≤ m.v 82 → False := neg_trans

theorem c21307 (m : Model) : m.v 90 ≤ m.v 27 → m.v 27 ≤ m.v 19 → ¬ m.v 90 ≤ m.v 19 → False := neg_trans

theorem c21308 (m : Model) : m.v 90 ≤ m.v 27 → m.v 27 ≤ m.v 20 → ¬ m.v 90 ≤ m.v 20 → False := neg_trans

theorem c21310 (m : Model) : m.v 90 ≤ m.v 27 → m.v 27 ≤ m.v 33 → ¬ m.v 90 ≤ m.v 33 → False := neg_trans

theorem c21311 (m : Model) : m.v 90 ≤ m.v 27 → m.v 27 ≤ m.v 34 → ¬ m.v 90 ≤ m.v 34 → False := neg_trans

theorem c21312 (m : Model) : m.v 90 ≤ m.v 27 → m.v 27 ≤ m.v 41 → ¬ m.v 90 ≤ m.v 41 → False := neg_trans

theorem c21313 (m : Model) : m.v 90 ≤ m.v 27 → m.v 27 ≤ m.v 66 → ¬ m.v 90 ≤ m.v 66 → False := neg_trans

theorem c21314 (m : Model) : m.v 90 ≤ m.v 27 → m.v 27 ≤ m.v 69 → ¬ m.v 90 ≤ m.v 69 → False := neg_trans

theorem c21315 (m : Model) : m.v 90 ≤ m.v 27 → m.v 27 ≤ m.v 74 → ¬ m.v 90 ≤ m.v 74 → False := neg_trans

theorem c21318 (m : Model) : m.v 90 ≤ m.v 27 → m.v 27 ≤ m.v 83 → ¬ m.v 90 ≤ m.v 83 → False := neg_trans

theorem c21324 (m : Model) : m.v 90 ≤ m.v 27 → m.v 27 ≤ m.v 181 → ¬ m.v 90 ≤ m.v 181 → False := neg_trans

theorem c21326 (m : Model) : m.v 90 ≤ m.v 27 → m.v 27 ≤ m.v 237 → ¬ m.v 90 ≤ m.v 237 → False := neg_trans

theorem c21330 (m : Model) : m.v 90 ≤ m.v 33 → m.v 33 ≤ m.v 12 → ¬ m.v 90 ≤ m.v 12 → False := neg_trans

theorem c21333 (m : Model) : m.v 90 ≤ m.v 33 → m.v 33 ≤ m.v 20 → ¬ m.v 90 ≤ m.v 20 → False := neg_trans

theorem c21335 (m : Model) : m.v 90 ≤ m.v 33 → m.v 33 ≤ m.v 27 → ¬ m.v 90 ≤ m.v 27 → False := neg_trans

theorem c21336 (m : Model) : m.v 90 ≤ m.v 33 → m.v 33 ≤ m.v 34 → ¬ m.v 90 ≤ m.v 34 → False := neg_trans

theorem c21337 (m : Model) : m.v 90 ≤ m.v 33 → m.v 33 ≤ m.v 41 → ¬ m.v 90 ≤ m.v 41 → False := neg_trans

theorem c21341 (m : Model) : m.v 90 ≤ m.v 33 → m.v 33 ≤ m.v 75 → ¬ m.v 90 ≤ m.v 75 → False := neg_trans

theorem c21358 (m : Model) : m.v 90 ≤ m.v 34 → m.v 34 ≤ m.v 20 → ¬ m.v 90 ≤ m.v 20 → False := neg_trans

theorem c21362 (m : Model) : m.v 90 ≤ m.v 34 → m.v 34 ≤ m.v 41 → ¬ m.v 90 ≤ m.v 41 → False := neg_trans

theorem c21364 (m : Model) : m.v 90 ≤ m.v 34 → m.v 34 ≤ m.v 69 → ¬ m.v 90 ≤ m.v 69 → False := neg_trans

theorem c21365 (m : Model) : m.v 90 ≤ m.v 34 → m.v 34 ≤ m.v 74 → ¬ m.v 90 ≤ m.v 74 → False := neg_trans

theorem c21368 (m : Model) : m.v 90 ≤ m.v 34 → m.v 34 ≤ m.v 83 → ¬ m.v 90 ≤ m.v 83 → False := neg_trans

theorem c21372 (m : Model) : m.v 90 ≤ m.v 34 → m.v 34 ≤ m.v 139 → ¬ m.v 90 ≤ m.v 139 → False := neg_trans

theorem c21374 (m : Model) : m.v 90 ≤ m.v 34 → m.v 34 ≤ m.v 181 → ¬ m.v 90 ≤ m.v 181 → False := neg_trans

theorem c21382 (m : Model) : m.v 90 ≤ m.v 41 → m.v 41 ≤ m.v 19 → ¬ m.v 90 ≤ m.v 19 → False := neg_trans

theorem c21383 (m : Model) : m.v 90 ≤ m.v 41 → m.v 41 ≤ m.v 20 → ¬ m.v 90 ≤ m.v 20 → False := neg_trans

theorem c21385 (m : Model) : m.v 90 ≤ m.v 41 → m.v 41 ≤ m.v 27 → ¬ m.v 90 ≤ m.v 27 → False := neg_trans

theorem c21386 (m : Model) : m.v 90 ≤ m.v 41 → m.v 41 ≤ m.v 33 → ¬ m.v 90 ≤ m.v 33 → False := neg_trans

theorem c21387 (m : Model) : m.v 90 ≤ m.v 41 → m.v 41 ≤ m.v 34 → ¬ m.v 90 ≤ m.v 34 → False := neg_trans

theorem c21388 (m : Model) : m.v 90 ≤ m.v 41 → m.v 41 ≤ m.v 68 → ¬ m.v 90 ≤ m.v 68 → False := neg_trans

theorem c21389 (m : Model) : m.v 90 ≤ m.v 41 → m.v 41 ≤ m.v 69 → ¬ m.v 90 ≤ m.v 69 → False := neg_trans

theorem c21390 (m : Model) : m.v 90 ≤ m.v 41 → m.v 41 ≤ m.v 75 → ¬ m.v 90 ≤ m.v 75 → False := neg_trans

theorem c21391 (m : Model) : m.v 90 ≤ m.v 41 → m.v 41 ≤ m.v 76 → ¬ m.v 90 ≤ m.v 76 → False := neg_trans

theorem c21392 (m : Model) : m.v 90 ≤ m.v 41 → m.v 41 ≤ m.v 82 → ¬ m.v 90 ≤ m.v 82 → False := neg_trans

theorem c21393 (m : Model) : m.v 90 ≤ m.v 41 → m.v 41 ≤ m.v 83 → ¬ m.v 90 ≤ m.v 83 → False := neg_trans

theorem c21396 (m : Model) : m.v 90 ≤ m.v 41 → m.v 41 ≤ m.v 131 → ¬ m.v 90 ≤ m.v 131 → False := neg_trans

theorem c21397 (m : Model) : m.v 90 ≤ m.v 41 → m.v 41 ≤ m.v 132 → ¬ m.v 90 ≤ m.v 132 → False := neg_trans

theorem c21399 (m : Model) : m.v 90 ≤ m.v 41 → m.v 41 ≤ m.v 180 → ¬ m.v 90 ≤ m.v 180 → False := neg_trans

theorem c21400 (m : Model) : m.v 90 ≤ m.v 41 → m.v 41 ≤ m.v 181 → ¬ m.v 90 ≤ m.v 181 → False := neg_trans

theorem c21406 (m : Model) : m.v 90 ≤ m.v 66 → m.v 66 ≤ m.v 12 → ¬ m.v 90 ≤ m.v 12 → False := neg_trans

theorem c21407 (m : Model) : m.v 90 ≤ m.v 66 → m.v 66 ≤ m.v 13 → ¬ m.v 90 ≤ m.v 13 → False := neg_trans

theorem c21408 (m : Model) : m.v 90 ≤ m.v 66 → m.v 66 ≤ m.v 19 → ¬ m.v 90 ≤ m.v 19 → False := neg_trans

theorem c21409 (m : Model) : m.v 90 ≤ m.v 66 → m.v 66 ≤ m.v 20 → ¬ m.v 90 ≤ m.v 20 → False := neg_trans

theorem c21410 (m : Model) : m.v 90 ≤ m.v 66 → m.v 66 ≤ m.v 26 → ¬ m.v 90 ≤ m.v 26 → False := neg_trans

theorem c21411 (m : Model) : m.v 90 ≤ m.v 66 → m.v 66 ≤ m.v 27 → ¬ m.v 90 ≤ m.v 27 → False := neg_trans

theorem c21419 (m : Model) : m.v 90 ≤ m.v 66 → m.v 66 ≤ m.v 83 → ¬ m.v 90 ≤ m.v 83 → False := neg_trans

theorem c21426 (m : Model) : m.v 90 ≤ m.v 66 → m.v 66 ≤ m.v 181 → ¬ m.v 90 ≤ m.v 181 → False := neg_trans

theorem c21432 (m : Model) : m.v 90 ≤ m.v 67 → m.v 67 ≤ m.v 13 → ¬ m.v 90 ≤ m.v 13 → False := neg_trans

theorem c21433 (m : Model) : m.v 90 ≤ m.v 67 → m.v 67 ≤ m.v 19 → ¬ m.v 90 ≤ m.v 19 → False := neg_trans

theorem c21435 (m : Model) : m.v 90 ≤ m.v 67 → m.v 67 ≤ m.v 33 → ¬ m.v 90 ≤ m.v 33 → False := neg_trans

theorem c21436 (m : Model) : m.v 90 ≤ m.v 67 → m.v 67 ≤ m.v 34 → ¬ m.v 90 ≤ m.v 34 → False := neg_trans

theorem c21437 (m : Model) : m.v 90 ≤ m.v 67 → m.v 67 ≤ m.v 66 → ¬ m.v 90 ≤ m.v 66 → False := neg_trans

theorem c21438 (m : Model) : m.v 90 ≤ m.v 67 → m.v 67 ≤ m.v 68 → ¬ m.v 90 ≤ m.v 68 → False := neg_trans

theorem c21439 (m : Model) : m.v 90 ≤ m.v 67 → m.v 67 ≤ m.v 69 → ¬ m.v 90 ≤ m.v 69 → False := neg_trans

theorem c21442 (m : Model) : m.v 90 ≤ m.v 67 → m.v 67 ≤ m.v 76 → ¬ m.v 90 ≤ m.v 76 → False := neg_trans

theorem c21444 (m : Model) : m.v 90 ≤ m.v 67 → m.v 67 ≤ m.v 83 → ¬ m.v 90 ≤ m.v 83 → False := neg_trans

theorem c21450 (m : Model) : m.v 90 ≤ m.v 67 → m.v 67 ≤ m.v 180 → ¬ m.v 90 ≤ m.v 180 → False := neg_trans

theorem c21456 (m : Model) : m.v 90 ≤ m.v 68 → m.v 68 ≤ m.v 12 → ¬ m.v 90 ≤ m.v 12 → False := neg_trans

theorem c21458 (m : Model) : m.v 90 ≤ m.v 68 → m.v 68 ≤ m.v 19 → ¬ m.v 90 ≤ m.v 19 → False := neg_trans

theorem c21460 (m : Model) : m.v 90 ≤ m.v 68 → m.v 68 ≤ m.v 26 → ¬ m.v 90 ≤ m.v 26 → False := neg_trans

theorem c21461 (m : Model) : m.v 90 ≤ m.v 68 → m.v 68 ≤ m.v 33 → ¬ m.v 90 ≤ m.v 33 → False := neg_trans

theorem c21463 (m : Model) : m.v 90 ≤ m.v 68 → m.v 68 ≤ m.v 66 → ¬ m.v 90 ≤ m.v 66 → False := neg_trans

theorem c21483 (m : Model) : m.v 90 ≤ m.v 69 → m.v 69 ≤ m.v 13 → ¬ m.v 90 ≤ m.v 13 → False := neg_trans

theorem c21486 (m : Model) : m.v 90 ≤ m.v 69 → m.v 69 ≤ m.v 27 → ¬ m.v 90 ≤ m.v 27 → False := neg_trans

theorem c21490 (m : Model) : m.v 90 ≤ m.v 69 → m.v 69 ≤ m.v 67 → ¬ m.v 90 ≤ m.v 67 → False := neg_trans

theorem c21493 (m : Model) : m.v 90 ≤ m.v 69 → m.v 69 ≤ m.v 75 → ¬ m.v 90 ≤ m.v 75 → False := neg_trans

theorem c21495 (m : Model) : m.v 90 ≤ m.v 69 → m.v 69 ≤ m.v 82 → ¬ m.v 90 ≤ m.v 82 → False := neg_trans

theorem c21502 (m : Model) : m.v 90 ≤ m.v 69 → m.v 69 ≤ m.v 181 → ¬ m.v 90 ≤ m.v 181 → False := neg_trans

theorem c21508 (m : Model) : m.v 90 ≤ m.v 74 → m.v 74 ≤ m.v 12 → ¬ m.v 90 ≤ m.v 12 → False := neg_trans

theorem c21509 (m : Model) : m.v 90 ≤ m.v 74 → m.v 74 ≤ m.v 13 → ¬ m.v 90 ≤ m.v 13 → False := neg_trans

theorem c21515 (m : Model) : m.v 90 ≤ m.v 74 → m.v 74 ≤ m.v 67 → ¬ m.v 90 ≤ m.v 67 → False := neg_trans

theorem c21518 (m : Model) : m.v 90 ≤ m.v 74 → m.v 74 ≤ m.v 75 → ¬ m.v 90 ≤ m.v 75 → False := neg_trans

theorem c21519 (m : Model) : m.v 90 ≤ m.v 74 → m.v 74 ≤ m.v 76 → ¬ m.v 90 ≤ m.v 76 → False := neg_trans

theorem c21521 (m : Model) : m.v 90 ≤ m.v 74 → m.v 74 ≤ m.v 83 → ¬ m.v 90 ≤ m.v 83 → False := neg_trans

theorem c21528 (m : Model) : m.v 90 ≤ m.v 74 → m.v 74 ≤ m.v 188 → ¬ m.v 90 ≤ m.v 188 → False := neg_trans

theorem c21529 (m : Model) : m.v 90 ≤ m.v 74 → m.v 74 ≤ m.v 237 → ¬ m.v 90 ≤ m.v 237 → False := neg_trans

theorem c21581 (m : Model) : m.v 90 ≤ m.v 76 → m.v 76 ≤ m.v 237 → ¬ m.v 90 ≤ m.v 237 → False := neg_trans

theorem c21594 (m : Model) : m.v 90 ≤ m.v 82 → m.v 82 ≤ m.v 68 → ¬ m.v 90 ≤ m.v 68 → False := neg_trans

theorem c21636 (m : Model) : m.v 90 ≤ m.v 124 → m.v 124 ≤ m.v 12 → ¬ m.v 90 ≤ m.v 12 → False := neg_trans

theorem c21638 (m : Model) : m.v 90 ≤ m.v 124 → m.v 124 ≤ m.v 20 → ¬ m.v 90 ≤ m.v 20 → False := neg_trans

theorem c21640 (m : Model) : m.v 90 ≤ m.v 124 → m.v 124 ≤ m.v 27 → ¬ m.v 90 ≤ m.v 27 → False := neg_trans

theorem c21642 (m : Model) : m.v 90 ≤ m.v 124 → m.v 124 ≤ m.v 41 → ¬ m.v 90 ≤ m.v 41 → False := neg_trans

theorem c21645 (m : Model) : m.v 90 ≤ m.v 124 → m.v 124 ≤ m.v 68 → ¬ m.v 90 ≤ m.v 68 → False := neg_trans

theorem c21648 (m : Model) : m.v 90 ≤ m.v 124 → m.v 124 ≤ m.v 75 → ¬ m.v 90 ≤ m.v 75 → False := neg_trans

theorem c21652 (m : Model) : m.v 90 ≤ m.v 124 → m.v 124 ≤ m.v 131 → ¬ m.v 90 ≤ m.v 131 → False := neg_trans

theorem c21653 (m : Model) : m.v 90 ≤ m.v 124 → m.v 124 ≤ m.v 132 → ¬ m.v 90 ≤ m.v 132 → False := neg_trans

theorem c21661 (m : Model) : m.v 90 ≤ m.v 125 → m.v 125 ≤ m.v 13 → ¬ m.v 90 ≤ m.v 13 → False := neg_trans

theorem c21665 (m : Model) : m.v 90 ≤ m.v 125 → m.v 125 ≤ m.v 27 → ¬ m.v 90 ≤ m.v 27 → False := neg_trans

theorem c21666 (m : Model) : m.v 90 ≤ m.v 125 → m.v 125 ≤ m.v 34 → ¬ m.v 90 ≤ m.v 34 → False := neg_trans

theorem c21667 (m : Model) : m.v 90 ≤ m.v 125 → m.v 125 ≤ m.v 41 → ¬ m.v 90 ≤ m.v 41 → False := neg_trans

theorem c21669 (m : Model) : m.v 90 ≤ m.v 125 → m.v 125 ≤ m.v 67 → ¬ m.v 90 ≤ m.v 67 → False := neg_trans

theorem c21670 (m : Model) : m.v 90 ≤ m.v 125 → m.v 125 ≤ m.v 68 → ¬ m.v 90 ≤ m.v 68 → False := neg_trans

theorem c21674 (m : Model) : m.v 90 ≤ m.v 125 → m.v 125 ≤ m.v 76 → ¬ m.v 90 ≤ m.v 76 → False := neg_trans

theorem c21675 (m : Model) : m.v 90 ≤ m.v 125 → m.v 125 ≤ m.v 83 → ¬ m.v 90 ≤ m.v 83 → False := neg_trans

theorem c21678 (m : Model) : m.v 90 ≤ m.v 125 → m.v 125 ≤ m.v 132 → ¬ m.v 90 ≤ m.v 132 → False := neg_trans

theorem c21680 (m : Model) : m.v 90 ≤ m.v 125 → m.v 125 ≤ m.v 180 → ¬ m.v 90 ≤ m.v 180 → False := neg_trans

theorem c21681 (m : Model) : m.v 90 ≤ m.v 125 → m.v 125 ≤ m.v 181 → ¬ m.v 90 ≤ m.v 181 → False := neg_trans

theorem c21686 (m : Model) : m.v 90 ≤ m.v 131 → m.v 131 ≤ m.v 12 → ¬ m.v 90 ≤ m.v 12 → False := neg_trans

theorem c21690 (m : Model) : m.v 90 ≤ m.v 131 → m.v 131 ≤ m.v 33 → ¬ m.v 90 ≤ m.v 33 → False := neg_trans

theorem c21692 (m : Model) : m.v 90 ≤ m.v 131 → m.v 131 ≤ m.v 41 → ¬ m.v 90 ≤ m.v 41 → False := neg_trans

theorem c21693 (m : Model) : m.v 90 ≤ m.v 131 → m.v 131 ≤ m.v 66 → ¬ m.v 90 ≤ m.v 66 → False := neg_trans

theorem c21695 (m : Model) : m.v 90 ≤ m.v 131 → m.v 131 ≤ m.v 68 → ¬ m.v 90 ≤ m.v 68 → False := neg_trans

theorem c21699 (m : Model) : m.v 90 ≤ m.v 131 → m.v 131 ≤ m.v 82 → ¬ m.v 90 ≤ m.v 82 → False := neg_trans

theorem c21705 (m : Model) : m.v 90 ≤ m.v 131 → m.v 131 ≤ m.v 180 → ¬ m.v 90 ≤ m.v 180 → False := neg_trans

theorem c21706 (m : Model) : m.v 90 ≤ m.v 131 → m.v 131 ≤ m.v 181 → ¬ m.v 90 ≤ m.v 181 → False := neg_trans

theorem c21710 (m : Model) : m.v 90 ≤ m.v 132 → m.v 132 ≤ m.v 11 → ¬ m.v 90 ≤ m.v 11 → False := neg_trans

theorem c21711 (m : Model) : m.v 90 ≤ m.v 132 → m.v 132 ≤ m.v 13 → ¬ m.v 90 ≤ m.v 13 → False := neg_trans

theorem c21712 (m : Model) : m.v 90 ≤ m.v 132 → m.v 132 ≤ m.v 19 → ¬ m.v 90 ≤ m.v 19 → False := neg_trans

theorem c21714 (m : Model) : m.v 90 ≤ m.v 132 → m.v 132 ≤ m.v 27 → ¬ m.v 90 ≤ m.v 27 → False := neg_trans

theorem c21715 (m : Model) : m.v 90 ≤ m.v 132 → m.v 132 ≤ m.v 33 → ¬ m.v 90 ≤ m.v 33 → False := neg_trans

theorem c21716 (m : Model) : m.v 90 ≤ m.v 132 → m.v 132 ≤ m.v 34 → ¬ m.v 90 ≤ m.v 34 → False := neg_trans

theorem c21717 (m : Model) : m.v 90 ≤ m.v 132 → m.v 132 ≤ m.v 41 → ¬ m.v 90 ≤ m.v 41 → False := neg_trans

theorem c21718 (m : Model) : m.v 90 ≤ m.v 132 → m.v 132 ≤ m.v 66 → ¬ m.v 90 ≤ m.v 66 → False := neg_trans

theorem c21721 (m : Model) : m.v 90 ≤ m.v 132 → m.v 132 ≤ m.v 69 → ¬ m.v 90 ≤ m.v 69 → False := neg_trans

theorem c21723 (m : Model) : m.v 90 ≤ m.v 132 → m.v 132 ≤ m.v 76 → ¬ m.v 90 ≤ m.v 76 → False := neg_trans

theorem c21725 (m : Model) : m.v 90 ≤ m.v 132 → m.v 132 ≤ m.v 83 → ¬ m.v 90 ≤ m.v 83 → False := neg_trans

theorem c21730 (m : Model) : m.v 90 ≤ m.v 132 → m.v 132 ≤ m.v 180 → ¬ m.v 90 ≤ m.v 180 → False := neg_trans

theorem c21731 (m : Model) : m.v 90 ≤ m.v 132 → m.v 132 ≤ m.v 181 → ¬ m.v 90 ≤ m.v 181 → False := neg_trans

theorem c21735 (m : Model) : m.v 90 ≤ m.v 139 → m.v 139 ≤ m.v 12 → ¬ m.v 90 ≤ m.v 12 → False := neg_trans

theorem c21736 (m : Model) : m.v 90 ≤ m.v 139 → m.v 139 ≤ m.v 13 → ¬ m.v 90 ≤ m.v 13 → False := neg_trans

theorem c21737 (m : Model) : m.v 90 ≤ m.v 139 → m.v 139 ≤ m.v 19 → ¬ m.v 90 ≤ m.v 19 → False := neg_trans

theorem c21739 (m : Model) : m.v 90 ≤ m.v 139 → m.v 139 ≤ m.v 26 → ¬ m.v 90 ≤ m.v 26 → False := neg_trans

theorem c21740 (m : Model) : m.v 90 ≤ m.v 139 → m.v 139 ≤ m.v 27 → ¬ m.v 90 ≤ m.v 27 → False := neg_trans

theorem c21741 (m : Model) : m.v 90 ≤ m.v 139 → m.v 139 ≤ m.v 33 → ¬ m.v 90 ≤ m.v 33 → False := neg_trans

theorem c21742 (m : Model) : m.v 90 ≤ m.v 139 → m.v 139 ≤ m.v 34 → ¬ m.v 90 ≤ m.v 34 → False := neg_trans

theorem c21743 (m : Model) : m.v 90 ≤ m.v 139 → m.v 139 ≤ m.v 41 → ¬ m.v 90 ≤ m.v 41 → False := neg_trans

theorem c21744 (m : Model) : m.v 90 ≤ m.v 139 → m.v 139 ≤ m.v 66 → ¬ m.v 90 ≤ m.v 66 → False := neg_trans

theorem c21745 (m : Model) : m.v 90 ≤ m.v 139 → m.v 139 ≤ m.v 67 → ¬ m.v 90 ≤ m.v 67 → False := neg_trans

theorem c21748 (m : Model) : m.v 90 ≤ m.v 139 → m.v 139 ≤ m.v 75 → ¬ m.v 90 ≤ m.v 75 → False := neg_trans

theorem c21749 (m : Model) : m.v 90 ≤ m.v 139 → m.v 139 ≤ m.v 76 → ¬ m.v 90 ≤ m.v 76 → False := neg_trans

theorem c21750 (m : Model) : m.v 90 ≤ m.v 139 → m.v 139 ≤ m.v 82 → ¬ m.v 90 ≤ m.v 82 → False := neg_trans

theorem c21751 (m : Model) : m.v 90 ≤ m.v 139 → m.v 139 ≤ m.v 83 → ¬ m.v 90 ≤ m.v 83 → False := neg_trans

theorem c21757 (m : Model) : m.v 90 ≤ m.v 139 → m.v 139 ≤ m.v 181 → ¬ m.v 90 ≤ m.v 181 → False := neg_trans

theorem c21760 (m : Model) : m.v 90 ≤ m.v 180 → m.v 180 ≤ m.v 10 → ¬ m.v 90 ≤ m.v 10 → False := neg_trans

theorem c21761 (m : Model) : m.v 90 ≤ m.v 180 → m.v 180 ≤ m.v 11 → ¬ m.v 90 ≤ m.v 11 → False := neg_trans

theorem c21762 (m : Model) : m.v 90 ≤ m.v 180 → m.v 180 ≤ m.v 12 → ¬ m.v 90 ≤ m.v 12 → False := neg_trans

theorem c21763 (m : Model) : m.v 90 ≤ m.v 180 → m.v 180 ≤ m.v 19 → ¬ m.v 90 ≤ m.v 19 → False := neg_trans

theorem c21765 (m : Model) : m.v 90 ≤ m.v 180 → m.v 180 ≤ m.v 27 → ¬ m.v 90 ≤ m.v 27 → False := neg_trans

theorem c21767 (m : Model) : m.v 90 ≤ m.v 180 → m.v 180 ≤ m.v 34 → ¬ m.v 90 ≤ m.v 34 → False := neg_trans

theorem c21768 (m : Model) : m.v 90 ≤ m.v 180 → m.v 180 ≤ m.v 41 → ¬ m.v 90 ≤ m.v 41 → False := neg_trans

theorem c21769 (m : Model) : m.v 90 ≤ m.v 180 → m.v 180 ≤ m.v 66 → ¬ m.v 90 ≤ m.v 66 → False := neg_trans

theorem c21770 (m : Model) : m.v 90 ≤ m.v 180 → m.v 180 ≤ m.v 67 → ¬ m.v 90 ≤ m.v 67 → False := neg_trans

theorem c21771 (m : Model) : m.v 90 ≤ m.v 180 → m.v 180 ≤ m.v 68 → ¬ m.v 90 ≤ m.v 68 → False := neg_trans

theorem c21773 (m : Model) : m.v 90 ≤ m.v 180 → m.v 180 ≤ m.v 75 → ¬ m.v 90 ≤ m.v 75 → False := neg_trans

theorem c21775 (m : Model) : m.v 90 ≤ m.v 180 → m.v 180 ≤ m.v 82 → ¬ m.v 90 ≤ m.v 82 → False := neg_trans

theorem c21776 (m : Model) : m.v 90 ≤ m.v 180 → m.v 180 ≤ m.v 83 → ¬ m.v 90 ≤ m.v 83 → False := neg_trans

theorem c21778 (m : Model) : m.v 90 ≤ m.v 180 → m.v 180 ≤ m.v 125 → ¬ m.v 90 ≤ m.v 125 → False := neg_trans

theorem c21780 (m : Model) : m.v 90 ≤ m.v 180 → m.v 180 ≤ m.v 132 → ¬ m.v 90 ≤ m.v 132 → False := neg_trans

theorem c21781 (m : Model) : m.v 90 ≤ m.v 180 → m.v 180 ≤ m.v 139 → ¬ m.v 90 ≤ m.v 139 → False := neg_trans

theorem c21782 (m : Model) : m.v 90 ≤ m.v 180 → m.v 180 ≤ m.v 181 → ¬ m.v 90 ≤ m.v 181 → False := neg_trans

theorem c21783 (m : Model) : m.v 90 ≤ m.v 180 → m.v 180 ≤ m.v 188 → ¬ m.v 90 ≤ m.v 188 → False := neg_trans

theorem c21785 (m : Model) : m.v 90 ≤ m.v 181 → m.v 181 ≤ m.v 10 → ¬ m.v 90 ≤ m.v 10 → False := neg_trans

theorem c21786 (m : Model) : m.v 90 ≤ m.v 181 → m.v 181 ≤ m.v 11 → ¬ m.v 90 ≤ m.v 11 → False := neg_trans

theorem c21787 (m : Model) : m.v 90 ≤ m.v 181 → m.v 181 ≤ m.v 13 → ¬ m.v 90 ≤ m.v 13 → False := neg_trans

theorem c21789 (m : Model) : m.v 90 ≤ m.v 181 → m.v 181 ≤ m.v 26 → ¬ m.v 90 ≤ m.v 26 → False := neg_trans

theorem c21791 (m : Model) : m.v 90 ≤ m.v 181 → m.v 181 ≤ m.v 33 → ¬ m.v 90 ≤ m.v 33 → False := neg_trans

theorem c21793 (m : Model) : m.v 90 ≤ m.v 181 → m.v 181 ≤ m.v 41 → ¬ m.v 90 ≤ m.v 41 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
