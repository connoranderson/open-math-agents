import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c19002 (m : Model) : m.v 76 ≤ m.v 25 → m.v 25 ≤ m.v 66 → ¬ m.v 76 ≤ m.v 66 → False := neg_trans

theorem c19003 (m : Model) : m.v 76 ≤ m.v 25 → m.v 25 ≤ m.v 67 → ¬ m.v 76 ≤ m.v 67 → False := neg_trans

theorem c19004 (m : Model) : m.v 76 ≤ m.v 25 → m.v 25 ≤ m.v 74 → ¬ m.v 76 ≤ m.v 74 → False := neg_trans

theorem c19005 (m : Model) : m.v 76 ≤ m.v 25 → m.v 25 ≤ m.v 75 → ¬ m.v 76 ≤ m.v 75 → False := neg_trans

theorem c19006 (m : Model) : m.v 76 ≤ m.v 25 → m.v 25 ≤ m.v 82 → ¬ m.v 76 ≤ m.v 82 → False := neg_trans

theorem c19009 (m : Model) : m.v 76 ≤ m.v 25 → m.v 25 ≤ m.v 124 → ¬ m.v 76 ≤ m.v 124 → False := neg_trans

theorem c19010 (m : Model) : m.v 76 ≤ m.v 25 → m.v 25 ≤ m.v 125 → ¬ m.v 76 ≤ m.v 125 → False := neg_trans

theorem c19024 (m : Model) : m.v 76 ≤ m.v 26 → m.v 26 ≤ m.v 27 → ¬ m.v 76 ≤ m.v 27 → False := neg_trans

theorem c19027 (m : Model) : m.v 76 ≤ m.v 26 → m.v 26 ≤ m.v 66 → ¬ m.v 76 ≤ m.v 66 → False := neg_trans

theorem c19028 (m : Model) : m.v 76 ≤ m.v 26 → m.v 26 ≤ m.v 68 → ¬ m.v 76 ≤ m.v 68 → False := neg_trans

theorem c19029 (m : Model) : m.v 76 ≤ m.v 26 → m.v 26 ≤ m.v 74 → ¬ m.v 76 ≤ m.v 74 → False := neg_trans

theorem c19031 (m : Model) : m.v 76 ≤ m.v 26 → m.v 26 ≤ m.v 82 → ¬ m.v 76 ≤ m.v 82 → False := neg_trans

theorem c19035 (m : Model) : m.v 76 ≤ m.v 26 → m.v 26 ≤ m.v 125 → ¬ m.v 76 ≤ m.v 125 → False := neg_trans

theorem c19043 (m : Model) : m.v 76 ≤ m.v 27 → m.v 27 ≤ m.v 11 → ¬ m.v 76 ≤ m.v 11 → False := neg_trans

theorem c19044 (m : Model) : m.v 76 ≤ m.v 27 → m.v 27 ≤ m.v 12 → ¬ m.v 76 ≤ m.v 12 → False := neg_trans

theorem c19046 (m : Model) : m.v 76 ≤ m.v 27 → m.v 27 ≤ m.v 17 → ¬ m.v 76 ≤ m.v 17 → False := neg_trans

theorem c19047 (m : Model) : m.v 76 ≤ m.v 27 → m.v 27 ≤ m.v 20 → ¬ m.v 76 ≤ m.v 20 → False := neg_trans

theorem c19050 (m : Model) : m.v 76 ≤ m.v 27 → m.v 27 ≤ m.v 34 → ¬ m.v 76 ≤ m.v 34 → False := neg_trans

theorem c19051 (m : Model) : m.v 76 ≤ m.v 27 → m.v 27 ≤ m.v 41 → ¬ m.v 76 ≤ m.v 41 → False := neg_trans

theorem c19052 (m : Model) : m.v 76 ≤ m.v 27 → m.v 27 ≤ m.v 66 → ¬ m.v 76 ≤ m.v 66 → False := neg_trans

theorem c19053 (m : Model) : m.v 76 ≤ m.v 27 → m.v 27 ≤ m.v 69 → ¬ m.v 76 ≤ m.v 69 → False := neg_trans

theorem c19054 (m : Model) : m.v 76 ≤ m.v 27 → m.v 27 ≤ m.v 74 → ¬ m.v 76 ≤ m.v 74 → False := neg_trans

theorem c19055 (m : Model) : m.v 76 ≤ m.v 27 → m.v 27 ≤ m.v 75 → ¬ m.v 76 ≤ m.v 75 → False := neg_trans

theorem c19056 (m : Model) : m.v 76 ≤ m.v 27 → m.v 27 ≤ m.v 83 → ¬ m.v 76 ≤ m.v 83 → False := neg_trans

theorem c19063 (m : Model) : m.v 76 ≤ m.v 27 → m.v 27 ≤ m.v 180 → ¬ m.v 76 ≤ m.v 180 → False := neg_trans

theorem c19077 (m : Model) : m.v 76 ≤ m.v 34 → m.v 34 ≤ m.v 41 → ¬ m.v 76 ≤ m.v 41 → False := neg_trans

theorem c19079 (m : Model) : m.v 76 ≤ m.v 34 → m.v 34 ≤ m.v 69 → ¬ m.v 76 ≤ m.v 69 → False := neg_trans

theorem c19085 (m : Model) : m.v 76 ≤ m.v 34 → m.v 34 ≤ m.v 125 → ¬ m.v 76 ≤ m.v 125 → False := neg_trans

theorem c19087 (m : Model) : m.v 76 ≤ m.v 34 → m.v 34 ≤ m.v 139 → ¬ m.v 76 ≤ m.v 139 → False := neg_trans

theorem c19088 (m : Model) : m.v 76 ≤ m.v 34 → m.v 34 ≤ m.v 180 → ¬ m.v 76 ≤ m.v 180 → False := neg_trans

theorem c19104 (m : Model) : m.v 76 ≤ m.v 41 → m.v 41 ≤ m.v 69 → ¬ m.v 76 ≤ m.v 69 → False := neg_trans

theorem c19110 (m : Model) : m.v 76 ≤ m.v 41 → m.v 41 ≤ m.v 125 → ¬ m.v 76 ≤ m.v 125 → False := neg_trans

theorem c19113 (m : Model) : m.v 76 ≤ m.v 41 → m.v 41 ≤ m.v 180 → ¬ m.v 76 ≤ m.v 180 → False := neg_trans

theorem c19114 (m : Model) : m.v 76 ≤ m.v 41 → m.v 41 ≤ m.v 181 → ¬ m.v 76 ≤ m.v 181 → False := neg_trans

theorem c19118 (m : Model) : m.v 76 ≤ m.v 66 → m.v 66 ≤ m.v 10 → ¬ m.v 76 ≤ m.v 10 → False := neg_trans

theorem c19124 (m : Model) : m.v 76 ≤ m.v 66 → m.v 66 ≤ m.v 25 → ¬ m.v 76 ≤ m.v 25 → False := neg_trans

theorem c19125 (m : Model) : m.v 76 ≤ m.v 66 → m.v 66 ≤ m.v 26 → ¬ m.v 76 ≤ m.v 26 → False := neg_trans

theorem c19132 (m : Model) : m.v 76 ≤ m.v 66 → m.v 66 ≤ m.v 82 → ¬ m.v 76 ≤ m.v 82 → False := neg_trans

theorem c19143 (m : Model) : m.v 76 ≤ m.v 67 → m.v 67 ≤ m.v 9 → ¬ m.v 76 ≤ m.v 9 → False := neg_trans

theorem c19145 (m : Model) : m.v 76 ≤ m.v 67 → m.v 67 ≤ m.v 11 → ¬ m.v 76 ≤ m.v 11 → False := neg_trans

theorem c19150 (m : Model) : m.v 76 ≤ m.v 67 → m.v 67 ≤ m.v 25 → ¬ m.v 76 ≤ m.v 25 → False := neg_trans

theorem c19151 (m : Model) : m.v 76 ≤ m.v 67 → m.v 67 ≤ m.v 34 → ¬ m.v 76 ≤ m.v 34 → False := neg_trans

theorem c19152 (m : Model) : m.v 76 ≤ m.v 67 → m.v 67 ≤ m.v 66 → ¬ m.v 76 ≤ m.v 66 → False := neg_trans

theorem c19153 (m : Model) : m.v 76 ≤ m.v 67 → m.v 67 ≤ m.v 68 → ¬ m.v 76 ≤ m.v 68 → False := neg_trans

theorem c19154 (m : Model) : m.v 76 ≤ m.v 67 → m.v 67 ≤ m.v 69 → ¬ m.v 76 ≤ m.v 69 → False := neg_trans

theorem c19157 (m : Model) : m.v 76 ≤ m.v 67 → m.v 67 ≤ m.v 82 → ¬ m.v 76 ≤ m.v 82 → False := neg_trans

theorem c19162 (m : Model) : m.v 76 ≤ m.v 67 → m.v 67 ≤ m.v 125 → ¬ m.v 76 ≤ m.v 125 → False := neg_trans

theorem c19175 (m : Model) : m.v 76 ≤ m.v 68 → m.v 68 ≤ m.v 26 → ¬ m.v 76 ≤ m.v 26 → False := neg_trans

theorem c19177 (m : Model) : m.v 76 ≤ m.v 68 → m.v 68 ≤ m.v 66 → ¬ m.v 76 ≤ m.v 66 → False := neg_trans

theorem c19179 (m : Model) : m.v 76 ≤ m.v 68 → m.v 68 ≤ m.v 69 → ¬ m.v 76 ≤ m.v 69 → False := neg_trans

theorem c19182 (m : Model) : m.v 76 ≤ m.v 68 → m.v 68 ≤ m.v 82 → ¬ m.v 76 ≤ m.v 82 → False := neg_trans

theorem c19187 (m : Model) : m.v 76 ≤ m.v 68 → m.v 68 ≤ m.v 125 → ¬ m.v 76 ≤ m.v 125 → False := neg_trans

theorem c19188 (m : Model) : m.v 76 ≤ m.v 68 → m.v 68 ≤ m.v 132 → ¬ m.v 76 ≤ m.v 132 → False := neg_trans

theorem c19196 (m : Model) : m.v 76 ≤ m.v 69 → m.v 69 ≤ m.v 12 → ¬ m.v 76 ≤ m.v 12 → False := neg_trans

theorem c19201 (m : Model) : m.v 76 ≤ m.v 69 → m.v 69 ≤ m.v 34 → ¬ m.v 76 ≤ m.v 34 → False := neg_trans

theorem c19204 (m : Model) : m.v 76 ≤ m.v 69 → m.v 69 ≤ m.v 67 → ¬ m.v 76 ≤ m.v 67 → False := neg_trans

theorem c19208 (m : Model) : m.v 76 ≤ m.v 69 → m.v 69 ≤ m.v 82 → ¬ m.v 76 ≤ m.v 82 → False := neg_trans

theorem c19239 (m : Model) : m.v 76 ≤ m.v 74 → m.v 74 ≤ m.v 125 → ¬ m.v 76 ≤ m.v 125 → False := neg_trans

theorem c19261 (m : Model) : m.v 76 ≤ m.v 75 → m.v 75 ≤ m.v 83 → ¬ m.v 76 ≤ m.v 83 → False := neg_trans

theorem c19276 (m : Model) : m.v 76 ≤ m.v 82 → m.v 82 ≤ m.v 25 → ¬ m.v 76 ≤ m.v 25 → False := neg_trans

theorem c19277 (m : Model) : m.v 76 ≤ m.v 82 → m.v 82 ≤ m.v 26 → ¬ m.v 76 ≤ m.v 26 → False := neg_trans

theorem c19280 (m : Model) : m.v 76 ≤ m.v 82 → m.v 82 ≤ m.v 66 → ¬ m.v 76 ≤ m.v 66 → False := neg_trans

theorem c19282 (m : Model) : m.v 76 ≤ m.v 82 → m.v 82 ≤ m.v 68 → ¬ m.v 76 ≤ m.v 68 → False := neg_trans

theorem c19283 (m : Model) : m.v 76 ≤ m.v 82 → m.v 82 ≤ m.v 69 → ¬ m.v 76 ≤ m.v 69 → False := neg_trans

theorem c19284 (m : Model) : m.v 76 ≤ m.v 82 → m.v 82 ≤ m.v 74 → ¬ m.v 76 ≤ m.v 74 → False := neg_trans

theorem c19285 (m : Model) : m.v 76 ≤ m.v 82 → m.v 82 ≤ m.v 75 → ¬ m.v 76 ≤ m.v 75 → False := neg_trans

theorem c19286 (m : Model) : m.v 76 ≤ m.v 82 → m.v 82 ≤ m.v 83 → ¬ m.v 76 ≤ m.v 83 → False := neg_trans

theorem c19292 (m : Model) : m.v 76 ≤ m.v 82 → m.v 82 ≤ m.v 180 → ¬ m.v 76 ≤ m.v 180 → False := neg_trans

theorem c19297 (m : Model) : m.v 76 ≤ m.v 83 → m.v 83 ≤ m.v 10 → ¬ m.v 76 ≤ m.v 10 → False := neg_trans

theorem c19302 (m : Model) : m.v 76 ≤ m.v 83 → m.v 83 ≤ m.v 25 → ¬ m.v 76 ≤ m.v 25 → False := neg_trans

theorem c19303 (m : Model) : m.v 76 ≤ m.v 83 → m.v 83 ≤ m.v 27 → ¬ m.v 76 ≤ m.v 27 → False := neg_trans

theorem c19304 (m : Model) : m.v 76 ≤ m.v 83 → m.v 83 ≤ m.v 34 → ¬ m.v 76 ≤ m.v 34 → False := neg_trans

theorem c19306 (m : Model) : m.v 76 ≤ m.v 83 → m.v 83 ≤ m.v 66 → ¬ m.v 76 ≤ m.v 66 → False := neg_trans

theorem c19307 (m : Model) : m.v 76 ≤ m.v 83 → m.v 83 ≤ m.v 67 → ¬ m.v 76 ≤ m.v 67 → False := neg_trans

theorem c19308 (m : Model) : m.v 76 ≤ m.v 83 → m.v 83 ≤ m.v 68 → ¬ m.v 76 ≤ m.v 68 → False := neg_trans

theorem c19311 (m : Model) : m.v 76 ≤ m.v 83 → m.v 83 ≤ m.v 75 → ¬ m.v 76 ≤ m.v 75 → False := neg_trans

theorem c19314 (m : Model) : m.v 76 ≤ m.v 83 → m.v 83 ≤ m.v 123 → ¬ m.v 76 ≤ m.v 123 → False := neg_trans

theorem c19315 (m : Model) : m.v 76 ≤ m.v 83 → m.v 83 ≤ m.v 125 → ¬ m.v 76 ≤ m.v 125 → False := neg_trans

theorem c19316 (m : Model) : m.v 76 ≤ m.v 83 → m.v 83 ≤ m.v 132 → ¬ m.v 76 ≤ m.v 132 → False := neg_trans

theorem c19318 (m : Model) : m.v 76 ≤ m.v 83 → m.v 83 ≤ m.v 180 → ¬ m.v 76 ≤ m.v 180 → False := neg_trans

theorem c19323 (m : Model) : m.v 76 ≤ m.v 90 → m.v 90 ≤ m.v 10 → ¬ m.v 76 ≤ m.v 10 → False := neg_trans

theorem c19329 (m : Model) : m.v 76 ≤ m.v 90 → m.v 90 ≤ m.v 27 → ¬ m.v 76 ≤ m.v 27 → False := neg_trans

theorem c19331 (m : Model) : m.v 76 ≤ m.v 90 → m.v 90 ≤ m.v 41 → ¬ m.v 76 ≤ m.v 41 → False := neg_trans

theorem c19332 (m : Model) : m.v 76 ≤ m.v 90 → m.v 90 ≤ m.v 66 → ¬ m.v 76 ≤ m.v 66 → False := neg_trans

theorem c19336 (m : Model) : m.v 76 ≤ m.v 90 → m.v 90 ≤ m.v 74 → ¬ m.v 76 ≤ m.v 74 → False := neg_trans

theorem c19341 (m : Model) : m.v 76 ≤ m.v 90 → m.v 90 ≤ m.v 125 → ¬ m.v 76 ≤ m.v 125 → False := neg_trans

theorem c19343 (m : Model) : m.v 76 ≤ m.v 90 → m.v 90 ≤ m.v 139 → ¬ m.v 76 ≤ m.v 139 → False := neg_trans

theorem c19360 (m : Model) : m.v 76 ≤ m.v 123 → m.v 123 ≤ m.v 69 → ¬ m.v 76 ≤ m.v 69 → False := neg_trans

theorem c19361 (m : Model) : m.v 76 ≤ m.v 123 → m.v 123 ≤ m.v 74 → ¬ m.v 76 ≤ m.v 74 → False := neg_trans

theorem c19363 (m : Model) : m.v 76 ≤ m.v 123 → m.v 123 ≤ m.v 82 → ¬ m.v 76 ≤ m.v 82 → False := neg_trans

theorem c19365 (m : Model) : m.v 76 ≤ m.v 123 → m.v 123 ≤ m.v 124 → ¬ m.v 76 ≤ m.v 124 → False := neg_trans

theorem c19374 (m : Model) : m.v 76 ≤ m.v 124 → m.v 124 ≤ m.v 10 → ¬ m.v 76 ≤ m.v 10 → False := neg_trans

theorem c19380 (m : Model) : m.v 76 ≤ m.v 124 → m.v 124 ≤ m.v 27 → ¬ m.v 76 ≤ m.v 27 → False := neg_trans

theorem c19385 (m : Model) : m.v 76 ≤ m.v 124 → m.v 124 ≤ m.v 69 → ¬ m.v 76 ≤ m.v 69 → False := neg_trans

theorem c19387 (m : Model) : m.v 76 ≤ m.v 124 → m.v 124 ≤ m.v 75 → ¬ m.v 76 ≤ m.v 75 → False := neg_trans

theorem c19391 (m : Model) : m.v 76 ≤ m.v 124 → m.v 124 ≤ m.v 125 → ¬ m.v 76 ≤ m.v 125 → False := neg_trans

theorem c19399 (m : Model) : m.v 76 ≤ m.v 125 → m.v 125 ≤ m.v 10 → ¬ m.v 76 ≤ m.v 10 → False := neg_trans

theorem c19400 (m : Model) : m.v 76 ≤ m.v 125 → m.v 125 ≤ m.v 13 → ¬ m.v 76 ≤ m.v 13 → False := neg_trans

theorem c19406 (m : Model) : m.v 76 ≤ m.v 125 → m.v 125 ≤ m.v 34 → ¬ m.v 76 ≤ m.v 34 → False := neg_trans

theorem c19407 (m : Model) : m.v 76 ≤ m.v 125 → m.v 125 ≤ m.v 41 → ¬ m.v 76 ≤ m.v 41 → False := neg_trans

theorem c19412 (m : Model) : m.v 76 ≤ m.v 125 → m.v 125 ≤ m.v 74 → ¬ m.v 76 ≤ m.v 74 → False := neg_trans

theorem c19429 (m : Model) : m.v 76 ≤ m.v 132 → m.v 132 ≤ m.v 25 → ¬ m.v 76 ≤ m.v 25 → False := neg_trans

theorem c19432 (m : Model) : m.v 76 ≤ m.v 132 → m.v 132 ≤ m.v 41 → ¬ m.v 76 ≤ m.v 41 → False := neg_trans

theorem c19433 (m : Model) : m.v 76 ≤ m.v 132 → m.v 132 ≤ m.v 66 → ¬ m.v 76 ≤ m.v 66 → False := neg_trans

theorem c19435 (m : Model) : m.v 76 ≤ m.v 132 → m.v 132 ≤ m.v 68 → ¬ m.v 76 ≤ m.v 68 → False := neg_trans

theorem c19437 (m : Model) : m.v 76 ≤ m.v 132 → m.v 132 ≤ m.v 74 → ¬ m.v 76 ≤ m.v 74 → False := neg_trans

theorem c19438 (m : Model) : m.v 76 ≤ m.v 132 → m.v 132 ≤ m.v 82 → ¬ m.v 76 ≤ m.v 82 → False := neg_trans

theorem c19439 (m : Model) : m.v 76 ≤ m.v 132 → m.v 132 ≤ m.v 83 → ¬ m.v 76 ≤ m.v 83 → False := neg_trans

theorem c19443 (m : Model) : m.v 76 ≤ m.v 132 → m.v 132 ≤ m.v 125 → ¬ m.v 76 ≤ m.v 125 → False := neg_trans

theorem c19453 (m : Model) : m.v 76 ≤ m.v 139 → m.v 139 ≤ m.v 20 → ¬ m.v 76 ≤ m.v 20 → False := neg_trans

theorem c19457 (m : Model) : m.v 76 ≤ m.v 139 → m.v 139 ≤ m.v 41 → ¬ m.v 76 ≤ m.v 41 → False := neg_trans

theorem c19458 (m : Model) : m.v 76 ≤ m.v 139 → m.v 139 ≤ m.v 66 → ¬ m.v 76 ≤ m.v 66 → False := neg_trans

theorem c19480 (m : Model) : m.v 76 ≤ m.v 180 → m.v 180 ≤ m.v 27 → ¬ m.v 76 ≤ m.v 27 → False := neg_trans

theorem c19482 (m : Model) : m.v 76 ≤ m.v 180 → m.v 180 ≤ m.v 41 → ¬ m.v 76 ≤ m.v 41 → False := neg_trans

theorem c19486 (m : Model) : m.v 76 ≤ m.v 180 → m.v 180 ≤ m.v 74 → ¬ m.v 76 ≤ m.v 74 → False := neg_trans

theorem c19487 (m : Model) : m.v 76 ≤ m.v 180 → m.v 180 ≤ m.v 75 → ¬ m.v 76 ≤ m.v 75 → False := neg_trans

theorem c19490 (m : Model) : m.v 76 ≤ m.v 180 → m.v 180 ≤ m.v 90 → ¬ m.v 76 ≤ m.v 90 → False := neg_trans

theorem c19493 (m : Model) : m.v 76 ≤ m.v 180 → m.v 180 ≤ m.v 125 → ¬ m.v 76 ≤ m.v 125 → False := neg_trans

theorem c19496 (m : Model) : m.v 76 ≤ m.v 180 → m.v 180 ≤ m.v 181 → ¬ m.v 76 ≤ m.v 181 → False := neg_trans

theorem c19499 (m : Model) : m.v 76 ≤ m.v 181 → m.v 181 ≤ m.v 10 → ¬ m.v 76 ≤ m.v 10 → False := neg_trans

theorem c19501 (m : Model) : m.v 76 ≤ m.v 181 → m.v 181 ≤ m.v 13 → ¬ m.v 76 ≤ m.v 13 → False := neg_trans

theorem c19509 (m : Model) : m.v 76 ≤ m.v 181 → m.v 181 ≤ m.v 66 → ¬ m.v 76 ≤ m.v 66 → False := neg_trans

theorem c19513 (m : Model) : m.v 76 ≤ m.v 181 → m.v 181 ≤ m.v 75 → ¬ m.v 76 ≤ m.v 75 → False := neg_trans

theorem c19525 (m : Model) : m.v 76 ≤ m.v 188 → m.v 188 ≤ m.v 10 → ¬ m.v 76 ≤ m.v 10 → False := neg_trans

theorem c19535 (m : Model) : m.v 76 ≤ m.v 188 → m.v 188 ≤ m.v 66 → ¬ m.v 76 ≤ m.v 66 → False := neg_trans

theorem c19603 (m : Model) : m.v 82 ≤ m.v 10 → m.v 10 ≤ m.v 12 → ¬ m.v 82 ≤ m.v 12 → False := neg_trans

theorem c19614 (m : Model) : m.v 82 ≤ m.v 10 → m.v 10 ≤ m.v 68 → ¬ m.v 82 ≤ m.v 68 → False := neg_trans

theorem c19623 (m : Model) : m.v 82 ≤ m.v 10 → m.v 10 ≤ m.v 180 → ¬ m.v 82 ≤ m.v 180 → False := neg_trans

theorem c19649 (m : Model) : m.v 82 ≤ m.v 11 → m.v 11 ≤ m.v 180 → ¬ m.v 82 ≤ m.v 180 → False := neg_trans

theorem c19653 (m : Model) : m.v 82 ≤ m.v 12 → m.v 12 ≤ m.v 10 → ¬ m.v 82 ≤ m.v 10 → False := neg_trans

theorem c19655 (m : Model) : m.v 82 ≤ m.v 12 → m.v 12 ≤ m.v 13 → ¬ m.v 82 ≤ m.v 13 → False := neg_trans

theorem c19664 (m : Model) : m.v 82 ≤ m.v 12 → m.v 12 ≤ m.v 67 → ¬ m.v 82 ≤ m.v 67 → False := neg_trans

theorem c19672 (m : Model) : m.v 82 ≤ m.v 12 → m.v 12 ≤ m.v 124 → ¬ m.v 82 ≤ m.v 124 → False := neg_trans

theorem c19675 (m : Model) : m.v 82 ≤ m.v 12 → m.v 12 ≤ m.v 180 → ¬ m.v 82 ≤ m.v 180 → False := neg_trans

theorem c19679 (m : Model) : m.v 82 ≤ m.v 13 → m.v 13 ≤ m.v 10 → ¬ m.v 82 ≤ m.v 10 → False := neg_trans

theorem c19689 (m : Model) : m.v 82 ≤ m.v 13 → m.v 13 ≤ m.v 66 → ¬ m.v 82 ≤ m.v 66 → False := neg_trans

theorem c19690 (m : Model) : m.v 82 ≤ m.v 13 → m.v 13 ≤ m.v 67 → ¬ m.v 82 ≤ m.v 67 → False := neg_trans

theorem c19694 (m : Model) : m.v 82 ≤ m.v 13 → m.v 13 ≤ m.v 75 → ¬ m.v 82 ≤ m.v 75 → False := neg_trans

theorem c19706 (m : Model) : m.v 82 ≤ m.v 18 → m.v 18 ≤ m.v 12 → ¬ m.v 82 ≤ m.v 12 → False := neg_trans

theorem c19710 (m : Model) : m.v 82 ≤ m.v 18 → m.v 18 ≤ m.v 26 → ¬ m.v 82 ≤ m.v 26 → False := neg_trans

theorem c19711 (m : Model) : m.v 82 ≤ m.v 18 → m.v 18 ≤ m.v 33 → ¬ m.v 82 ≤ m.v 33 → False := neg_trans

theorem c19714 (m : Model) : m.v 82 ≤ m.v 18 → m.v 18 ≤ m.v 66 → ¬ m.v 82 ≤ m.v 66 → False := neg_trans

theorem c19716 (m : Model) : m.v 82 ≤ m.v 18 → m.v 18 ≤ m.v 68 → ¬ m.v 82 ≤ m.v 68 → False := neg_trans

theorem c19721 (m : Model) : m.v 82 ≤ m.v 18 → m.v 18 ≤ m.v 124 → ¬ m.v 82 ≤ m.v 124 → False := neg_trans

theorem c19725 (m : Model) : m.v 82 ≤ m.v 18 → m.v 18 ≤ m.v 180 → ¬ m.v 82 ≤ m.v 180 → False := neg_trans

theorem c19731 (m : Model) : m.v 82 ≤ m.v 19 → m.v 19 ≤ m.v 12 → ¬ m.v 82 ≤ m.v 12 → False := neg_trans

theorem c19733 (m : Model) : m.v 82 ≤ m.v 19 → m.v 19 ≤ m.v 18 → ¬ m.v 82 ≤ m.v 18 → False := neg_trans

theorem c19734 (m : Model) : m.v 82 ≤ m.v 19 → m.v 19 ≤ m.v 25 → ¬ m.v 82 ≤ m.v 25 → False := neg_trans

theorem c19736 (m : Model) : m.v 82 ≤ m.v 19 → m.v 19 ≤ m.v 33 → ¬ m.v 82 ≤ m.v 33 → False := neg_trans

theorem c19739 (m : Model) : m.v 82 ≤ m.v 19 → m.v 19 ≤ m.v 66 → ¬ m.v 82 ≤ m.v 66 → False := neg_trans

theorem c19740 (m : Model) : m.v 82 ≤ m.v 19 → m.v 19 ≤ m.v 67 → ¬ m.v 82 ≤ m.v 67 → False := neg_trans

theorem c19742 (m : Model) : m.v 82 ≤ m.v 19 → m.v 19 ≤ m.v 69 → ¬ m.v 82 ≤ m.v 69 → False := neg_trans

theorem c19745 (m : Model) : m.v 82 ≤ m.v 19 → m.v 19 ≤ m.v 123 → ¬ m.v 82 ≤ m.v 123 → False := neg_trans

theorem c19746 (m : Model) : m.v 82 ≤ m.v 19 → m.v 19 ≤ m.v 124 → ¬ m.v 82 ≤ m.v 124 → False := neg_trans

theorem c19750 (m : Model) : m.v 82 ≤ m.v 19 → m.v 19 ≤ m.v 180 → ¬ m.v 82 ≤ m.v 180 → False := neg_trans

theorem c19758 (m : Model) : m.v 82 ≤ m.v 25 → m.v 25 ≤ m.v 18 → ¬ m.v 82 ≤ m.v 18 → False := neg_trans

theorem c19760 (m : Model) : m.v 82 ≤ m.v 25 → m.v 25 ≤ m.v 26 → ¬ m.v 82 ≤ m.v 26 → False := neg_trans

theorem c19761 (m : Model) : m.v 82 ≤ m.v 25 → m.v 25 ≤ m.v 33 → ¬ m.v 82 ≤ m.v 33 → False := neg_trans

theorem c19762 (m : Model) : m.v 82 ≤ m.v 25 → m.v 25 ≤ m.v 34 → ¬ m.v 82 ≤ m.v 34 → False := neg_trans

theorem c19765 (m : Model) : m.v 82 ≤ m.v 25 → m.v 25 ≤ m.v 67 → ¬ m.v 82 ≤ m.v 67 → False := neg_trans

theorem c19767 (m : Model) : m.v 82 ≤ m.v 25 → m.v 25 ≤ m.v 75 → ¬ m.v 82 ≤ m.v 75 → False := neg_trans

theorem c19768 (m : Model) : m.v 82 ≤ m.v 25 → m.v 25 ≤ m.v 76 → ¬ m.v 82 ≤ m.v 76 → False := neg_trans

theorem c19771 (m : Model) : m.v 82 ≤ m.v 25 → m.v 25 ≤ m.v 124 → ¬ m.v 82 ≤ m.v 124 → False := neg_trans

theorem c19772 (m : Model) : m.v 82 ≤ m.v 25 → m.v 25 ≤ m.v 131 → ¬ m.v 82 ≤ m.v 131 → False := neg_trans

theorem c19783 (m : Model) : m.v 82 ≤ m.v 26 → m.v 26 ≤ m.v 18 → ¬ m.v 82 ≤ m.v 18 → False := neg_trans

theorem c19785 (m : Model) : m.v 82 ≤ m.v 26 → m.v 26 ≤ m.v 25 → ¬ m.v 82 ≤ m.v 25 → False := neg_trans

theorem c19786 (m : Model) : m.v 82 ≤ m.v 26 → m.v 26 ≤ m.v 33 → ¬ m.v 82 ≤ m.v 33 → False := neg_trans

theorem c19789 (m : Model) : m.v 82 ≤ m.v 26 → m.v 26 ≤ m.v 66 → ¬ m.v 82 ≤ m.v 66 → False := neg_trans

theorem c19790 (m : Model) : m.v 82 ≤ m.v 26 → m.v 26 ≤ m.v 68 → ¬ m.v 82 ≤ m.v 68 → False := neg_trans

theorem c19792 (m : Model) : m.v 82 ≤ m.v 26 → m.v 26 ≤ m.v 75 → ¬ m.v 82 ≤ m.v 75 → False := neg_trans

theorem c19793 (m : Model) : m.v 82 ≤ m.v 26 → m.v 26 ≤ m.v 76 → ¬ m.v 82 ≤ m.v 76 → False := neg_trans

theorem c19795 (m : Model) : m.v 82 ≤ m.v 26 → m.v 26 ≤ m.v 123 → ¬ m.v 82 ≤ m.v 123 → False := neg_trans

theorem c19796 (m : Model) : m.v 82 ≤ m.v 26 → m.v 26 ≤ m.v 124 → ¬ m.v 82 ≤ m.v 124 → False := neg_trans

theorem c19797 (m : Model) : m.v 82 ≤ m.v 26 → m.v 26 ≤ m.v 131 → ¬ m.v 82 ≤ m.v 131 → False := neg_trans

theorem c19800 (m : Model) : m.v 82 ≤ m.v 26 → m.v 26 ≤ m.v 181 → ¬ m.v 82 ≤ m.v 181 → False := neg_trans

theorem c19802 (m : Model) : m.v 82 ≤ m.v 26 → m.v 26 ≤ m.v 237 → ¬ m.v 82 ≤ m.v 237 → False := neg_trans

theorem c19807 (m : Model) : m.v 82 ≤ m.v 33 → m.v 33 ≤ m.v 13 → ¬ m.v 82 ≤ m.v 13 → False := neg_trans

theorem c19808 (m : Model) : m.v 82 ≤ m.v 33 → m.v 33 ≤ m.v 18 → ¬ m.v 82 ≤ m.v 18 → False := neg_trans

theorem c19809 (m : Model) : m.v 82 ≤ m.v 33 → m.v 33 ≤ m.v 19 → ¬ m.v 82 ≤ m.v 19 → False := neg_trans

theorem c19811 (m : Model) : m.v 82 ≤ m.v 33 → m.v 33 ≤ m.v 26 → ¬ m.v 82 ≤ m.v 26 → False := neg_trans

theorem c19812 (m : Model) : m.v 82 ≤ m.v 33 → m.v 33 ≤ m.v 34 → ¬ m.v 82 ≤ m.v 34 → False := neg_trans

theorem c19813 (m : Model) : m.v 82 ≤ m.v 33 → m.v 33 ≤ m.v 41 → ¬ m.v 82 ≤ m.v 41 → False := neg_trans

theorem c19814 (m : Model) : m.v 82 ≤ m.v 33 → m.v 33 ≤ m.v 67 → ¬ m.v 82 ≤ m.v 67 → False := neg_trans

theorem c19815 (m : Model) : m.v 82 ≤ m.v 33 → m.v 33 ≤ m.v 68 → ¬ m.v 82 ≤ m.v 68 → False := neg_trans

theorem c19816 (m : Model) : m.v 82 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 82 ≤ m.v 74 → False := neg_trans

theorem c19817 (m : Model) : m.v 82 ≤ m.v 33 → m.v 33 ≤ m.v 75 → ¬ m.v 82 ≤ m.v 75 → False := neg_trans

theorem c19820 (m : Model) : m.v 82 ≤ m.v 33 → m.v 33 ≤ m.v 123 → ¬ m.v 82 ≤ m.v 123 → False := neg_trans

theorem c19821 (m : Model) : m.v 82 ≤ m.v 33 → m.v 33 ≤ m.v 124 → ¬ m.v 82 ≤ m.v 124 → False := neg_trans

theorem c19836 (m : Model) : m.v 82 ≤ m.v 34 → m.v 34 ≤ m.v 25 → ¬ m.v 82 ≤ m.v 25 → False := neg_trans

theorem c19839 (m : Model) : m.v 82 ≤ m.v 34 → m.v 34 ≤ m.v 41 → ¬ m.v 82 ≤ m.v 41 → False := neg_trans

theorem c19846 (m : Model) : m.v 82 ≤ m.v 34 → m.v 34 ≤ m.v 123 → ¬ m.v 82 ≤ m.v 123 → False := neg_trans

theorem c19847 (m : Model) : m.v 82 ≤ m.v 34 → m.v 34 ≤ m.v 131 → ¬ m.v 82 ≤ m.v 131 → False := neg_trans

theorem c19871 (m : Model) : m.v 82 ≤ m.v 41 → m.v 41 ≤ m.v 124 → ¬ m.v 82 ≤ m.v 124 → False := neg_trans

theorem c19872 (m : Model) : m.v 82 ≤ m.v 41 → m.v 41 ≤ m.v 131 → ¬ m.v 82 ≤ m.v 131 → False := neg_trans

theorem c19881 (m : Model) : m.v 82 ≤ m.v 66 → m.v 66 ≤ m.v 11 → ¬ m.v 82 ≤ m.v 11 → False := neg_trans

theorem c19882 (m : Model) : m.v 82 ≤ m.v 66 → m.v 66 ≤ m.v 12 → ¬ m.v 82 ≤ m.v 12 → False := neg_trans

theorem c19884 (m : Model) : m.v 82 ≤ m.v 66 → m.v 66 ≤ m.v 18 → ¬ m.v 82 ≤ m.v 18 → False := neg_trans

theorem c19888 (m : Model) : m.v 82 ≤ m.v 66 → m.v 66 ≤ m.v 67 → ¬ m.v 82 ≤ m.v 67 → False := neg_trans

theorem c19898 (m : Model) : m.v 82 ≤ m.v 66 → m.v 66 ≤ m.v 131 → ¬ m.v 82 ≤ m.v 131 → False := neg_trans

theorem c19901 (m : Model) : m.v 82 ≤ m.v 66 → m.v 66 ≤ m.v 180 → ¬ m.v 82 ≤ m.v 180 → False := neg_trans

theorem c19927 (m : Model) : m.v 82 ≤ m.v 67 → m.v 67 ≤ m.v 180 → ¬ m.v 82 ≤ m.v 180 → False := neg_trans

theorem c19937 (m : Model) : m.v 82 ≤ m.v 68 → m.v 68 ≤ m.v 26 → ¬ m.v 82 ≤ m.v 26 → False := neg_trans

theorem c19940 (m : Model) : m.v 82 ≤ m.v 68 → m.v 68 ≤ m.v 66 → ¬ m.v 82 ≤ m.v 66 → False := neg_trans

theorem c19942 (m : Model) : m.v 82 ≤ m.v 68 → m.v 68 ≤ m.v 69 → ¬ m.v 82 ≤ m.v 69 → False := neg_trans

theorem c19943 (m : Model) : m.v 82 ≤ m.v 68 → m.v 68 ≤ m.v 74 → ¬ m.v 82 ≤ m.v 74 → False := neg_trans

theorem c19945 (m : Model) : m.v 82 ≤ m.v 68 → m.v 68 ≤ m.v 76 → ¬ m.v 82 ≤ m.v 76 → False := neg_trans

theorem c19947 (m : Model) : m.v 82 ≤ m.v 68 → m.v 68 ≤ m.v 90 → ¬ m.v 82 ≤ m.v 90 → False := neg_trans

theorem c19953 (m : Model) : m.v 82 ≤ m.v 68 → m.v 68 ≤ m.v 180 → ¬ m.v 82 ≤ m.v 180 → False := neg_trans

theorem c19959 (m : Model) : m.v 82 ≤ m.v 69 → m.v 69 ≤ m.v 12 → ¬ m.v 82 ≤ m.v 12 → False := neg_trans

theorem c19965 (m : Model) : m.v 82 ≤ m.v 69 → m.v 69 ≤ m.v 66 → ¬ m.v 82 ≤ m.v 66 → False := neg_trans

theorem c19968 (m : Model) : m.v 82 ≤ m.v 69 → m.v 69 ≤ m.v 74 → ¬ m.v 82 ≤ m.v 74 → False := neg_trans

theorem c19969 (m : Model) : m.v 82 ≤ m.v 69 → m.v 69 ≤ m.v 75 → ¬ m.v 82 ≤ m.v 75 → False := neg_trans

theorem c19973 (m : Model) : m.v 82 ≤ m.v 69 → m.v 69 ≤ m.v 123 → ¬ m.v 82 ≤ m.v 123 → False := neg_trans

theorem c19975 (m : Model) : m.v 82 ≤ m.v 69 → m.v 69 ≤ m.v 131 → ¬ m.v 82 ≤ m.v 131 → False := neg_trans

theorem c19996 (m : Model) : m.v 82 ≤ m.v 74 → m.v 74 ≤ m.v 76 → ¬ m.v 82 ≤ m.v 76 → False := neg_trans

theorem c19998 (m : Model) : m.v 82 ≤ m.v 74 → m.v 74 ≤ m.v 90 → ¬ m.v 82 ≤ m.v 90 → False := neg_trans

theorem c20015 (m : Model) : m.v 82 ≤ m.v 75 → m.v 75 ≤ m.v 33 → ¬ m.v 82 ≤ m.v 33 → False := neg_trans

theorem c20023 (m : Model) : m.v 82 ≤ m.v 75 → m.v 75 ≤ m.v 83 → ¬ m.v 82 ≤ m.v 83 → False := neg_trans

theorem c20027 (m : Model) : m.v 82 ≤ m.v 75 → m.v 75 ≤ m.v 131 → ¬ m.v 82 ≤ m.v 131 → False := neg_trans

theorem c20036 (m : Model) : m.v 82 ≤ m.v 76 → m.v 76 ≤ m.v 12 → ¬ m.v 82 ≤ m.v 12 → False := neg_trans

theorem c20038 (m : Model) : m.v 82 ≤ m.v 76 → m.v 76 ≤ m.v 25 → ¬ m.v 82 ≤ m.v 25 → False := neg_trans

theorem c20039 (m : Model) : m.v 82 ≤ m.v 76 → m.v 76 ≤ m.v 26 → ¬ m.v 82 ≤ m.v 26 → False := neg_trans

theorem c20042 (m : Model) : m.v 82 ≤ m.v 76 → m.v 76 ≤ m.v 66 → ¬ m.v 82 ≤ m.v 66 → False := neg_trans

theorem c20043 (m : Model) : m.v 82 ≤ m.v 76 → m.v 76 ≤ m.v 67 → ¬ m.v 82 ≤ m.v 67 → False := neg_trans

theorem c20044 (m : Model) : m.v 82 ≤ m.v 76 → m.v 76 ≤ m.v 68 → ¬ m.v 82 ≤ m.v 68 → False := neg_trans

theorem c20045 (m : Model) : m.v 82 ≤ m.v 76 → m.v 76 ≤ m.v 69 → ¬ m.v 82 ≤ m.v 69 → False := neg_trans

theorem c20050 (m : Model) : m.v 82 ≤ m.v 76 → m.v 76 ≤ m.v 123 → ¬ m.v 82 ≤ m.v 123 → False := neg_trans

theorem c20054 (m : Model) : m.v 82 ≤ m.v 76 → m.v 76 ≤ m.v 180 → ¬ m.v 82 ≤ m.v 180 → False := neg_trans

theorem c20062 (m : Model) : m.v 82 ≤ m.v 83 → m.v 83 ≤ m.v 13 → ¬ m.v 82 ≤ m.v 13 → False := neg_trans

theorem c20066 (m : Model) : m.v 82 ≤ m.v 83 → m.v 83 ≤ m.v 34 → ¬ m.v 82 ≤ m.v 34 → False := neg_trans

theorem c20068 (m : Model) : m.v 82 ≤ m.v 83 → m.v 83 ≤ m.v 66 → ¬ m.v 82 ≤ m.v 66 → False := neg_trans

theorem c20070 (m : Model) : m.v 82 ≤ m.v 83 → m.v 83 ≤ m.v 68 → ¬ m.v 82 ≤ m.v 68 → False := neg_trans

theorem c20073 (m : Model) : m.v 82 ≤ m.v 83 → m.v 83 ≤ m.v 75 → ¬ m.v 82 ≤ m.v 75 → False := neg_trans

theorem c20076 (m : Model) : m.v 82 ≤ m.v 83 → m.v 83 ≤ m.v 123 → ¬ m.v 82 ≤ m.v 123 → False := neg_trans

theorem c20077 (m : Model) : m.v 82 ≤ m.v 83 → m.v 83 ≤ m.v 131 → ¬ m.v 82 ≤ m.v 131 → False := neg_trans

theorem c20078 (m : Model) : m.v 82 ≤ m.v 83 → m.v 83 ≤ m.v 132 → ¬ m.v 82 ≤ m.v 132 → False := neg_trans

theorem c20080 (m : Model) : m.v 82 ≤ m.v 83 → m.v 83 ≤ m.v 180 → ¬ m.v 82 ≤ m.v 180 → False := neg_trans

theorem c20087 (m : Model) : m.v 82 ≤ m.v 90 → m.v 90 ≤ m.v 12 → ¬ m.v 82 ≤ m.v 12 → False := neg_trans

theorem c20088 (m : Model) : m.v 82 ≤ m.v 90 → m.v 90 ≤ m.v 13 → ¬ m.v 82 ≤ m.v 13 → False := neg_trans

theorem c20093 (m : Model) : m.v 82 ≤ m.v 90 → m.v 90 ≤ m.v 41 → ¬ m.v 82 ≤ m.v 41 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
