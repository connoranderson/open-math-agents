import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c5147 (m : Model) : m.v 12 ≤ m.v 10 → m.v 10 ≤ m.v 124 → ¬ m.v 12 ≤ m.v 124 → False := neg_trans

theorem c5148 (m : Model) : m.v 12 ≤ m.v 10 → m.v 10 ≤ m.v 180 → ¬ m.v 12 ≤ m.v 180 → False := neg_trans

theorem c5153 (m : Model) : m.v 12 ≤ m.v 11 → m.v 11 ≤ m.v 17 → ¬ m.v 12 ≤ m.v 17 → False := neg_trans

theorem c5155 (m : Model) : m.v 12 ≤ m.v 11 → m.v 11 ≤ m.v 19 → ¬ m.v 12 ≤ m.v 19 → False := neg_trans

theorem c5156 (m : Model) : m.v 12 ≤ m.v 11 → m.v 11 ≤ m.v 20 → ¬ m.v 12 ≤ m.v 20 → False := neg_trans

theorem c5158 (m : Model) : m.v 12 ≤ m.v 11 → m.v 11 ≤ m.v 26 → ¬ m.v 12 ≤ m.v 26 → False := neg_trans

theorem c5159 (m : Model) : m.v 12 ≤ m.v 11 → m.v 11 ≤ m.v 27 → ¬ m.v 12 ≤ m.v 27 → False := neg_trans

theorem c5162 (m : Model) : m.v 12 ≤ m.v 11 → m.v 11 ≤ m.v 41 → ¬ m.v 12 ≤ m.v 41 → False := neg_trans

theorem c5163 (m : Model) : m.v 12 ≤ m.v 11 → m.v 11 ≤ m.v 66 → ¬ m.v 12 ≤ m.v 66 → False := neg_trans

theorem c5165 (m : Model) : m.v 12 ≤ m.v 11 → m.v 11 ≤ m.v 68 → ¬ m.v 12 ≤ m.v 68 → False := neg_trans

theorem c5166 (m : Model) : m.v 12 ≤ m.v 11 → m.v 11 ≤ m.v 69 → ¬ m.v 12 ≤ m.v 69 → False := neg_trans

theorem c5168 (m : Model) : m.v 12 ≤ m.v 11 → m.v 11 ≤ m.v 75 → ¬ m.v 12 ≤ m.v 75 → False := neg_trans

theorem c5169 (m : Model) : m.v 12 ≤ m.v 11 → m.v 11 ≤ m.v 76 → ¬ m.v 12 ≤ m.v 76 → False := neg_trans

theorem c5171 (m : Model) : m.v 12 ≤ m.v 11 → m.v 11 ≤ m.v 83 → ¬ m.v 12 ≤ m.v 83 → False := neg_trans

theorem c5172 (m : Model) : m.v 12 ≤ m.v 11 → m.v 11 ≤ m.v 90 → ¬ m.v 12 ≤ m.v 90 → False := neg_trans

theorem c5173 (m : Model) : m.v 12 ≤ m.v 11 → m.v 11 ≤ m.v 131 → ¬ m.v 12 ≤ m.v 131 → False := neg_trans

theorem c5174 (m : Model) : m.v 12 ≤ m.v 11 → m.v 11 ≤ m.v 180 → ¬ m.v 12 ≤ m.v 180 → False := neg_trans

theorem c5177 (m : Model) : m.v 12 ≤ m.v 13 → m.v 13 ≤ m.v 10 → ¬ m.v 12 ≤ m.v 10 → False := neg_trans

theorem c5179 (m : Model) : m.v 12 ≤ m.v 13 → m.v 13 ≤ m.v 17 → ¬ m.v 12 ≤ m.v 17 → False := neg_trans

theorem c5181 (m : Model) : m.v 12 ≤ m.v 13 → m.v 13 ≤ m.v 19 → ¬ m.v 12 ≤ m.v 19 → False := neg_trans

theorem c5183 (m : Model) : m.v 12 ≤ m.v 13 → m.v 13 ≤ m.v 25 → ¬ m.v 12 ≤ m.v 25 → False := neg_trans

theorem c5184 (m : Model) : m.v 12 ≤ m.v 13 → m.v 13 ≤ m.v 26 → ¬ m.v 12 ≤ m.v 26 → False := neg_trans

theorem c5186 (m : Model) : m.v 12 ≤ m.v 13 → m.v 13 ≤ m.v 33 → ¬ m.v 12 ≤ m.v 33 → False := neg_trans

theorem c5187 (m : Model) : m.v 12 ≤ m.v 13 → m.v 13 ≤ m.v 34 → ¬ m.v 12 ≤ m.v 34 → False := neg_trans

theorem c5189 (m : Model) : m.v 12 ≤ m.v 13 → m.v 13 ≤ m.v 66 → ¬ m.v 12 ≤ m.v 66 → False := neg_trans

theorem c5190 (m : Model) : m.v 12 ≤ m.v 13 → m.v 13 ≤ m.v 67 → ¬ m.v 12 ≤ m.v 67 → False := neg_trans

theorem c5191 (m : Model) : m.v 12 ≤ m.v 13 → m.v 13 ≤ m.v 68 → ¬ m.v 12 ≤ m.v 68 → False := neg_trans

theorem c5194 (m : Model) : m.v 12 ≤ m.v 13 → m.v 13 ≤ m.v 75 → ¬ m.v 12 ≤ m.v 75 → False := neg_trans

theorem c5196 (m : Model) : m.v 12 ≤ m.v 13 → m.v 13 ≤ m.v 82 → ¬ m.v 12 ≤ m.v 82 → False := neg_trans

theorem c5197 (m : Model) : m.v 12 ≤ m.v 13 → m.v 13 ≤ m.v 83 → ¬ m.v 12 ≤ m.v 83 → False := neg_trans

theorem c5202 (m : Model) : m.v 12 ≤ m.v 17 → m.v 17 ≤ m.v 9 → ¬ m.v 12 ≤ m.v 9 → False := neg_trans

theorem c5203 (m : Model) : m.v 12 ≤ m.v 17 → m.v 17 ≤ m.v 10 → ¬ m.v 12 ≤ m.v 10 → False := neg_trans

theorem c5204 (m : Model) : m.v 12 ≤ m.v 17 → m.v 17 ≤ m.v 11 → ¬ m.v 12 ≤ m.v 11 → False := neg_trans

theorem c5205 (m : Model) : m.v 12 ≤ m.v 17 → m.v 17 ≤ m.v 13 → ¬ m.v 12 ≤ m.v 13 → False := neg_trans

theorem c5210 (m : Model) : m.v 12 ≤ m.v 17 → m.v 17 ≤ m.v 26 → ¬ m.v 12 ≤ m.v 26 → False := neg_trans

theorem c5212 (m : Model) : m.v 12 ≤ m.v 17 → m.v 17 ≤ m.v 33 → ¬ m.v 12 ≤ m.v 33 → False := neg_trans

theorem c5213 (m : Model) : m.v 12 ≤ m.v 17 → m.v 17 ≤ m.v 34 → ¬ m.v 12 ≤ m.v 34 → False := neg_trans

theorem c5214 (m : Model) : m.v 12 ≤ m.v 17 → m.v 17 ≤ m.v 41 → ¬ m.v 12 ≤ m.v 41 → False := neg_trans

theorem c5217 (m : Model) : m.v 12 ≤ m.v 17 → m.v 17 ≤ m.v 68 → ¬ m.v 12 ≤ m.v 68 → False := neg_trans

theorem c5220 (m : Model) : m.v 12 ≤ m.v 17 → m.v 17 ≤ m.v 75 → ¬ m.v 12 ≤ m.v 75 → False := neg_trans

theorem c5223 (m : Model) : m.v 12 ≤ m.v 17 → m.v 17 ≤ m.v 131 → ¬ m.v 12 ≤ m.v 131 → False := neg_trans

theorem c5224 (m : Model) : m.v 12 ≤ m.v 17 → m.v 17 ≤ m.v 139 → ¬ m.v 12 ≤ m.v 139 → False := neg_trans

theorem c5225 (m : Model) : m.v 12 ≤ m.v 17 → m.v 17 ≤ m.v 180 → ¬ m.v 12 ≤ m.v 180 → False := neg_trans

theorem c5226 (m : Model) : m.v 12 ≤ m.v 17 → m.v 17 ≤ m.v 188 → ¬ m.v 12 ≤ m.v 188 → False := neg_trans

theorem c5229 (m : Model) : m.v 12 ≤ m.v 18 → m.v 18 ≤ m.v 11 → ¬ m.v 12 ≤ m.v 11 → False := neg_trans

theorem c5230 (m : Model) : m.v 12 ≤ m.v 18 → m.v 18 ≤ m.v 13 → ¬ m.v 12 ≤ m.v 13 → False := neg_trans

theorem c5231 (m : Model) : m.v 12 ≤ m.v 18 → m.v 18 ≤ m.v 17 → ¬ m.v 12 ≤ m.v 17 → False := neg_trans

theorem c5232 (m : Model) : m.v 12 ≤ m.v 18 → m.v 18 ≤ m.v 19 → ¬ m.v 12 ≤ m.v 19 → False := neg_trans

theorem c5233 (m : Model) : m.v 12 ≤ m.v 18 → m.v 18 ≤ m.v 20 → ¬ m.v 12 ≤ m.v 20 → False := neg_trans

theorem c5236 (m : Model) : m.v 12 ≤ m.v 18 → m.v 18 ≤ m.v 27 → ¬ m.v 12 ≤ m.v 27 → False := neg_trans

theorem c5238 (m : Model) : m.v 12 ≤ m.v 18 → m.v 18 ≤ m.v 34 → ¬ m.v 12 ≤ m.v 34 → False := neg_trans

theorem c5239 (m : Model) : m.v 12 ≤ m.v 18 → m.v 18 ≤ m.v 41 → ¬ m.v 12 ≤ m.v 41 → False := neg_trans

theorem c5240 (m : Model) : m.v 12 ≤ m.v 18 → m.v 18 ≤ m.v 66 → ¬ m.v 12 ≤ m.v 66 → False := neg_trans

theorem c5242 (m : Model) : m.v 12 ≤ m.v 18 → m.v 18 ≤ m.v 68 → ¬ m.v 12 ≤ m.v 68 → False := neg_trans

theorem c5243 (m : Model) : m.v 12 ≤ m.v 18 → m.v 18 ≤ m.v 69 → ¬ m.v 12 ≤ m.v 69 → False := neg_trans

theorem c5246 (m : Model) : m.v 12 ≤ m.v 18 → m.v 18 ≤ m.v 83 → ¬ m.v 12 ≤ m.v 83 → False := neg_trans

theorem c5249 (m : Model) : m.v 12 ≤ m.v 18 → m.v 18 ≤ m.v 139 → ¬ m.v 12 ≤ m.v 139 → False := neg_trans

theorem c5250 (m : Model) : m.v 12 ≤ m.v 18 → m.v 18 ≤ m.v 180 → ¬ m.v 12 ≤ m.v 180 → False := neg_trans

theorem c5280 (m : Model) : m.v 12 ≤ m.v 20 → m.v 20 ≤ m.v 11 → ¬ m.v 12 ≤ m.v 11 → False := neg_trans

theorem c5281 (m : Model) : m.v 12 ≤ m.v 20 → m.v 20 ≤ m.v 13 → ¬ m.v 12 ≤ m.v 13 → False := neg_trans

theorem c5283 (m : Model) : m.v 12 ≤ m.v 20 → m.v 20 ≤ m.v 18 → ¬ m.v 12 ≤ m.v 18 → False := neg_trans

theorem c5288 (m : Model) : m.v 12 ≤ m.v 20 → m.v 20 ≤ m.v 33 → ¬ m.v 12 ≤ m.v 33 → False := neg_trans

theorem c5289 (m : Model) : m.v 12 ≤ m.v 20 → m.v 20 ≤ m.v 34 → ¬ m.v 12 ≤ m.v 34 → False := neg_trans

theorem c5290 (m : Model) : m.v 12 ≤ m.v 20 → m.v 20 ≤ m.v 41 → ¬ m.v 12 ≤ m.v 41 → False := neg_trans

theorem c5299 (m : Model) : m.v 12 ≤ m.v 20 → m.v 20 ≤ m.v 131 → ¬ m.v 12 ≤ m.v 131 → False := neg_trans

theorem c5308 (m : Model) : m.v 12 ≤ m.v 25 → m.v 25 ≤ m.v 18 → ¬ m.v 12 ≤ m.v 18 → False := neg_trans

theorem c5309 (m : Model) : m.v 12 ≤ m.v 25 → m.v 25 ≤ m.v 19 → ¬ m.v 12 ≤ m.v 19 → False := neg_trans

theorem c5311 (m : Model) : m.v 12 ≤ m.v 25 → m.v 25 ≤ m.v 26 → ¬ m.v 12 ≤ m.v 26 → False := neg_trans

theorem c5315 (m : Model) : m.v 12 ≤ m.v 25 → m.v 25 ≤ m.v 41 → ¬ m.v 12 ≤ m.v 41 → False := neg_trans

theorem c5320 (m : Model) : m.v 12 ≤ m.v 25 → m.v 25 ≤ m.v 76 → ¬ m.v 12 ≤ m.v 76 → False := neg_trans

theorem c5328 (m : Model) : m.v 12 ≤ m.v 26 → m.v 26 ≤ m.v 9 → ¬ m.v 12 ≤ m.v 9 → False := neg_trans

theorem c5330 (m : Model) : m.v 12 ≤ m.v 26 → m.v 26 ≤ m.v 11 → ¬ m.v 12 ≤ m.v 11 → False := neg_trans

theorem c5360 (m : Model) : m.v 12 ≤ m.v 27 → m.v 27 ≤ m.v 19 → ¬ m.v 12 ≤ m.v 19 → False := neg_trans

theorem c5361 (m : Model) : m.v 12 ≤ m.v 27 → m.v 27 ≤ m.v 20 → ¬ m.v 12 ≤ m.v 20 → False := neg_trans

theorem c5364 (m : Model) : m.v 12 ≤ m.v 27 → m.v 27 ≤ m.v 33 → ¬ m.v 12 ≤ m.v 33 → False := neg_trans

theorem c5366 (m : Model) : m.v 12 ≤ m.v 27 → m.v 27 ≤ m.v 41 → ¬ m.v 12 ≤ m.v 41 → False := neg_trans

theorem c5368 (m : Model) : m.v 12 ≤ m.v 27 → m.v 27 ≤ m.v 69 → ¬ m.v 12 ≤ m.v 69 → False := neg_trans

theorem c5372 (m : Model) : m.v 12 ≤ m.v 27 → m.v 27 ≤ m.v 83 → ¬ m.v 12 ≤ m.v 83 → False := neg_trans

theorem c5373 (m : Model) : m.v 12 ≤ m.v 27 → m.v 27 ≤ m.v 90 → ¬ m.v 12 ≤ m.v 90 → False := neg_trans

theorem c5386 (m : Model) : m.v 12 ≤ m.v 33 → m.v 33 ≤ m.v 20 → ¬ m.v 12 ≤ m.v 20 → False := neg_trans

theorem c5389 (m : Model) : m.v 12 ≤ m.v 33 → m.v 33 ≤ m.v 27 → ¬ m.v 12 ≤ m.v 27 → False := neg_trans

theorem c5394 (m : Model) : m.v 12 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 12 ≤ m.v 74 → False := neg_trans

theorem c5412 (m : Model) : m.v 12 ≤ m.v 34 → m.v 34 ≤ m.v 20 → ¬ m.v 12 ≤ m.v 20 → False := neg_trans

theorem c5417 (m : Model) : m.v 12 ≤ m.v 34 → m.v 34 ≤ m.v 41 → ¬ m.v 12 ≤ m.v 41 → False := neg_trans

theorem c5424 (m : Model) : m.v 12 ≤ m.v 34 → m.v 34 ≤ m.v 90 → ¬ m.v 12 ≤ m.v 90 → False := neg_trans

theorem c5425 (m : Model) : m.v 12 ≤ m.v 34 → m.v 34 ≤ m.v 131 → ¬ m.v 12 ≤ m.v 131 → False := neg_trans

theorem c5427 (m : Model) : m.v 12 ≤ m.v 34 → m.v 34 ≤ m.v 180 → ¬ m.v 12 ≤ m.v 180 → False := neg_trans

theorem c5434 (m : Model) : m.v 12 ≤ m.v 41 → m.v 41 ≤ m.v 17 → ¬ m.v 12 ≤ m.v 17 → False := neg_trans

theorem c5435 (m : Model) : m.v 12 ≤ m.v 41 → m.v 41 ≤ m.v 18 → ¬ m.v 12 ≤ m.v 18 → False := neg_trans

theorem c5448 (m : Model) : m.v 12 ≤ m.v 41 → m.v 41 ≤ m.v 83 → ¬ m.v 12 ≤ m.v 83 → False := neg_trans

theorem c5451 (m : Model) : m.v 12 ≤ m.v 41 → m.v 41 ≤ m.v 131 → ¬ m.v 12 ≤ m.v 131 → False := neg_trans

theorem c5452 (m : Model) : m.v 12 ≤ m.v 41 → m.v 41 ≤ m.v 139 → ¬ m.v 12 ≤ m.v 139 → False := neg_trans

theorem c5453 (m : Model) : m.v 12 ≤ m.v 41 → m.v 41 ≤ m.v 180 → ¬ m.v 12 ≤ m.v 180 → False := neg_trans

theorem c5456 (m : Model) : m.v 12 ≤ m.v 66 → m.v 66 ≤ m.v 9 → ¬ m.v 12 ≤ m.v 9 → False := neg_trans

theorem c5457 (m : Model) : m.v 12 ≤ m.v 66 → m.v 66 ≤ m.v 10 → ¬ m.v 12 ≤ m.v 10 → False := neg_trans

theorem c5458 (m : Model) : m.v 12 ≤ m.v 66 → m.v 66 ≤ m.v 11 → ¬ m.v 12 ≤ m.v 11 → False := neg_trans

theorem c5459 (m : Model) : m.v 12 ≤ m.v 66 → m.v 66 ≤ m.v 13 → ¬ m.v 12 ≤ m.v 13 → False := neg_trans

theorem c5460 (m : Model) : m.v 12 ≤ m.v 66 → m.v 66 ≤ m.v 17 → ¬ m.v 12 ≤ m.v 17 → False := neg_trans

theorem c5461 (m : Model) : m.v 12 ≤ m.v 66 → m.v 66 ≤ m.v 18 → ¬ m.v 12 ≤ m.v 18 → False := neg_trans

theorem c5462 (m : Model) : m.v 12 ≤ m.v 66 → m.v 66 ≤ m.v 19 → ¬ m.v 12 ≤ m.v 19 → False := neg_trans

theorem c5463 (m : Model) : m.v 12 ≤ m.v 66 → m.v 66 ≤ m.v 20 → ¬ m.v 12 ≤ m.v 20 → False := neg_trans

theorem c5464 (m : Model) : m.v 12 ≤ m.v 66 → m.v 66 ≤ m.v 25 → ¬ m.v 12 ≤ m.v 25 → False := neg_trans

theorem c5465 (m : Model) : m.v 12 ≤ m.v 66 → m.v 66 ≤ m.v 26 → ¬ m.v 12 ≤ m.v 26 → False := neg_trans

theorem c5466 (m : Model) : m.v 12 ≤ m.v 66 → m.v 66 ≤ m.v 27 → ¬ m.v 12 ≤ m.v 27 → False := neg_trans

theorem c5468 (m : Model) : m.v 12 ≤ m.v 66 → m.v 66 ≤ m.v 68 → ¬ m.v 12 ≤ m.v 68 → False := neg_trans

theorem c5473 (m : Model) : m.v 12 ≤ m.v 66 → m.v 66 ≤ m.v 82 → ¬ m.v 12 ≤ m.v 82 → False := neg_trans

theorem c5474 (m : Model) : m.v 12 ≤ m.v 66 → m.v 66 ≤ m.v 83 → ¬ m.v 12 ≤ m.v 83 → False := neg_trans

theorem c5475 (m : Model) : m.v 12 ≤ m.v 66 → m.v 66 ≤ m.v 90 → ¬ m.v 12 ≤ m.v 90 → False := neg_trans

theorem c5477 (m : Model) : m.v 12 ≤ m.v 66 → m.v 66 ≤ m.v 131 → ¬ m.v 12 ≤ m.v 131 → False := neg_trans

theorem c5478 (m : Model) : m.v 12 ≤ m.v 66 → m.v 66 ≤ m.v 139 → ¬ m.v 12 ≤ m.v 139 → False := neg_trans

theorem c5479 (m : Model) : m.v 12 ≤ m.v 66 → m.v 66 ≤ m.v 180 → ¬ m.v 12 ≤ m.v 180 → False := neg_trans

theorem c5484 (m : Model) : m.v 12 ≤ m.v 67 → m.v 67 ≤ m.v 13 → ¬ m.v 12 ≤ m.v 13 → False := neg_trans

theorem c5486 (m : Model) : m.v 12 ≤ m.v 67 → m.v 67 ≤ m.v 18 → ¬ m.v 12 ≤ m.v 18 → False := neg_trans

theorem c5489 (m : Model) : m.v 12 ≤ m.v 67 → m.v 67 ≤ m.v 25 → ¬ m.v 12 ≤ m.v 25 → False := neg_trans

theorem c5492 (m : Model) : m.v 12 ≤ m.v 67 → m.v 67 ≤ m.v 66 → ¬ m.v 12 ≤ m.v 66 → False := neg_trans

theorem c5493 (m : Model) : m.v 12 ≤ m.v 67 → m.v 67 ≤ m.v 68 → ¬ m.v 12 ≤ m.v 68 → False := neg_trans

theorem c5497 (m : Model) : m.v 12 ≤ m.v 67 → m.v 67 ≤ m.v 76 → ¬ m.v 12 ≤ m.v 76 → False := neg_trans

theorem c5499 (m : Model) : m.v 12 ≤ m.v 67 → m.v 67 ≤ m.v 83 → ¬ m.v 12 ≤ m.v 83 → False := neg_trans

theorem c5500 (m : Model) : m.v 12 ≤ m.v 67 → m.v 67 ≤ m.v 90 → ¬ m.v 12 ≤ m.v 90 → False := neg_trans

theorem c5540 (m : Model) : m.v 12 ≤ m.v 69 → m.v 69 ≤ m.v 27 → ¬ m.v 12 ≤ m.v 27 → False := neg_trans

theorem c5541 (m : Model) : m.v 12 ≤ m.v 69 → m.v 69 ≤ m.v 34 → ¬ m.v 12 ≤ m.v 34 → False := neg_trans

theorem c5543 (m : Model) : m.v 12 ≤ m.v 69 → m.v 69 ≤ m.v 66 → ¬ m.v 12 ≤ m.v 66 → False := neg_trans

theorem c5550 (m : Model) : m.v 12 ≤ m.v 69 → m.v 69 ≤ m.v 83 → ¬ m.v 12 ≤ m.v 83 → False := neg_trans

theorem c5551 (m : Model) : m.v 12 ≤ m.v 69 → m.v 69 ≤ m.v 90 → ¬ m.v 12 ≤ m.v 90 → False := neg_trans

theorem c5560 (m : Model) : m.v 12 ≤ m.v 74 → m.v 74 ≤ m.v 13 → ¬ m.v 12 ≤ m.v 13 → False := neg_trans

theorem c5562 (m : Model) : m.v 12 ≤ m.v 74 → m.v 74 ≤ m.v 18 → ¬ m.v 12 ≤ m.v 18 → False := neg_trans

theorem c5563 (m : Model) : m.v 12 ≤ m.v 74 → m.v 74 ≤ m.v 25 → ¬ m.v 12 ≤ m.v 25 → False := neg_trans

theorem c5566 (m : Model) : m.v 12 ≤ m.v 74 → m.v 74 ≤ m.v 33 → ¬ m.v 12 ≤ m.v 33 → False := neg_trans

theorem c5568 (m : Model) : m.v 12 ≤ m.v 74 → m.v 74 ≤ m.v 66 → ¬ m.v 12 ≤ m.v 66 → False := neg_trans

theorem c5572 (m : Model) : m.v 12 ≤ m.v 74 → m.v 74 ≤ m.v 75 → ¬ m.v 12 ≤ m.v 75 → False := neg_trans

theorem c5573 (m : Model) : m.v 12 ≤ m.v 74 → m.v 74 ≤ m.v 76 → ¬ m.v 12 ≤ m.v 76 → False := neg_trans

theorem c5576 (m : Model) : m.v 12 ≤ m.v 74 → m.v 74 ≤ m.v 90 → ¬ m.v 12 ≤ m.v 90 → False := neg_trans

theorem c5582 (m : Model) : m.v 12 ≤ m.v 75 → m.v 75 ≤ m.v 9 → ¬ m.v 12 ≤ m.v 9 → False := neg_trans

theorem c5584 (m : Model) : m.v 12 ≤ m.v 75 → m.v 75 ≤ m.v 11 → ¬ m.v 12 ≤ m.v 11 → False := neg_trans

theorem c5613 (m : Model) : m.v 12 ≤ m.v 76 → m.v 76 ≤ m.v 20 → ¬ m.v 12 ≤ m.v 20 → False := neg_trans

theorem c5616 (m : Model) : m.v 12 ≤ m.v 76 → m.v 76 ≤ m.v 27 → ¬ m.v 12 ≤ m.v 27 → False := neg_trans

theorem c5621 (m : Model) : m.v 12 ≤ m.v 76 → m.v 76 ≤ m.v 68 → ¬ m.v 12 ≤ m.v 68 → False := neg_trans

theorem c5625 (m : Model) : m.v 12 ≤ m.v 76 → m.v 76 ≤ m.v 82 → ¬ m.v 12 ≤ m.v 82 → False := neg_trans

theorem c5626 (m : Model) : m.v 12 ≤ m.v 76 → m.v 76 ≤ m.v 83 → ¬ m.v 12 ≤ m.v 83 → False := neg_trans

theorem c5627 (m : Model) : m.v 12 ≤ m.v 76 → m.v 76 ≤ m.v 90 → ¬ m.v 12 ≤ m.v 90 → False := neg_trans

theorem c5654 (m : Model) : m.v 12 ≤ m.v 82 → m.v 82 ≤ m.v 131 → ¬ m.v 12 ≤ m.v 131 → False := neg_trans

theorem c5664 (m : Model) : m.v 12 ≤ m.v 83 → m.v 83 ≤ m.v 20 → ¬ m.v 12 ≤ m.v 20 → False := neg_trans

theorem c5666 (m : Model) : m.v 12 ≤ m.v 83 → m.v 83 ≤ m.v 27 → ¬ m.v 12 ≤ m.v 27 → False := neg_trans

theorem c5667 (m : Model) : m.v 12 ≤ m.v 83 → m.v 83 ≤ m.v 33 → ¬ m.v 12 ≤ m.v 33 → False := neg_trans

theorem c5668 (m : Model) : m.v 12 ≤ m.v 83 → m.v 83 ≤ m.v 34 → ¬ m.v 12 ≤ m.v 34 → False := neg_trans

theorem c5670 (m : Model) : m.v 12 ≤ m.v 83 → m.v 83 ≤ m.v 66 → ¬ m.v 12 ≤ m.v 66 → False := neg_trans

theorem c5673 (m : Model) : m.v 12 ≤ m.v 83 → m.v 83 ≤ m.v 69 → ¬ m.v 12 ≤ m.v 69 → False := neg_trans

theorem c5678 (m : Model) : m.v 12 ≤ m.v 83 → m.v 83 ≤ m.v 90 → ¬ m.v 12 ≤ m.v 90 → False := neg_trans

theorem c5679 (m : Model) : m.v 12 ≤ m.v 83 → m.v 83 ≤ m.v 131 → ¬ m.v 12 ≤ m.v 131 → False := neg_trans

theorem c5681 (m : Model) : m.v 12 ≤ m.v 83 → m.v 83 ≤ m.v 180 → ¬ m.v 12 ≤ m.v 180 → False := neg_trans

theorem c5705 (m : Model) : m.v 12 ≤ m.v 90 → m.v 90 ≤ m.v 131 → ¬ m.v 12 ≤ m.v 131 → False := neg_trans

theorem c5706 (m : Model) : m.v 12 ≤ m.v 90 → m.v 90 ≤ m.v 139 → ¬ m.v 12 ≤ m.v 139 → False := neg_trans

theorem c5707 (m : Model) : m.v 12 ≤ m.v 90 → m.v 90 ≤ m.v 180 → ¬ m.v 12 ≤ m.v 180 → False := neg_trans

theorem c5717 (m : Model) : m.v 12 ≤ m.v 124 → m.v 124 ≤ m.v 26 → ¬ m.v 12 ≤ m.v 26 → False := neg_trans

theorem c5719 (m : Model) : m.v 12 ≤ m.v 124 → m.v 124 ≤ m.v 33 → ¬ m.v 12 ≤ m.v 33 → False := neg_trans

theorem c5720 (m : Model) : m.v 12 ≤ m.v 124 → m.v 124 ≤ m.v 41 → ¬ m.v 12 ≤ m.v 41 → False := neg_trans

theorem c5726 (m : Model) : m.v 12 ≤ m.v 124 → m.v 124 ≤ m.v 75 → ¬ m.v 12 ≤ m.v 75 → False := neg_trans

theorem c5732 (m : Model) : m.v 12 ≤ m.v 124 → m.v 124 ≤ m.v 180 → ¬ m.v 12 ≤ m.v 180 → False := neg_trans

theorem c5739 (m : Model) : m.v 12 ≤ m.v 131 → m.v 131 ≤ m.v 19 → ¬ m.v 12 ≤ m.v 19 → False := neg_trans

theorem c5741 (m : Model) : m.v 12 ≤ m.v 131 → m.v 131 ≤ m.v 25 → ¬ m.v 12 ≤ m.v 25 → False := neg_trans

theorem c5742 (m : Model) : m.v 12 ≤ m.v 131 → m.v 131 ≤ m.v 26 → ¬ m.v 12 ≤ m.v 26 → False := neg_trans

theorem c5743 (m : Model) : m.v 12 ≤ m.v 131 → m.v 131 ≤ m.v 33 → ¬ m.v 12 ≤ m.v 33 → False := neg_trans

theorem c5745 (m : Model) : m.v 12 ≤ m.v 131 → m.v 131 ≤ m.v 41 → ¬ m.v 12 ≤ m.v 41 → False := neg_trans

theorem c5746 (m : Model) : m.v 12 ≤ m.v 131 → m.v 131 ≤ m.v 66 → ¬ m.v 12 ≤ m.v 66 → False := neg_trans

theorem c5749 (m : Model) : m.v 12 ≤ m.v 131 → m.v 131 ≤ m.v 69 → ¬ m.v 12 ≤ m.v 69 → False := neg_trans

theorem c5752 (m : Model) : m.v 12 ≤ m.v 131 → m.v 131 ≤ m.v 82 → ¬ m.v 12 ≤ m.v 82 → False := neg_trans

theorem c5757 (m : Model) : m.v 12 ≤ m.v 131 → m.v 131 ≤ m.v 180 → ¬ m.v 12 ≤ m.v 180 → False := neg_trans

theorem c5761 (m : Model) : m.v 12 ≤ m.v 139 → m.v 139 ≤ m.v 13 → ¬ m.v 12 ≤ m.v 13 → False := neg_trans

theorem c5763 (m : Model) : m.v 12 ≤ m.v 139 → m.v 139 ≤ m.v 18 → ¬ m.v 12 ≤ m.v 18 → False := neg_trans

theorem c5770 (m : Model) : m.v 12 ≤ m.v 139 → m.v 139 ≤ m.v 41 → ¬ m.v 12 ≤ m.v 41 → False := neg_trans

theorem c5771 (m : Model) : m.v 12 ≤ m.v 139 → m.v 139 ≤ m.v 66 → ¬ m.v 12 ≤ m.v 66 → False := neg_trans

theorem c5772 (m : Model) : m.v 12 ≤ m.v 139 → m.v 139 ≤ m.v 67 → ¬ m.v 12 ≤ m.v 67 → False := neg_trans

theorem c5779 (m : Model) : m.v 12 ≤ m.v 139 → m.v 139 ≤ m.v 90 → ¬ m.v 12 ≤ m.v 90 → False := neg_trans

theorem c5783 (m : Model) : m.v 12 ≤ m.v 139 → m.v 139 ≤ m.v 188 → ¬ m.v 12 ≤ m.v 188 → False := neg_trans

theorem c5784 (m : Model) : m.v 12 ≤ m.v 139 → m.v 139 ≤ m.v 237 → ¬ m.v 12 ≤ m.v 237 → False := neg_trans

theorem c5787 (m : Model) : m.v 12 ≤ m.v 180 → m.v 180 ≤ m.v 17 → ¬ m.v 12 ≤ m.v 17 → False := neg_trans

theorem c5789 (m : Model) : m.v 12 ≤ m.v 180 → m.v 180 ≤ m.v 19 → ¬ m.v 12 ≤ m.v 19 → False := neg_trans

theorem c5791 (m : Model) : m.v 12 ≤ m.v 180 → m.v 180 ≤ m.v 26 → ¬ m.v 12 ≤ m.v 26 → False := neg_trans

theorem c5792 (m : Model) : m.v 12 ≤ m.v 180 → m.v 180 ≤ m.v 27 → ¬ m.v 12 ≤ m.v 27 → False := neg_trans

theorem c5793 (m : Model) : m.v 12 ≤ m.v 180 → m.v 180 ≤ m.v 33 → ¬ m.v 12 ≤ m.v 33 → False := neg_trans

theorem c5794 (m : Model) : m.v 12 ≤ m.v 180 → m.v 180 ≤ m.v 34 → ¬ m.v 12 ≤ m.v 34 → False := neg_trans

theorem c5795 (m : Model) : m.v 12 ≤ m.v 180 → m.v 180 ≤ m.v 41 → ¬ m.v 12 ≤ m.v 41 → False := neg_trans

theorem c5796 (m : Model) : m.v 12 ≤ m.v 180 → m.v 180 ≤ m.v 66 → ¬ m.v 12 ≤ m.v 66 → False := neg_trans

theorem c5798 (m : Model) : m.v 12 ≤ m.v 180 → m.v 180 ≤ m.v 68 → ¬ m.v 12 ≤ m.v 68 → False := neg_trans

theorem c5800 (m : Model) : m.v 12 ≤ m.v 180 → m.v 180 ≤ m.v 75 → ¬ m.v 12 ≤ m.v 75 → False := neg_trans

theorem c5801 (m : Model) : m.v 12 ≤ m.v 180 → m.v 180 ≤ m.v 76 → ¬ m.v 12 ≤ m.v 76 → False := neg_trans

theorem c5803 (m : Model) : m.v 12 ≤ m.v 180 → m.v 180 ≤ m.v 83 → ¬ m.v 12 ≤ m.v 83 → False := neg_trans

theorem c5804 (m : Model) : m.v 12 ≤ m.v 180 → m.v 180 ≤ m.v 90 → ¬ m.v 12 ≤ m.v 90 → False := neg_trans

theorem c5808 (m : Model) : m.v 12 ≤ m.v 180 → m.v 180 ≤ m.v 188 → ¬ m.v 12 ≤ m.v 188 → False := neg_trans

theorem c5809 (m : Model) : m.v 12 ≤ m.v 180 → m.v 180 ≤ m.v 237 → ¬ m.v 12 ≤ m.v 237 → False := neg_trans

theorem c5811 (m : Model) : m.v 12 ≤ m.v 188 → m.v 188 ≤ m.v 13 → ¬ m.v 12 ≤ m.v 13 → False := neg_trans

theorem c5812 (m : Model) : m.v 12 ≤ m.v 188 → m.v 188 ≤ m.v 17 → ¬ m.v 12 ≤ m.v 17 → False := neg_trans

theorem c5813 (m : Model) : m.v 12 ≤ m.v 188 → m.v 188 ≤ m.v 19 → ¬ m.v 12 ≤ m.v 19 → False := neg_trans

theorem c5814 (m : Model) : m.v 12 ≤ m.v 188 → m.v 188 ≤ m.v 20 → ¬ m.v 12 ≤ m.v 20 → False := neg_trans

theorem c5821 (m : Model) : m.v 12 ≤ m.v 188 → m.v 188 ≤ m.v 66 → ¬ m.v 12 ≤ m.v 66 → False := neg_trans

theorem c5822 (m : Model) : m.v 12 ≤ m.v 188 → m.v 188 ≤ m.v 68 → ¬ m.v 12 ≤ m.v 68 → False := neg_trans

theorem c5834 (m : Model) : m.v 12 ≤ m.v 188 → m.v 188 ≤ m.v 237 → ¬ m.v 12 ≤ m.v 237 → False := neg_trans

theorem c5836 (m : Model) : m.v 12 ≤ m.v 237 → m.v 237 ≤ m.v 13 → ¬ m.v 12 ≤ m.v 13 → False := neg_trans

theorem c5837 (m : Model) : m.v 12 ≤ m.v 237 → m.v 237 ≤ m.v 18 → ¬ m.v 12 ≤ m.v 18 → False := neg_trans

theorem c5838 (m : Model) : m.v 12 ≤ m.v 237 → m.v 237 ≤ m.v 19 → ¬ m.v 12 ≤ m.v 19 → False := neg_trans

theorem c5841 (m : Model) : m.v 12 ≤ m.v 237 → m.v 237 ≤ m.v 26 → ¬ m.v 12 ≤ m.v 26 → False := neg_trans

theorem c5846 (m : Model) : m.v 12 ≤ m.v 237 → m.v 237 ≤ m.v 67 → ¬ m.v 12 ≤ m.v 67 → False := neg_trans

theorem c5847 (m : Model) : m.v 12 ≤ m.v 237 → m.v 237 ≤ m.v 68 → ¬ m.v 12 ≤ m.v 68 → False := neg_trans

theorem c5850 (m : Model) : m.v 12 ≤ m.v 237 → m.v 237 ≤ m.v 75 → ¬ m.v 12 ≤ m.v 75 → False := neg_trans

theorem c5867 (m : Model) : m.v 13 ≤ m.v 9 → m.v 9 ≤ m.v 25 → ¬ m.v 13 ≤ m.v 25 → False := neg_trans

theorem c5869 (m : Model) : m.v 13 ≤ m.v 9 → m.v 9 ≤ m.v 27 → ¬ m.v 13 ≤ m.v 27 → False := neg_trans

theorem c5870 (m : Model) : m.v 13 ≤ m.v 9 → m.v 9 ≤ m.v 33 → ¬ m.v 13 ≤ m.v 33 → False := neg_trans

theorem c5871 (m : Model) : m.v 13 ≤ m.v 9 → m.v 9 ≤ m.v 34 → ¬ m.v 13 ≤ m.v 34 → False := neg_trans

theorem c5872 (m : Model) : m.v 13 ≤ m.v 9 → m.v 9 ≤ m.v 41 → ¬ m.v 13 ≤ m.v 41 → False := neg_trans

theorem c5879 (m : Model) : m.v 13 ≤ m.v 9 → m.v 9 ≤ m.v 76 → ¬ m.v 13 ≤ m.v 76 → False := neg_trans

theorem c5880 (m : Model) : m.v 13 ≤ m.v 9 → m.v 9 ≤ m.v 82 → ¬ m.v 13 ≤ m.v 82 → False := neg_trans

theorem c5881 (m : Model) : m.v 13 ≤ m.v 9 → m.v 9 ≤ m.v 83 → ¬ m.v 13 ≤ m.v 83 → False := neg_trans

theorem c5882 (m : Model) : m.v 13 ≤ m.v 9 → m.v 9 ≤ m.v 90 → ¬ m.v 13 ≤ m.v 90 → False := neg_trans

theorem c5890 (m : Model) : m.v 13 ≤ m.v 10 → m.v 10 ≤ m.v 18 → ¬ m.v 13 ≤ m.v 18 → False := neg_trans

theorem c5891 (m : Model) : m.v 13 ≤ m.v 10 → m.v 10 ≤ m.v 19 → ¬ m.v 13 ≤ m.v 19 → False := neg_trans

theorem c5892 (m : Model) : m.v 13 ≤ m.v 10 → m.v 10 ≤ m.v 20 → ¬ m.v 13 ≤ m.v 20 → False := neg_trans

theorem c5897 (m : Model) : m.v 13 ≤ m.v 10 → m.v 10 ≤ m.v 34 → ¬ m.v 13 ≤ m.v 34 → False := neg_trans

theorem c5898 (m : Model) : m.v 13 ≤ m.v 10 → m.v 10 ≤ m.v 41 → ¬ m.v 13 ≤ m.v 41 → False := neg_trans

theorem c5902 (m : Model) : m.v 13 ≤ m.v 10 → m.v 10 ≤ m.v 69 → ¬ m.v 13 ≤ m.v 69 → False := neg_trans

theorem c5906 (m : Model) : m.v 13 ≤ m.v 10 → m.v 10 ≤ m.v 82 → ¬ m.v 13 ≤ m.v 82 → False := neg_trans

theorem c5907 (m : Model) : m.v 13 ≤ m.v 10 → m.v 10 ≤ m.v 83 → ¬ m.v 13 ≤ m.v 83 → False := neg_trans

theorem c5908 (m : Model) : m.v 13 ≤ m.v 10 → m.v 10 ≤ m.v 90 → ¬ m.v 13 ≤ m.v 90 → False := neg_trans

theorem c5909 (m : Model) : m.v 13 ≤ m.v 10 → m.v 10 ≤ m.v 125 → ¬ m.v 13 ≤ m.v 125 → False := neg_trans

theorem c5910 (m : Model) : m.v 13 ≤ m.v 10 → m.v 10 ≤ m.v 181 → ¬ m.v 13 ≤ m.v 181 → False := neg_trans

theorem c5915 (m : Model) : m.v 13 ≤ m.v 11 → m.v 11 ≤ m.v 17 → ¬ m.v 13 ≤ m.v 17 → False := neg_trans

theorem c5918 (m : Model) : m.v 13 ≤ m.v 11 → m.v 11 ≤ m.v 20 → ¬ m.v 13 ≤ m.v 20 → False := neg_trans

theorem c5920 (m : Model) : m.v 13 ≤ m.v 11 → m.v 11 ≤ m.v 26 → ¬ m.v 13 ≤ m.v 26 → False := neg_trans

theorem c5921 (m : Model) : m.v 13 ≤ m.v 11 → m.v 11 ≤ m.v 27 → ¬ m.v 13 ≤ m.v 27 → False := neg_trans

theorem c5924 (m : Model) : m.v 13 ≤ m.v 11 → m.v 11 ≤ m.v 41 → ¬ m.v 13 ≤ m.v 41 → False := neg_trans

theorem c5927 (m : Model) : m.v 13 ≤ m.v 11 → m.v 11 ≤ m.v 68 → ¬ m.v 13 ≤ m.v 68 → False := neg_trans

theorem c5928 (m : Model) : m.v 13 ≤ m.v 11 → m.v 11 ≤ m.v 69 → ¬ m.v 13 ≤ m.v 69 → False := neg_trans

theorem c5930 (m : Model) : m.v 13 ≤ m.v 11 → m.v 11 ≤ m.v 75 → ¬ m.v 13 ≤ m.v 75 → False := neg_trans

theorem c5931 (m : Model) : m.v 13 ≤ m.v 11 → m.v 11 ≤ m.v 76 → ¬ m.v 13 ≤ m.v 76 → False := neg_trans

theorem c5934 (m : Model) : m.v 13 ≤ m.v 11 → m.v 11 ≤ m.v 90 → ¬ m.v 13 ≤ m.v 90 → False := neg_trans

theorem c5935 (m : Model) : m.v 13 ≤ m.v 11 → m.v 11 ≤ m.v 132 → ¬ m.v 13 ≤ m.v 132 → False := neg_trans

theorem c5936 (m : Model) : m.v 13 ≤ m.v 11 → m.v 11 ≤ m.v 181 → ¬ m.v 13 ≤ m.v 181 → False := neg_trans

theorem c5938 (m : Model) : m.v 13 ≤ m.v 12 → m.v 12 ≤ m.v 9 → ¬ m.v 13 ≤ m.v 9 → False := neg_trans

theorem c5939 (m : Model) : m.v 13 ≤ m.v 12 → m.v 12 ≤ m.v 10 → ¬ m.v 13 ≤ m.v 10 → False := neg_trans

theorem c5941 (m : Model) : m.v 13 ≤ m.v 12 → m.v 12 ≤ m.v 17 → ¬ m.v 13 ≤ m.v 17 → False := neg_trans

theorem c5942 (m : Model) : m.v 13 ≤ m.v 12 → m.v 12 ≤ m.v 18 → ¬ m.v 13 ≤ m.v 18 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
