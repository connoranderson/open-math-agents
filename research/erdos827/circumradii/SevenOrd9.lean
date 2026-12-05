import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c4139 (m : Model) : m.v 10 ≤ m.v 83 → m.v 83 ≤ m.v 13 → ¬ m.v 10 ≤ m.v 13 → False := neg_trans

theorem c4140 (m : Model) : m.v 10 ≤ m.v 83 → m.v 83 ≤ m.v 18 → ¬ m.v 10 ≤ m.v 18 → False := neg_trans

theorem c4141 (m : Model) : m.v 10 ≤ m.v 83 → m.v 83 ≤ m.v 20 → ¬ m.v 10 ≤ m.v 20 → False := neg_trans

theorem c4142 (m : Model) : m.v 10 ≤ m.v 83 → m.v 83 ≤ m.v 25 → ¬ m.v 10 ≤ m.v 25 → False := neg_trans

theorem c4143 (m : Model) : m.v 10 ≤ m.v 83 → m.v 83 ≤ m.v 27 → ¬ m.v 10 ≤ m.v 27 → False := neg_trans

theorem c4146 (m : Model) : m.v 10 ≤ m.v 83 → m.v 83 ≤ m.v 41 → ¬ m.v 10 ≤ m.v 41 → False := neg_trans

theorem c4147 (m : Model) : m.v 10 ≤ m.v 83 → m.v 83 ≤ m.v 66 → ¬ m.v 10 ≤ m.v 66 → False := neg_trans

theorem c4155 (m : Model) : m.v 10 ≤ m.v 83 → m.v 83 ≤ m.v 90 → ¬ m.v 10 ≤ m.v 90 → False := neg_trans

theorem c4158 (m : Model) : m.v 10 ≤ m.v 83 → m.v 83 ≤ m.v 180 → ¬ m.v 10 ≤ m.v 180 → False := neg_trans

theorem c4159 (m : Model) : m.v 10 ≤ m.v 83 → m.v 83 ≤ m.v 181 → ¬ m.v 10 ≤ m.v 181 → False := neg_trans

theorem c4160 (m : Model) : m.v 10 ≤ m.v 83 → m.v 83 ≤ m.v 188 → ¬ m.v 10 ≤ m.v 188 → False := neg_trans

theorem c4162 (m : Model) : m.v 10 ≤ m.v 90 → m.v 90 ≤ m.v 11 → ¬ m.v 10 ≤ m.v 11 → False := neg_trans

theorem c4164 (m : Model) : m.v 10 ≤ m.v 90 → m.v 90 ≤ m.v 13 → ¬ m.v 10 ≤ m.v 13 → False := neg_trans

theorem c4172 (m : Model) : m.v 10 ≤ m.v 90 → m.v 90 ≤ m.v 66 → ¬ m.v 10 ≤ m.v 66 → False := neg_trans

theorem c4173 (m : Model) : m.v 10 ≤ m.v 90 → m.v 90 ≤ m.v 67 → ¬ m.v 10 ≤ m.v 67 → False := neg_trans

theorem c4181 (m : Model) : m.v 10 ≤ m.v 90 → m.v 90 ≤ m.v 124 → ¬ m.v 10 ≤ m.v 124 → False := neg_trans

theorem c4182 (m : Model) : m.v 10 ≤ m.v 90 → m.v 90 ≤ m.v 125 → ¬ m.v 10 ≤ m.v 125 → False := neg_trans

theorem c4183 (m : Model) : m.v 10 ≤ m.v 90 → m.v 90 ≤ m.v 180 → ¬ m.v 10 ≤ m.v 180 → False := neg_trans

theorem c4184 (m : Model) : m.v 10 ≤ m.v 90 → m.v 90 ≤ m.v 181 → ¬ m.v 10 ≤ m.v 181 → False := neg_trans

theorem c4185 (m : Model) : m.v 10 ≤ m.v 90 → m.v 90 ≤ m.v 188 → ¬ m.v 10 ≤ m.v 188 → False := neg_trans

theorem c4205 (m : Model) : m.v 10 ≤ m.v 123 → m.v 123 ≤ m.v 83 → ¬ m.v 10 ≤ m.v 83 → False := neg_trans

theorem c4213 (m : Model) : m.v 10 ≤ m.v 124 → m.v 124 ≤ m.v 17 → ¬ m.v 10 ≤ m.v 17 → False := neg_trans

theorem c4219 (m : Model) : m.v 10 ≤ m.v 124 → m.v 124 ≤ m.v 27 → ¬ m.v 10 ≤ m.v 27 → False := neg_trans

theorem c4222 (m : Model) : m.v 10 ≤ m.v 124 → m.v 124 ≤ m.v 66 → ¬ m.v 10 ≤ m.v 66 → False := neg_trans

theorem c4223 (m : Model) : m.v 10 ≤ m.v 124 → m.v 124 ≤ m.v 67 → ¬ m.v 10 ≤ m.v 67 → False := neg_trans

theorem c4228 (m : Model) : m.v 10 ≤ m.v 124 → m.v 124 ≤ m.v 76 → ¬ m.v 10 ≤ m.v 76 → False := neg_trans

theorem c4232 (m : Model) : m.v 10 ≤ m.v 124 → m.v 124 ≤ m.v 125 → ¬ m.v 10 ≤ m.v 125 → False := neg_trans

theorem c4233 (m : Model) : m.v 10 ≤ m.v 124 → m.v 124 ≤ m.v 180 → ¬ m.v 10 ≤ m.v 180 → False := neg_trans

theorem c4234 (m : Model) : m.v 10 ≤ m.v 124 → m.v 124 ≤ m.v 181 → ¬ m.v 10 ≤ m.v 181 → False := neg_trans

theorem c4235 (m : Model) : m.v 10 ≤ m.v 124 → m.v 124 ≤ m.v 188 → ¬ m.v 10 ≤ m.v 188 → False := neg_trans

theorem c4239 (m : Model) : m.v 10 ≤ m.v 125 → m.v 125 ≤ m.v 18 → ¬ m.v 10 ≤ m.v 18 → False := neg_trans

theorem c4245 (m : Model) : m.v 10 ≤ m.v 125 → m.v 125 ≤ m.v 34 → ¬ m.v 10 ≤ m.v 34 → False := neg_trans

theorem c4248 (m : Model) : m.v 10 ≤ m.v 125 → m.v 125 ≤ m.v 67 → ¬ m.v 10 ≤ m.v 67 → False := neg_trans

theorem c4261 (m : Model) : m.v 10 ≤ m.v 180 → m.v 180 ≤ m.v 11 → ¬ m.v 10 ≤ m.v 11 → False := neg_trans

theorem c4262 (m : Model) : m.v 10 ≤ m.v 180 → m.v 180 ≤ m.v 12 → ¬ m.v 10 ≤ m.v 12 → False := neg_trans

theorem c4263 (m : Model) : m.v 10 ≤ m.v 180 → m.v 180 ≤ m.v 17 → ¬ m.v 10 ≤ m.v 17 → False := neg_trans

theorem c4264 (m : Model) : m.v 10 ≤ m.v 180 → m.v 180 ≤ m.v 18 → ¬ m.v 10 ≤ m.v 18 → False := neg_trans

theorem c4265 (m : Model) : m.v 10 ≤ m.v 180 → m.v 180 ≤ m.v 19 → ¬ m.v 10 ≤ m.v 19 → False := neg_trans

theorem c4268 (m : Model) : m.v 10 ≤ m.v 180 → m.v 180 ≤ m.v 27 → ¬ m.v 10 ≤ m.v 27 → False := neg_trans

theorem c4270 (m : Model) : m.v 10 ≤ m.v 180 → m.v 180 ≤ m.v 34 → ¬ m.v 10 ≤ m.v 34 → False := neg_trans

theorem c4271 (m : Model) : m.v 10 ≤ m.v 180 → m.v 180 ≤ m.v 41 → ¬ m.v 10 ≤ m.v 41 → False := neg_trans

theorem c4277 (m : Model) : m.v 10 ≤ m.v 180 → m.v 180 ≤ m.v 76 → ¬ m.v 10 ≤ m.v 76 → False := neg_trans

theorem c4279 (m : Model) : m.v 10 ≤ m.v 180 → m.v 180 ≤ m.v 83 → ¬ m.v 10 ≤ m.v 83 → False := neg_trans

theorem c4284 (m : Model) : m.v 10 ≤ m.v 180 → m.v 180 ≤ m.v 181 → ¬ m.v 10 ≤ m.v 181 → False := neg_trans

theorem c4286 (m : Model) : m.v 10 ≤ m.v 181 → m.v 181 ≤ m.v 11 → ¬ m.v 10 ≤ m.v 11 → False := neg_trans

theorem c4287 (m : Model) : m.v 10 ≤ m.v 181 → m.v 181 ≤ m.v 13 → ¬ m.v 10 ≤ m.v 13 → False := neg_trans

theorem c4288 (m : Model) : m.v 10 ≤ m.v 181 → m.v 181 ≤ m.v 17 → ¬ m.v 10 ≤ m.v 17 → False := neg_trans

theorem c4289 (m : Model) : m.v 10 ≤ m.v 181 → m.v 181 ≤ m.v 18 → ¬ m.v 10 ≤ m.v 18 → False := neg_trans

theorem c4290 (m : Model) : m.v 10 ≤ m.v 181 → m.v 181 ≤ m.v 20 → ¬ m.v 10 ≤ m.v 20 → False := neg_trans

theorem c4296 (m : Model) : m.v 10 ≤ m.v 181 → m.v 181 ≤ m.v 41 → ¬ m.v 10 ≤ m.v 41 → False := neg_trans

theorem c4297 (m : Model) : m.v 10 ≤ m.v 181 → m.v 181 ≤ m.v 66 → ¬ m.v 10 ≤ m.v 66 → False := neg_trans

theorem c4305 (m : Model) : m.v 10 ≤ m.v 181 → m.v 181 ≤ m.v 90 → ¬ m.v 10 ≤ m.v 90 → False := neg_trans

theorem c4310 (m : Model) : m.v 10 ≤ m.v 181 → m.v 181 ≤ m.v 188 → ¬ m.v 10 ≤ m.v 188 → False := neg_trans

theorem c4311 (m : Model) : m.v 10 ≤ m.v 188 → m.v 188 ≤ m.v 12 → ¬ m.v 10 ≤ m.v 12 → False := neg_trans

theorem c4312 (m : Model) : m.v 10 ≤ m.v 188 → m.v 188 ≤ m.v 13 → ¬ m.v 10 ≤ m.v 13 → False := neg_trans

theorem c4313 (m : Model) : m.v 10 ≤ m.v 188 → m.v 188 ≤ m.v 17 → ¬ m.v 10 ≤ m.v 17 → False := neg_trans

theorem c4314 (m : Model) : m.v 10 ≤ m.v 188 → m.v 188 ≤ m.v 19 → ¬ m.v 10 ≤ m.v 19 → False := neg_trans

theorem c4315 (m : Model) : m.v 10 ≤ m.v 188 → m.v 188 ≤ m.v 20 → ¬ m.v 10 ≤ m.v 20 → False := neg_trans

theorem c4322 (m : Model) : m.v 10 ≤ m.v 188 → m.v 188 ≤ m.v 66 → ¬ m.v 10 ≤ m.v 66 → False := neg_trans

theorem c4338 (m : Model) : m.v 11 ≤ m.v 9 → m.v 9 ≤ m.v 13 → ¬ m.v 11 ≤ m.v 13 → False := neg_trans

theorem c4346 (m : Model) : m.v 11 ≤ m.v 9 → m.v 9 ≤ m.v 33 → ¬ m.v 11 ≤ m.v 33 → False := neg_trans

theorem c4347 (m : Model) : m.v 11 ≤ m.v 9 → m.v 9 ≤ m.v 34 → ¬ m.v 11 ≤ m.v 34 → False := neg_trans

theorem c4348 (m : Model) : m.v 11 ≤ m.v 9 → m.v 9 ≤ m.v 41 → ¬ m.v 11 ≤ m.v 41 → False := neg_trans

theorem c4353 (m : Model) : m.v 11 ≤ m.v 9 → m.v 9 ≤ m.v 74 → ¬ m.v 11 ≤ m.v 74 → False := neg_trans

theorem c4355 (m : Model) : m.v 11 ≤ m.v 9 → m.v 9 ≤ m.v 76 → ¬ m.v 11 ≤ m.v 76 → False := neg_trans

theorem c4356 (m : Model) : m.v 11 ≤ m.v 9 → m.v 9 ≤ m.v 82 → ¬ m.v 11 ≤ m.v 82 → False := neg_trans

theorem c4357 (m : Model) : m.v 11 ≤ m.v 9 → m.v 9 ≤ m.v 83 → ¬ m.v 11 ≤ m.v 83 → False := neg_trans

theorem c4361 (m : Model) : m.v 11 ≤ m.v 9 → m.v 9 ≤ m.v 132 → ¬ m.v 11 ≤ m.v 132 → False := neg_trans

theorem c4366 (m : Model) : m.v 11 ≤ m.v 10 → m.v 10 ≤ m.v 18 → ¬ m.v 11 ≤ m.v 18 → False := neg_trans

theorem c4373 (m : Model) : m.v 11 ≤ m.v 10 → m.v 10 ≤ m.v 34 → ¬ m.v 11 ≤ m.v 34 → False := neg_trans

theorem c4374 (m : Model) : m.v 11 ≤ m.v 10 → m.v 10 ≤ m.v 41 → ¬ m.v 11 ≤ m.v 41 → False := neg_trans

theorem c4376 (m : Model) : m.v 11 ≤ m.v 10 → m.v 10 ≤ m.v 67 → ¬ m.v 11 ≤ m.v 67 → False := neg_trans

theorem c4382 (m : Model) : m.v 11 ≤ m.v 10 → m.v 10 ≤ m.v 82 → ¬ m.v 11 ≤ m.v 82 → False := neg_trans

theorem c4383 (m : Model) : m.v 11 ≤ m.v 10 → m.v 10 ≤ m.v 83 → ¬ m.v 11 ≤ m.v 83 → False := neg_trans

theorem c4386 (m : Model) : m.v 11 ≤ m.v 10 → m.v 10 ≤ m.v 180 → ¬ m.v 11 ≤ m.v 180 → False := neg_trans

theorem c4387 (m : Model) : m.v 11 ≤ m.v 10 → m.v 10 ≤ m.v 181 → ¬ m.v 11 ≤ m.v 181 → False := neg_trans

theorem c4394 (m : Model) : m.v 11 ≤ m.v 12 → m.v 12 ≤ m.v 20 → ¬ m.v 11 ≤ m.v 20 → False := neg_trans

theorem c4395 (m : Model) : m.v 11 ≤ m.v 12 → m.v 12 ≤ m.v 25 → ¬ m.v 11 ≤ m.v 25 → False := neg_trans

theorem c4401 (m : Model) : m.v 11 ≤ m.v 12 → m.v 12 ≤ m.v 66 → ¬ m.v 11 ≤ m.v 66 → False := neg_trans

theorem c4404 (m : Model) : m.v 11 ≤ m.v 12 → m.v 12 ≤ m.v 69 → ¬ m.v 11 ≤ m.v 69 → False := neg_trans

theorem c4418 (m : Model) : m.v 11 ≤ m.v 13 → m.v 13 ≤ m.v 18 → ¬ m.v 11 ≤ m.v 18 → False := neg_trans

theorem c4421 (m : Model) : m.v 11 ≤ m.v 13 → m.v 13 ≤ m.v 25 → ¬ m.v 11 ≤ m.v 25 → False := neg_trans

theorem c4427 (m : Model) : m.v 11 ≤ m.v 13 → m.v 13 ≤ m.v 66 → ¬ m.v 11 ≤ m.v 66 → False := neg_trans

theorem c4428 (m : Model) : m.v 11 ≤ m.v 13 → m.v 13 ≤ m.v 67 → ¬ m.v 11 ≤ m.v 67 → False := neg_trans

theorem c4431 (m : Model) : m.v 11 ≤ m.v 13 → m.v 13 ≤ m.v 74 → ¬ m.v 11 ≤ m.v 74 → False := neg_trans

theorem c4440 (m : Model) : m.v 11 ≤ m.v 17 → m.v 17 ≤ m.v 9 → ¬ m.v 11 ≤ m.v 9 → False := neg_trans

theorem c4442 (m : Model) : m.v 11 ≤ m.v 17 → m.v 17 ≤ m.v 12 → ¬ m.v 11 ≤ m.v 12 → False := neg_trans

theorem c4443 (m : Model) : m.v 11 ≤ m.v 17 → m.v 17 ≤ m.v 13 → ¬ m.v 11 ≤ m.v 13 → False := neg_trans

theorem c4450 (m : Model) : m.v 11 ≤ m.v 17 → m.v 17 ≤ m.v 33 → ¬ m.v 11 ≤ m.v 33 → False := neg_trans

theorem c4451 (m : Model) : m.v 11 ≤ m.v 17 → m.v 17 ≤ m.v 34 → ¬ m.v 11 ≤ m.v 34 → False := neg_trans

theorem c4452 (m : Model) : m.v 11 ≤ m.v 17 → m.v 17 ≤ m.v 41 → ¬ m.v 11 ≤ m.v 41 → False := neg_trans

theorem c4461 (m : Model) : m.v 11 ≤ m.v 17 → m.v 17 ≤ m.v 131 → ¬ m.v 11 ≤ m.v 131 → False := neg_trans

theorem c4462 (m : Model) : m.v 11 ≤ m.v 17 → m.v 17 ≤ m.v 132 → ¬ m.v 11 ≤ m.v 132 → False := neg_trans

theorem c4463 (m : Model) : m.v 11 ≤ m.v 17 → m.v 17 ≤ m.v 180 → ¬ m.v 11 ≤ m.v 180 → False := neg_trans

theorem c4464 (m : Model) : m.v 11 ≤ m.v 17 → m.v 17 ≤ m.v 181 → ¬ m.v 11 ≤ m.v 181 → False := neg_trans

theorem c4493 (m : Model) : m.v 11 ≤ m.v 19 → m.v 19 ≤ m.v 12 → ¬ m.v 11 ≤ m.v 12 → False := neg_trans

theorem c4497 (m : Model) : m.v 11 ≤ m.v 19 → m.v 19 ≤ m.v 20 → ¬ m.v 11 ≤ m.v 20 → False := neg_trans

theorem c4500 (m : Model) : m.v 11 ≤ m.v 19 → m.v 19 ≤ m.v 27 → ¬ m.v 11 ≤ m.v 27 → False := neg_trans

theorem c4501 (m : Model) : m.v 11 ≤ m.v 19 → m.v 19 ≤ m.v 33 → ¬ m.v 11 ≤ m.v 33 → False := neg_trans

theorem c4502 (m : Model) : m.v 11 ≤ m.v 19 → m.v 19 ≤ m.v 34 → ¬ m.v 11 ≤ m.v 34 → False := neg_trans

theorem c4504 (m : Model) : m.v 11 ≤ m.v 19 → m.v 19 ≤ m.v 66 → ¬ m.v 11 ≤ m.v 66 → False := neg_trans

theorem c4507 (m : Model) : m.v 11 ≤ m.v 19 → m.v 19 ≤ m.v 69 → ¬ m.v 11 ≤ m.v 69 → False := neg_trans

theorem c4514 (m : Model) : m.v 11 ≤ m.v 19 → m.v 19 ≤ m.v 180 → ¬ m.v 11 ≤ m.v 180 → False := neg_trans

theorem c4518 (m : Model) : m.v 11 ≤ m.v 20 → m.v 20 ≤ m.v 12 → ¬ m.v 11 ≤ m.v 12 → False := neg_trans

theorem c4519 (m : Model) : m.v 11 ≤ m.v 20 → m.v 20 ≤ m.v 13 → ¬ m.v 11 ≤ m.v 13 → False := neg_trans

theorem c4527 (m : Model) : m.v 11 ≤ m.v 20 → m.v 20 ≤ m.v 34 → ¬ m.v 11 ≤ m.v 34 → False := neg_trans

theorem c4536 (m : Model) : m.v 11 ≤ m.v 20 → m.v 20 ≤ m.v 123 → ¬ m.v 11 ≤ m.v 123 → False := neg_trans

theorem c4555 (m : Model) : m.v 11 ≤ m.v 25 → m.v 25 ≤ m.v 67 → ¬ m.v 11 ≤ m.v 67 → False := neg_trans

theorem c4577 (m : Model) : m.v 11 ≤ m.v 26 → m.v 26 ≤ m.v 33 → ¬ m.v 11 ≤ m.v 33 → False := neg_trans

theorem c4578 (m : Model) : m.v 11 ≤ m.v 26 → m.v 26 ≤ m.v 34 → ¬ m.v 11 ≤ m.v 34 → False := neg_trans

theorem c4580 (m : Model) : m.v 11 ≤ m.v 26 → m.v 26 ≤ m.v 66 → ¬ m.v 11 ≤ m.v 66 → False := neg_trans

theorem c4581 (m : Model) : m.v 11 ≤ m.v 26 → m.v 26 ≤ m.v 68 → ¬ m.v 11 ≤ m.v 68 → False := neg_trans

theorem c4584 (m : Model) : m.v 11 ≤ m.v 26 → m.v 26 ≤ m.v 76 → ¬ m.v 11 ≤ m.v 76 → False := neg_trans

theorem c4589 (m : Model) : m.v 11 ≤ m.v 26 → m.v 26 ≤ m.v 180 → ¬ m.v 11 ≤ m.v 180 → False := neg_trans

theorem c4594 (m : Model) : m.v 11 ≤ m.v 27 → m.v 27 ≤ m.v 12 → ¬ m.v 11 ≤ m.v 12 → False := neg_trans

theorem c4595 (m : Model) : m.v 11 ≤ m.v 27 → m.v 27 ≤ m.v 13 → ¬ m.v 11 ≤ m.v 13 → False := neg_trans

theorem c4599 (m : Model) : m.v 11 ≤ m.v 27 → m.v 27 ≤ m.v 20 → ¬ m.v 11 ≤ m.v 20 → False := neg_trans

theorem c4602 (m : Model) : m.v 11 ≤ m.v 27 → m.v 27 ≤ m.v 33 → ¬ m.v 11 ≤ m.v 33 → False := neg_trans

theorem c4603 (m : Model) : m.v 11 ≤ m.v 27 → m.v 27 ≤ m.v 34 → ¬ m.v 11 ≤ m.v 34 → False := neg_trans

theorem c4605 (m : Model) : m.v 11 ≤ m.v 27 → m.v 27 ≤ m.v 66 → ¬ m.v 11 ≤ m.v 66 → False := neg_trans

theorem c4610 (m : Model) : m.v 11 ≤ m.v 27 → m.v 27 ≤ m.v 83 → ¬ m.v 11 ≤ m.v 83 → False := neg_trans

theorem c4614 (m : Model) : m.v 11 ≤ m.v 27 → m.v 27 ≤ m.v 180 → ¬ m.v 11 ≤ m.v 180 → False := neg_trans

theorem c4615 (m : Model) : m.v 11 ≤ m.v 27 → m.v 27 ≤ m.v 181 → ¬ m.v 11 ≤ m.v 181 → False := neg_trans

theorem c4627 (m : Model) : m.v 11 ≤ m.v 33 → m.v 33 ≤ m.v 27 → ¬ m.v 11 ≤ m.v 27 → False := neg_trans

theorem c4632 (m : Model) : m.v 11 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 11 ≤ m.v 74 → False := neg_trans

theorem c4655 (m : Model) : m.v 11 ≤ m.v 34 → m.v 34 ≤ m.v 41 → ¬ m.v 11 ≤ m.v 41 → False := neg_trans

theorem c4671 (m : Model) : m.v 11 ≤ m.v 41 → m.v 41 ≤ m.v 12 → ¬ m.v 11 ≤ m.v 12 → False := neg_trans

theorem c4672 (m : Model) : m.v 11 ≤ m.v 41 → m.v 41 ≤ m.v 13 → ¬ m.v 11 ≤ m.v 13 → False := neg_trans

theorem c4673 (m : Model) : m.v 11 ≤ m.v 41 → m.v 41 ≤ m.v 17 → ¬ m.v 11 ≤ m.v 17 → False := neg_trans

theorem c4674 (m : Model) : m.v 11 ≤ m.v 41 → m.v 41 ≤ m.v 18 → ¬ m.v 11 ≤ m.v 18 → False := neg_trans

theorem c4691 (m : Model) : m.v 11 ≤ m.v 41 → m.v 41 ≤ m.v 180 → ¬ m.v 11 ≤ m.v 180 → False := neg_trans

theorem c4692 (m : Model) : m.v 11 ≤ m.v 41 → m.v 41 ≤ m.v 181 → ¬ m.v 11 ≤ m.v 181 → False := neg_trans

theorem c4694 (m : Model) : m.v 11 ≤ m.v 66 → m.v 66 ≤ m.v 9 → ¬ m.v 11 ≤ m.v 9 → False := neg_trans

theorem c4696 (m : Model) : m.v 11 ≤ m.v 66 → m.v 66 ≤ m.v 12 → ¬ m.v 11 ≤ m.v 12 → False := neg_trans

theorem c4697 (m : Model) : m.v 11 ≤ m.v 66 → m.v 66 ≤ m.v 13 → ¬ m.v 11 ≤ m.v 13 → False := neg_trans

theorem c4698 (m : Model) : m.v 11 ≤ m.v 66 → m.v 66 ≤ m.v 17 → ¬ m.v 11 ≤ m.v 17 → False := neg_trans

theorem c4699 (m : Model) : m.v 11 ≤ m.v 66 → m.v 66 ≤ m.v 18 → ¬ m.v 11 ≤ m.v 18 → False := neg_trans

theorem c4700 (m : Model) : m.v 11 ≤ m.v 66 → m.v 66 ≤ m.v 19 → ¬ m.v 11 ≤ m.v 19 → False := neg_trans

theorem c4701 (m : Model) : m.v 11 ≤ m.v 66 → m.v 66 ≤ m.v 20 → ¬ m.v 11 ≤ m.v 20 → False := neg_trans

theorem c4703 (m : Model) : m.v 11 ≤ m.v 66 → m.v 66 ≤ m.v 26 → ¬ m.v 11 ≤ m.v 26 → False := neg_trans

theorem c4704 (m : Model) : m.v 11 ≤ m.v 66 → m.v 66 ≤ m.v 27 → ¬ m.v 11 ≤ m.v 27 → False := neg_trans

theorem c4705 (m : Model) : m.v 11 ≤ m.v 66 → m.v 66 ≤ m.v 67 → ¬ m.v 11 ≤ m.v 67 → False := neg_trans

theorem c4712 (m : Model) : m.v 11 ≤ m.v 66 → m.v 66 ≤ m.v 83 → ¬ m.v 11 ≤ m.v 83 → False := neg_trans

theorem c4713 (m : Model) : m.v 11 ≤ m.v 66 → m.v 66 ≤ m.v 90 → ¬ m.v 11 ≤ m.v 90 → False := neg_trans

theorem c4717 (m : Model) : m.v 11 ≤ m.v 66 → m.v 66 ≤ m.v 180 → ¬ m.v 11 ≤ m.v 180 → False := neg_trans

theorem c4747 (m : Model) : m.v 11 ≤ m.v 68 → m.v 68 ≤ m.v 12 → ¬ m.v 11 ≤ m.v 12 → False := neg_trans

theorem c4753 (m : Model) : m.v 11 ≤ m.v 68 → m.v 68 ≤ m.v 26 → ¬ m.v 11 ≤ m.v 26 → False := neg_trans

theorem c4761 (m : Model) : m.v 11 ≤ m.v 68 → m.v 68 ≤ m.v 76 → ¬ m.v 11 ≤ m.v 76 → False := neg_trans

theorem c4762 (m : Model) : m.v 11 ≤ m.v 68 → m.v 68 ≤ m.v 82 → ¬ m.v 11 ≤ m.v 82 → False := neg_trans

theorem c4763 (m : Model) : m.v 11 ≤ m.v 68 → m.v 68 ≤ m.v 83 → ¬ m.v 11 ≤ m.v 83 → False := neg_trans

theorem c4768 (m : Model) : m.v 11 ≤ m.v 68 → m.v 68 ≤ m.v 180 → ¬ m.v 11 ≤ m.v 180 → False := neg_trans

theorem c4772 (m : Model) : m.v 11 ≤ m.v 69 → m.v 69 ≤ m.v 12 → ¬ m.v 11 ≤ m.v 12 → False := neg_trans

theorem c4773 (m : Model) : m.v 11 ≤ m.v 69 → m.v 69 ≤ m.v 13 → ¬ m.v 11 ≤ m.v 13 → False := neg_trans

theorem c4775 (m : Model) : m.v 11 ≤ m.v 69 → m.v 69 ≤ m.v 18 → ¬ m.v 11 ≤ m.v 18 → False := neg_trans

theorem c4788 (m : Model) : m.v 11 ≤ m.v 69 → m.v 69 ≤ m.v 83 → ¬ m.v 11 ≤ m.v 83 → False := neg_trans

theorem c4799 (m : Model) : m.v 11 ≤ m.v 74 → m.v 74 ≤ m.v 17 → ¬ m.v 11 ≤ m.v 17 → False := neg_trans

theorem c4823 (m : Model) : m.v 11 ≤ m.v 75 → m.v 75 ≤ m.v 12 → ¬ m.v 11 ≤ m.v 12 → False := neg_trans

theorem c4837 (m : Model) : m.v 11 ≤ m.v 75 → m.v 75 ≤ m.v 76 → ¬ m.v 11 ≤ m.v 76 → False := neg_trans

theorem c4839 (m : Model) : m.v 11 ≤ m.v 75 → m.v 75 ≤ m.v 83 → ¬ m.v 11 ≤ m.v 83 → False := neg_trans

theorem c4843 (m : Model) : m.v 11 ≤ m.v 75 → m.v 75 ≤ m.v 180 → ¬ m.v 11 ≤ m.v 180 → False := neg_trans

theorem c4848 (m : Model) : m.v 11 ≤ m.v 76 → m.v 76 ≤ m.v 12 → ¬ m.v 11 ≤ m.v 12 → False := neg_trans

theorem c4849 (m : Model) : m.v 11 ≤ m.v 76 → m.v 76 ≤ m.v 13 → ¬ m.v 11 ≤ m.v 13 → False := neg_trans

theorem c4851 (m : Model) : m.v 11 ≤ m.v 76 → m.v 76 ≤ m.v 20 → ¬ m.v 11 ≤ m.v 20 → False := neg_trans

theorem c4854 (m : Model) : m.v 11 ≤ m.v 76 → m.v 76 ≤ m.v 27 → ¬ m.v 11 ≤ m.v 27 → False := neg_trans

theorem c4858 (m : Model) : m.v 11 ≤ m.v 76 → m.v 76 ≤ m.v 67 → ¬ m.v 11 ≤ m.v 67 → False := neg_trans

theorem c4863 (m : Model) : m.v 11 ≤ m.v 76 → m.v 76 ≤ m.v 82 → ¬ m.v 11 ≤ m.v 82 → False := neg_trans

theorem c4864 (m : Model) : m.v 11 ≤ m.v 76 → m.v 76 ≤ m.v 83 → ¬ m.v 11 ≤ m.v 83 → False := neg_trans

theorem c4868 (m : Model) : m.v 11 ≤ m.v 76 → m.v 76 ≤ m.v 180 → ¬ m.v 11 ≤ m.v 180 → False := neg_trans

theorem c4869 (m : Model) : m.v 11 ≤ m.v 76 → m.v 76 ≤ m.v 181 → ¬ m.v 11 ≤ m.v 181 → False := neg_trans

theorem c4892 (m : Model) : m.v 11 ≤ m.v 82 → m.v 82 ≤ m.v 131 → ¬ m.v 11 ≤ m.v 131 → False := neg_trans

theorem c4919 (m : Model) : m.v 11 ≤ m.v 83 → m.v 83 ≤ m.v 132 → ¬ m.v 11 ≤ m.v 132 → False := neg_trans

theorem c4920 (m : Model) : m.v 11 ≤ m.v 83 → m.v 83 ≤ m.v 180 → ¬ m.v 11 ≤ m.v 180 → False := neg_trans

theorem c4921 (m : Model) : m.v 11 ≤ m.v 83 → m.v 83 ≤ m.v 181 → ¬ m.v 11 ≤ m.v 181 → False := neg_trans

theorem c4926 (m : Model) : m.v 11 ≤ m.v 90 → m.v 90 ≤ m.v 13 → ¬ m.v 11 ≤ m.v 13 → False := neg_trans

theorem c4945 (m : Model) : m.v 11 ≤ m.v 90 → m.v 90 ≤ m.v 180 → ¬ m.v 11 ≤ m.v 180 → False := neg_trans

theorem c4946 (m : Model) : m.v 11 ≤ m.v 90 → m.v 90 ≤ m.v 181 → ¬ m.v 11 ≤ m.v 181 → False := neg_trans

theorem c4953 (m : Model) : m.v 11 ≤ m.v 123 → m.v 123 ≤ m.v 20 → ¬ m.v 11 ≤ m.v 20 → False := neg_trans

theorem c4954 (m : Model) : m.v 11 ≤ m.v 123 → m.v 123 ≤ m.v 25 → ¬ m.v 11 ≤ m.v 25 → False := neg_trans

theorem c4963 (m : Model) : m.v 11 ≤ m.v 123 → m.v 123 ≤ m.v 74 → ¬ m.v 11 ≤ m.v 74 → False := neg_trans

theorem c4970 (m : Model) : m.v 11 ≤ m.v 123 → m.v 123 ≤ m.v 180 → ¬ m.v 11 ≤ m.v 180 → False := neg_trans

theorem c4974 (m : Model) : m.v 11 ≤ m.v 131 → m.v 131 ≤ m.v 12 → ¬ m.v 11 ≤ m.v 12 → False := neg_trans

theorem c4976 (m : Model) : m.v 11 ≤ m.v 131 → m.v 131 ≤ m.v 18 → ¬ m.v 11 ≤ m.v 18 → False := neg_trans

theorem c4979 (m : Model) : m.v 11 ≤ m.v 131 → m.v 131 ≤ m.v 25 → ¬ m.v 11 ≤ m.v 25 → False := neg_trans

theorem c4981 (m : Model) : m.v 11 ≤ m.v 131 → m.v 131 ≤ m.v 33 → ¬ m.v 11 ≤ m.v 33 → False := neg_trans

theorem c4984 (m : Model) : m.v 11 ≤ m.v 131 → m.v 131 ≤ m.v 66 → ¬ m.v 11 ≤ m.v 66 → False := neg_trans

theorem c4990 (m : Model) : m.v 11 ≤ m.v 131 → m.v 131 ≤ m.v 82 → ¬ m.v 11 ≤ m.v 82 → False := neg_trans

theorem c4991 (m : Model) : m.v 11 ≤ m.v 131 → m.v 131 ≤ m.v 83 → ¬ m.v 11 ≤ m.v 83 → False := neg_trans

theorem c4994 (m : Model) : m.v 11 ≤ m.v 131 → m.v 131 ≤ m.v 132 → ¬ m.v 11 ≤ m.v 132 → False := neg_trans

theorem c4995 (m : Model) : m.v 11 ≤ m.v 131 → m.v 131 ≤ m.v 180 → ¬ m.v 11 ≤ m.v 180 → False := neg_trans

theorem c4996 (m : Model) : m.v 11 ≤ m.v 131 → m.v 131 ≤ m.v 181 → ¬ m.v 11 ≤ m.v 181 → False := neg_trans

theorem c4999 (m : Model) : m.v 11 ≤ m.v 132 → m.v 132 ≤ m.v 13 → ¬ m.v 11 ≤ m.v 13 → False := neg_trans

theorem c5004 (m : Model) : m.v 11 ≤ m.v 132 → m.v 132 ≤ m.v 25 → ¬ m.v 11 ≤ m.v 25 → False := neg_trans

theorem c5009 (m : Model) : m.v 11 ≤ m.v 132 → m.v 132 ≤ m.v 66 → ¬ m.v 11 ≤ m.v 66 → False := neg_trans

theorem c5016 (m : Model) : m.v 11 ≤ m.v 132 → m.v 132 ≤ m.v 83 → ¬ m.v 11 ≤ m.v 83 → False := neg_trans

theorem c5020 (m : Model) : m.v 11 ≤ m.v 132 → m.v 132 ≤ m.v 180 → ¬ m.v 11 ≤ m.v 180 → False := neg_trans

theorem c5021 (m : Model) : m.v 11 ≤ m.v 132 → m.v 132 ≤ m.v 181 → ¬ m.v 11 ≤ m.v 181 → False := neg_trans

theorem c5024 (m : Model) : m.v 11 ≤ m.v 180 → m.v 180 ≤ m.v 12 → ¬ m.v 11 ≤ m.v 12 → False := neg_trans

theorem c5025 (m : Model) : m.v 11 ≤ m.v 180 → m.v 180 ≤ m.v 17 → ¬ m.v 11 ≤ m.v 17 → False := neg_trans

theorem c5026 (m : Model) : m.v 11 ≤ m.v 180 → m.v 180 ≤ m.v 18 → ¬ m.v 11 ≤ m.v 18 → False := neg_trans

theorem c5027 (m : Model) : m.v 11 ≤ m.v 180 → m.v 180 ≤ m.v 19 → ¬ m.v 11 ≤ m.v 19 → False := neg_trans

theorem c5030 (m : Model) : m.v 11 ≤ m.v 180 → m.v 180 ≤ m.v 27 → ¬ m.v 11 ≤ m.v 27 → False := neg_trans

theorem c5032 (m : Model) : m.v 11 ≤ m.v 180 → m.v 180 ≤ m.v 34 → ¬ m.v 11 ≤ m.v 34 → False := neg_trans

theorem c5033 (m : Model) : m.v 11 ≤ m.v 180 → m.v 180 ≤ m.v 41 → ¬ m.v 11 ≤ m.v 41 → False := neg_trans

theorem c5034 (m : Model) : m.v 11 ≤ m.v 180 → m.v 180 ≤ m.v 66 → ¬ m.v 11 ≤ m.v 66 → False := neg_trans

theorem c5039 (m : Model) : m.v 11 ≤ m.v 180 → m.v 180 ≤ m.v 76 → ¬ m.v 11 ≤ m.v 76 → False := neg_trans

theorem c5041 (m : Model) : m.v 11 ≤ m.v 180 → m.v 180 ≤ m.v 83 → ¬ m.v 11 ≤ m.v 83 → False := neg_trans

theorem c5042 (m : Model) : m.v 11 ≤ m.v 180 → m.v 180 ≤ m.v 90 → ¬ m.v 11 ≤ m.v 90 → False := neg_trans

theorem c5045 (m : Model) : m.v 11 ≤ m.v 180 → m.v 180 ≤ m.v 132 → ¬ m.v 11 ≤ m.v 132 → False := neg_trans

theorem c5046 (m : Model) : m.v 11 ≤ m.v 180 → m.v 180 ≤ m.v 181 → ¬ m.v 11 ≤ m.v 181 → False := neg_trans

theorem c5047 (m : Model) : m.v 11 ≤ m.v 180 → m.v 180 ≤ m.v 237 → ¬ m.v 11 ≤ m.v 237 → False := neg_trans

theorem c5049 (m : Model) : m.v 11 ≤ m.v 181 → m.v 181 ≤ m.v 13 → ¬ m.v 11 ≤ m.v 13 → False := neg_trans

theorem c5050 (m : Model) : m.v 11 ≤ m.v 181 → m.v 181 ≤ m.v 17 → ¬ m.v 11 ≤ m.v 17 → False := neg_trans

theorem c5051 (m : Model) : m.v 11 ≤ m.v 181 → m.v 181 ≤ m.v 18 → ¬ m.v 11 ≤ m.v 18 → False := neg_trans

theorem c5052 (m : Model) : m.v 11 ≤ m.v 181 → m.v 181 ≤ m.v 20 → ¬ m.v 11 ≤ m.v 20 → False := neg_trans

theorem c5058 (m : Model) : m.v 11 ≤ m.v 181 → m.v 181 ≤ m.v 41 → ¬ m.v 11 ≤ m.v 41 → False := neg_trans

theorem c5059 (m : Model) : m.v 11 ≤ m.v 181 → m.v 181 ≤ m.v 66 → ¬ m.v 11 ≤ m.v 66 → False := neg_trans

theorem c5060 (m : Model) : m.v 11 ≤ m.v 181 → m.v 181 ≤ m.v 67 → ¬ m.v 11 ≤ m.v 67 → False := neg_trans

theorem c5067 (m : Model) : m.v 11 ≤ m.v 181 → m.v 181 ≤ m.v 90 → ¬ m.v 11 ≤ m.v 90 → False := neg_trans

theorem c5072 (m : Model) : m.v 11 ≤ m.v 181 → m.v 181 ≤ m.v 237 → ¬ m.v 11 ≤ m.v 237 → False := neg_trans

theorem c5074 (m : Model) : m.v 11 ≤ m.v 237 → m.v 237 ≤ m.v 13 → ¬ m.v 11 ≤ m.v 13 → False := neg_trans

theorem c5075 (m : Model) : m.v 11 ≤ m.v 237 → m.v 237 ≤ m.v 18 → ¬ m.v 11 ≤ m.v 18 → False := neg_trans

theorem c5084 (m : Model) : m.v 11 ≤ m.v 237 → m.v 237 ≤ m.v 67 → ¬ m.v 11 ≤ m.v 67 → False := neg_trans

theorem c5100 (m : Model) : m.v 12 ≤ m.v 9 → m.v 9 ≤ m.v 13 → ¬ m.v 12 ≤ m.v 13 → False := neg_trans

theorem c5106 (m : Model) : m.v 12 ≤ m.v 9 → m.v 9 ≤ m.v 26 → ¬ m.v 12 ≤ m.v 26 → False := neg_trans

theorem c5108 (m : Model) : m.v 12 ≤ m.v 9 → m.v 9 ≤ m.v 33 → ¬ m.v 12 ≤ m.v 33 → False := neg_trans

theorem c5110 (m : Model) : m.v 12 ≤ m.v 9 → m.v 9 ≤ m.v 41 → ¬ m.v 12 ≤ m.v 41 → False := neg_trans

theorem c5116 (m : Model) : m.v 12 ≤ m.v 9 → m.v 9 ≤ m.v 75 → ¬ m.v 12 ≤ m.v 75 → False := neg_trans

theorem c5118 (m : Model) : m.v 12 ≤ m.v 9 → m.v 9 ≤ m.v 82 → ¬ m.v 12 ≤ m.v 82 → False := neg_trans

theorem c5120 (m : Model) : m.v 12 ≤ m.v 9 → m.v 9 ≤ m.v 90 → ¬ m.v 12 ≤ m.v 90 → False := neg_trans

theorem c5121 (m : Model) : m.v 12 ≤ m.v 9 → m.v 9 ≤ m.v 124 → ¬ m.v 12 ≤ m.v 124 → False := neg_trans

theorem c5123 (m : Model) : m.v 12 ≤ m.v 9 → m.v 9 ≤ m.v 139 → ¬ m.v 12 ≤ m.v 139 → False := neg_trans

theorem c5126 (m : Model) : m.v 12 ≤ m.v 10 → m.v 10 ≤ m.v 13 → ¬ m.v 12 ≤ m.v 13 → False := neg_trans

theorem c5129 (m : Model) : m.v 12 ≤ m.v 10 → m.v 10 ≤ m.v 19 → ¬ m.v 12 ≤ m.v 19 → False := neg_trans

theorem c5134 (m : Model) : m.v 12 ≤ m.v 10 → m.v 10 ≤ m.v 33 → ¬ m.v 12 ≤ m.v 33 → False := neg_trans

theorem c5136 (m : Model) : m.v 12 ≤ m.v 10 → m.v 10 ≤ m.v 41 → ¬ m.v 12 ≤ m.v 41 → False := neg_trans

theorem c5138 (m : Model) : m.v 12 ≤ m.v 10 → m.v 10 ≤ m.v 67 → ¬ m.v 12 ≤ m.v 67 → False := neg_trans

theorem c5139 (m : Model) : m.v 12 ≤ m.v 10 → m.v 10 ≤ m.v 68 → ¬ m.v 12 ≤ m.v 68 → False := neg_trans

theorem c5144 (m : Model) : m.v 12 ≤ m.v 10 → m.v 10 ≤ m.v 82 → ¬ m.v 12 ≤ m.v 82 → False := neg_trans

theorem c5145 (m : Model) : m.v 12 ≤ m.v 10 → m.v 10 ≤ m.v 83 → ¬ m.v 12 ≤ m.v 83 → False := neg_trans

theorem c5146 (m : Model) : m.v 12 ≤ m.v 10 → m.v 10 ≤ m.v 90 → ¬ m.v 12 ≤ m.v 90 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
