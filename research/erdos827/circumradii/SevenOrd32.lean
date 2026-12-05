import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c27185 (m : Model) : m.v 180 ≤ m.v 237 → m.v 237 ≤ m.v 82 → ¬ m.v 180 ≤ m.v 82 → False := neg_trans

theorem c27188 (m : Model) : m.v 180 ≤ m.v 237 → m.v 237 ≤ m.v 123 → ¬ m.v 180 ≤ m.v 123 → False := neg_trans

theorem c27189 (m : Model) : m.v 180 ≤ m.v 237 → m.v 237 ≤ m.v 124 → ¬ m.v 180 ≤ m.v 124 → False := neg_trans

theorem c27191 (m : Model) : m.v 180 ≤ m.v 237 → m.v 237 ≤ m.v 131 → ¬ m.v 180 ≤ m.v 131 → False := neg_trans

theorem c27204 (m : Model) : m.v 181 ≤ m.v 10 → m.v 10 ≤ m.v 33 → ¬ m.v 181 ≤ m.v 33 → False := neg_trans

theorem c27205 (m : Model) : m.v 181 ≤ m.v 10 → m.v 10 ≤ m.v 34 → ¬ m.v 181 ≤ m.v 34 → False := neg_trans

theorem c27206 (m : Model) : m.v 181 ≤ m.v 10 → m.v 10 ≤ m.v 41 → ¬ m.v 181 ≤ m.v 41 → False := neg_trans

theorem c27211 (m : Model) : m.v 181 ≤ m.v 10 → m.v 10 ≤ m.v 75 → ¬ m.v 181 ≤ m.v 75 → False := neg_trans

theorem c27213 (m : Model) : m.v 181 ≤ m.v 10 → m.v 10 ≤ m.v 82 → ¬ m.v 181 ≤ m.v 82 → False := neg_trans

theorem c27215 (m : Model) : m.v 181 ≤ m.v 10 → m.v 10 ≤ m.v 90 → ¬ m.v 181 ≤ m.v 90 → False := neg_trans

theorem c27217 (m : Model) : m.v 181 ≤ m.v 10 → m.v 10 ≤ m.v 124 → ¬ m.v 181 ≤ m.v 124 → False := neg_trans

theorem c27219 (m : Model) : m.v 181 ≤ m.v 10 → m.v 10 ≤ m.v 180 → ¬ m.v 181 ≤ m.v 180 → False := neg_trans

theorem c27221 (m : Model) : m.v 181 ≤ m.v 11 → m.v 11 ≤ m.v 10 → ¬ m.v 181 ≤ m.v 10 → False := neg_trans

theorem c27223 (m : Model) : m.v 181 ≤ m.v 11 → m.v 11 ≤ m.v 17 → ¬ m.v 181 ≤ m.v 17 → False := neg_trans

theorem c27225 (m : Model) : m.v 181 ≤ m.v 11 → m.v 11 ≤ m.v 20 → ¬ m.v 181 ≤ m.v 20 → False := neg_trans

theorem c27227 (m : Model) : m.v 181 ≤ m.v 11 → m.v 11 ≤ m.v 26 → ¬ m.v 181 ≤ m.v 26 → False := neg_trans

theorem c27230 (m : Model) : m.v 181 ≤ m.v 11 → m.v 11 ≤ m.v 34 → ¬ m.v 181 ≤ m.v 34 → False := neg_trans

theorem c27231 (m : Model) : m.v 181 ≤ m.v 11 → m.v 11 ≤ m.v 41 → ¬ m.v 181 ≤ m.v 41 → False := neg_trans

theorem c27232 (m : Model) : m.v 181 ≤ m.v 11 → m.v 11 ≤ m.v 66 → ¬ m.v 181 ≤ m.v 66 → False := neg_trans

theorem c27234 (m : Model) : m.v 181 ≤ m.v 11 → m.v 11 ≤ m.v 69 → ¬ m.v 181 ≤ m.v 69 → False := neg_trans

theorem c27236 (m : Model) : m.v 181 ≤ m.v 11 → m.v 11 ≤ m.v 75 → ¬ m.v 181 ≤ m.v 75 → False := neg_trans

theorem c27239 (m : Model) : m.v 181 ≤ m.v 11 → m.v 11 ≤ m.v 83 → ¬ m.v 181 ≤ m.v 83 → False := neg_trans

theorem c27240 (m : Model) : m.v 181 ≤ m.v 11 → m.v 11 ≤ m.v 90 → ¬ m.v 181 ≤ m.v 90 → False := neg_trans

theorem c27242 (m : Model) : m.v 181 ≤ m.v 11 → m.v 11 ≤ m.v 131 → ¬ m.v 181 ≤ m.v 131 → False := neg_trans

theorem c27243 (m : Model) : m.v 181 ≤ m.v 11 → m.v 11 ≤ m.v 132 → ¬ m.v 181 ≤ m.v 132 → False := neg_trans

theorem c27244 (m : Model) : m.v 181 ≤ m.v 11 → m.v 11 ≤ m.v 180 → ¬ m.v 181 ≤ m.v 180 → False := neg_trans

theorem c27246 (m : Model) : m.v 181 ≤ m.v 13 → m.v 13 ≤ m.v 10 → ¬ m.v 181 ≤ m.v 10 → False := neg_trans

theorem c27247 (m : Model) : m.v 181 ≤ m.v 13 → m.v 13 ≤ m.v 11 → ¬ m.v 181 ≤ m.v 11 → False := neg_trans

theorem c27249 (m : Model) : m.v 181 ≤ m.v 13 → m.v 13 ≤ m.v 18 → ¬ m.v 181 ≤ m.v 18 → False := neg_trans

theorem c27255 (m : Model) : m.v 181 ≤ m.v 13 → m.v 13 ≤ m.v 34 → ¬ m.v 181 ≤ m.v 34 → False := neg_trans

theorem c27257 (m : Model) : m.v 181 ≤ m.v 13 → m.v 13 ≤ m.v 66 → ¬ m.v 181 ≤ m.v 66 → False := neg_trans

theorem c27258 (m : Model) : m.v 181 ≤ m.v 13 → m.v 13 ≤ m.v 67 → ¬ m.v 181 ≤ m.v 67 → False := neg_trans

theorem c27264 (m : Model) : m.v 181 ≤ m.v 13 → m.v 13 ≤ m.v 83 → ¬ m.v 181 ≤ m.v 83 → False := neg_trans

theorem c27267 (m : Model) : m.v 181 ≤ m.v 13 → m.v 13 ≤ m.v 132 → ¬ m.v 181 ≤ m.v 132 → False := neg_trans

theorem c27271 (m : Model) : m.v 181 ≤ m.v 17 → m.v 17 ≤ m.v 10 → ¬ m.v 181 ≤ m.v 10 → False := neg_trans

theorem c27272 (m : Model) : m.v 181 ≤ m.v 17 → m.v 17 ≤ m.v 11 → ¬ m.v 181 ≤ m.v 11 → False := neg_trans

theorem c27273 (m : Model) : m.v 181 ≤ m.v 17 → m.v 17 ≤ m.v 13 → ¬ m.v 181 ≤ m.v 13 → False := neg_trans

theorem c27278 (m : Model) : m.v 181 ≤ m.v 17 → m.v 17 ≤ m.v 27 → ¬ m.v 181 ≤ m.v 27 → False := neg_trans

theorem c27281 (m : Model) : m.v 181 ≤ m.v 17 → m.v 17 ≤ m.v 41 → ¬ m.v 181 ≤ m.v 41 → False := neg_trans

theorem c27286 (m : Model) : m.v 181 ≤ m.v 17 → m.v 17 ≤ m.v 75 → ¬ m.v 181 ≤ m.v 75 → False := neg_trans

theorem c27293 (m : Model) : m.v 181 ≤ m.v 17 → m.v 17 ≤ m.v 139 → ¬ m.v 181 ≤ m.v 139 → False := neg_trans

theorem c27294 (m : Model) : m.v 181 ≤ m.v 17 → m.v 17 ≤ m.v 180 → ¬ m.v 181 ≤ m.v 180 → False := neg_trans

theorem c27296 (m : Model) : m.v 181 ≤ m.v 18 → m.v 18 ≤ m.v 10 → ¬ m.v 181 ≤ m.v 10 → False := neg_trans

theorem c27299 (m : Model) : m.v 181 ≤ m.v 18 → m.v 18 ≤ m.v 17 → ¬ m.v 181 ≤ m.v 17 → False := neg_trans

theorem c27304 (m : Model) : m.v 181 ≤ m.v 18 → m.v 18 ≤ m.v 33 → ¬ m.v 181 ≤ m.v 33 → False := neg_trans

theorem c27305 (m : Model) : m.v 181 ≤ m.v 18 → m.v 18 ≤ m.v 34 → ¬ m.v 181 ≤ m.v 34 → False := neg_trans

theorem c27306 (m : Model) : m.v 181 ≤ m.v 18 → m.v 18 ≤ m.v 41 → ¬ m.v 181 ≤ m.v 41 → False := neg_trans

theorem c27307 (m : Model) : m.v 181 ≤ m.v 18 → m.v 18 ≤ m.v 66 → ¬ m.v 181 ≤ m.v 66 → False := neg_trans

theorem c27319 (m : Model) : m.v 181 ≤ m.v 18 → m.v 18 ≤ m.v 180 → ¬ m.v 181 ≤ m.v 180 → False := neg_trans

theorem c27325 (m : Model) : m.v 181 ≤ m.v 20 → m.v 20 ≤ m.v 18 → ¬ m.v 181 ≤ m.v 18 → False := neg_trans

theorem c27330 (m : Model) : m.v 181 ≤ m.v 20 → m.v 20 ≤ m.v 34 → ¬ m.v 181 ≤ m.v 34 → False := neg_trans

theorem c27331 (m : Model) : m.v 181 ≤ m.v 20 → m.v 20 ≤ m.v 41 → ¬ m.v 181 ≤ m.v 41 → False := neg_trans

theorem c27378 (m : Model) : m.v 181 ≤ m.v 26 → m.v 26 ≤ m.v 25 → ¬ m.v 181 ≤ m.v 25 → False := neg_trans

theorem c27379 (m : Model) : m.v 181 ≤ m.v 26 → m.v 26 ≤ m.v 27 → ¬ m.v 181 ≤ m.v 27 → False := neg_trans

theorem c27382 (m : Model) : m.v 181 ≤ m.v 26 → m.v 26 ≤ m.v 41 → ¬ m.v 181 ≤ m.v 41 → False := neg_trans

theorem c27429 (m : Model) : m.v 181 ≤ m.v 33 → m.v 33 ≤ m.v 25 → ¬ m.v 181 ≤ m.v 25 → False := neg_trans

theorem c27432 (m : Model) : m.v 181 ≤ m.v 33 → m.v 33 ≤ m.v 34 → ¬ m.v 181 ≤ m.v 34 → False := neg_trans

theorem c27433 (m : Model) : m.v 181 ≤ m.v 33 → m.v 33 ≤ m.v 41 → ¬ m.v 181 ≤ m.v 41 → False := neg_trans

theorem c27435 (m : Model) : m.v 181 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 181 ≤ m.v 74 → False := neg_trans

theorem c27438 (m : Model) : m.v 181 ≤ m.v 33 → m.v 33 ≤ m.v 83 → ¬ m.v 181 ≤ m.v 83 → False := neg_trans

theorem c27440 (m : Model) : m.v 181 ≤ m.v 33 → m.v 33 ≤ m.v 123 → ¬ m.v 181 ≤ m.v 123 → False := neg_trans

theorem c27443 (m : Model) : m.v 181 ≤ m.v 33 → m.v 33 ≤ m.v 132 → ¬ m.v 181 ≤ m.v 132 → False := neg_trans

theorem c27449 (m : Model) : m.v 181 ≤ m.v 34 → m.v 34 ≤ m.v 11 → ¬ m.v 181 ≤ m.v 11 → False := neg_trans

theorem c27455 (m : Model) : m.v 181 ≤ m.v 34 → m.v 34 ≤ m.v 26 → ¬ m.v 181 ≤ m.v 26 → False := neg_trans

theorem c27458 (m : Model) : m.v 181 ≤ m.v 34 → m.v 34 ≤ m.v 41 → ¬ m.v 181 ≤ m.v 41 → False := neg_trans

theorem c27461 (m : Model) : m.v 181 ≤ m.v 34 → m.v 34 ≤ m.v 74 → ¬ m.v 181 ≤ m.v 74 → False := neg_trans

theorem c27462 (m : Model) : m.v 181 ≤ m.v 34 → m.v 34 ≤ m.v 76 → ¬ m.v 181 ≤ m.v 76 → False := neg_trans

theorem c27466 (m : Model) : m.v 181 ≤ m.v 34 → m.v 34 ≤ m.v 123 → ¬ m.v 181 ≤ m.v 123 → False := neg_trans

theorem c27467 (m : Model) : m.v 181 ≤ m.v 34 → m.v 34 ≤ m.v 125 → ¬ m.v 181 ≤ m.v 125 → False := neg_trans

theorem c27475 (m : Model) : m.v 181 ≤ m.v 41 → m.v 41 ≤ m.v 11 → ¬ m.v 181 ≤ m.v 11 → False := neg_trans

theorem c27476 (m : Model) : m.v 181 ≤ m.v 41 → m.v 41 ≤ m.v 13 → ¬ m.v 181 ≤ m.v 13 → False := neg_trans

theorem c27477 (m : Model) : m.v 181 ≤ m.v 41 → m.v 41 ≤ m.v 17 → ¬ m.v 181 ≤ m.v 17 → False := neg_trans

theorem c27478 (m : Model) : m.v 181 ≤ m.v 41 → m.v 41 ≤ m.v 18 → ¬ m.v 181 ≤ m.v 18 → False := neg_trans

theorem c27490 (m : Model) : m.v 181 ≤ m.v 41 → m.v 41 ≤ m.v 90 → ¬ m.v 181 ≤ m.v 90 → False := neg_trans

theorem c27491 (m : Model) : m.v 181 ≤ m.v 41 → m.v 41 ≤ m.v 124 → ¬ m.v 181 ≤ m.v 124 → False := neg_trans

theorem c27492 (m : Model) : m.v 181 ≤ m.v 41 → m.v 41 ≤ m.v 125 → ¬ m.v 181 ≤ m.v 125 → False := neg_trans

theorem c27493 (m : Model) : m.v 181 ≤ m.v 41 → m.v 41 ≤ m.v 131 → ¬ m.v 181 ≤ m.v 131 → False := neg_trans

theorem c27494 (m : Model) : m.v 181 ≤ m.v 41 → m.v 41 ≤ m.v 132 → ¬ m.v 181 ≤ m.v 132 → False := neg_trans

theorem c27495 (m : Model) : m.v 181 ≤ m.v 41 → m.v 41 ≤ m.v 139 → ¬ m.v 181 ≤ m.v 139 → False := neg_trans

theorem c27496 (m : Model) : m.v 181 ≤ m.v 41 → m.v 41 ≤ m.v 180 → ¬ m.v 181 ≤ m.v 180 → False := neg_trans

theorem c27499 (m : Model) : m.v 181 ≤ m.v 66 → m.v 66 ≤ m.v 10 → ¬ m.v 181 ≤ m.v 10 → False := neg_trans

theorem c27500 (m : Model) : m.v 181 ≤ m.v 66 → m.v 66 ≤ m.v 11 → ¬ m.v 181 ≤ m.v 11 → False := neg_trans

theorem c27501 (m : Model) : m.v 181 ≤ m.v 66 → m.v 66 ≤ m.v 13 → ¬ m.v 181 ≤ m.v 13 → False := neg_trans

theorem c27502 (m : Model) : m.v 181 ≤ m.v 66 → m.v 66 ≤ m.v 17 → ¬ m.v 181 ≤ m.v 17 → False := neg_trans

theorem c27503 (m : Model) : m.v 181 ≤ m.v 66 → m.v 66 ≤ m.v 18 → ¬ m.v 181 ≤ m.v 18 → False := neg_trans

theorem c27504 (m : Model) : m.v 181 ≤ m.v 66 → m.v 66 ≤ m.v 20 → ¬ m.v 181 ≤ m.v 20 → False := neg_trans

theorem c27505 (m : Model) : m.v 181 ≤ m.v 66 → m.v 66 ≤ m.v 25 → ¬ m.v 181 ≤ m.v 25 → False := neg_trans

theorem c27506 (m : Model) : m.v 181 ≤ m.v 66 → m.v 66 ≤ m.v 26 → ¬ m.v 181 ≤ m.v 26 → False := neg_trans

theorem c27507 (m : Model) : m.v 181 ≤ m.v 66 → m.v 66 ≤ m.v 27 → ¬ m.v 181 ≤ m.v 27 → False := neg_trans

theorem c27514 (m : Model) : m.v 181 ≤ m.v 66 → m.v 66 ≤ m.v 83 → ¬ m.v 181 ≤ m.v 83 → False := neg_trans

theorem c27515 (m : Model) : m.v 181 ≤ m.v 66 → m.v 66 ≤ m.v 90 → ¬ m.v 181 ≤ m.v 90 → False := neg_trans

theorem c27518 (m : Model) : m.v 181 ≤ m.v 66 → m.v 66 ≤ m.v 125 → ¬ m.v 181 ≤ m.v 125 → False := neg_trans

theorem c27520 (m : Model) : m.v 181 ≤ m.v 66 → m.v 66 ≤ m.v 132 → ¬ m.v 181 ≤ m.v 132 → False := neg_trans

theorem c27522 (m : Model) : m.v 181 ≤ m.v 66 → m.v 66 ≤ m.v 180 → ¬ m.v 181 ≤ m.v 180 → False := neg_trans

theorem c27526 (m : Model) : m.v 181 ≤ m.v 67 → m.v 67 ≤ m.v 13 → ¬ m.v 181 ≤ m.v 13 → False := neg_trans

theorem c27528 (m : Model) : m.v 181 ≤ m.v 67 → m.v 67 ≤ m.v 18 → ¬ m.v 181 ≤ m.v 18 → False := neg_trans

theorem c27530 (m : Model) : m.v 181 ≤ m.v 67 → m.v 67 ≤ m.v 25 → ¬ m.v 181 ≤ m.v 25 → False := neg_trans

theorem c27532 (m : Model) : m.v 181 ≤ m.v 67 → m.v 67 ≤ m.v 34 → ¬ m.v 181 ≤ m.v 34 → False := neg_trans

theorem c27537 (m : Model) : m.v 181 ≤ m.v 67 → m.v 67 ≤ m.v 76 → ¬ m.v 181 ≤ m.v 76 → False := neg_trans

theorem c27538 (m : Model) : m.v 181 ≤ m.v 67 → m.v 67 ≤ m.v 82 → ¬ m.v 181 ≤ m.v 82 → False := neg_trans

theorem c27540 (m : Model) : m.v 181 ≤ m.v 67 → m.v 67 ≤ m.v 90 → ¬ m.v 181 ≤ m.v 90 → False := neg_trans

theorem c27543 (m : Model) : m.v 181 ≤ m.v 67 → m.v 67 ≤ m.v 125 → ¬ m.v 181 ≤ m.v 125 → False := neg_trans

theorem c27547 (m : Model) : m.v 181 ≤ m.v 67 → m.v 67 ≤ m.v 180 → ¬ m.v 181 ≤ m.v 180 → False := neg_trans

theorem c27555 (m : Model) : m.v 181 ≤ m.v 69 → m.v 69 ≤ m.v 27 → ¬ m.v 181 ≤ m.v 27 → False := neg_trans

theorem c27556 (m : Model) : m.v 181 ≤ m.v 69 → m.v 69 ≤ m.v 34 → ¬ m.v 181 ≤ m.v 34 → False := neg_trans

theorem c27557 (m : Model) : m.v 181 ≤ m.v 69 → m.v 69 ≤ m.v 41 → ¬ m.v 181 ≤ m.v 41 → False := neg_trans

theorem c27559 (m : Model) : m.v 181 ≤ m.v 69 → m.v 69 ≤ m.v 67 → ¬ m.v 181 ≤ m.v 67 → False := neg_trans

theorem c27565 (m : Model) : m.v 181 ≤ m.v 69 → m.v 69 ≤ m.v 90 → ¬ m.v 181 ≤ m.v 90 → False := neg_trans

theorem c27566 (m : Model) : m.v 181 ≤ m.v 69 → m.v 69 ≤ m.v 123 → ¬ m.v 181 ≤ m.v 123 → False := neg_trans

theorem c27570 (m : Model) : m.v 181 ≤ m.v 69 → m.v 69 ≤ m.v 132 → ¬ m.v 181 ≤ m.v 132 → False := neg_trans

theorem c27581 (m : Model) : m.v 181 ≤ m.v 74 → m.v 74 ≤ m.v 27 → ¬ m.v 181 ≤ m.v 27 → False := neg_trans

theorem c27605 (m : Model) : m.v 181 ≤ m.v 75 → m.v 75 ≤ m.v 26 → ¬ m.v 181 ≤ m.v 26 → False := neg_trans

theorem c27606 (m : Model) : m.v 181 ≤ m.v 75 → m.v 75 ≤ m.v 27 → ¬ m.v 181 ≤ m.v 27 → False := neg_trans

theorem c27608 (m : Model) : m.v 181 ≤ m.v 75 → m.v 75 ≤ m.v 41 → ¬ m.v 181 ≤ m.v 41 → False := neg_trans

theorem c27615 (m : Model) : m.v 181 ≤ m.v 75 → m.v 75 ≤ m.v 83 → ¬ m.v 181 ≤ m.v 83 → False := neg_trans

theorem c27642 (m : Model) : m.v 181 ≤ m.v 76 → m.v 76 ≤ m.v 90 → ¬ m.v 181 ≤ m.v 90 → False := neg_trans

theorem c27643 (m : Model) : m.v 181 ≤ m.v 76 → m.v 76 ≤ m.v 123 → ¬ m.v 181 ≤ m.v 123 → False := neg_trans

theorem c27655 (m : Model) : m.v 181 ≤ m.v 82 → m.v 82 ≤ m.v 25 → ¬ m.v 181 ≤ m.v 25 → False := neg_trans

theorem c27658 (m : Model) : m.v 181 ≤ m.v 82 → m.v 82 ≤ m.v 34 → ¬ m.v 181 ≤ m.v 34 → False := neg_trans

theorem c27659 (m : Model) : m.v 181 ≤ m.v 82 → m.v 82 ≤ m.v 41 → ¬ m.v 181 ≤ m.v 41 → False := neg_trans

theorem c27666 (m : Model) : m.v 181 ≤ m.v 82 → m.v 82 ≤ m.v 83 → ¬ m.v 181 ≤ m.v 83 → False := neg_trans

theorem c27671 (m : Model) : m.v 181 ≤ m.v 82 → m.v 82 ≤ m.v 132 → ¬ m.v 181 ≤ m.v 132 → False := neg_trans

theorem c27688 (m : Model) : m.v 181 ≤ m.v 83 → m.v 83 ≤ m.v 69 → ¬ m.v 181 ≤ m.v 69 → False := neg_trans

theorem c27693 (m : Model) : m.v 181 ≤ m.v 83 → m.v 83 ≤ m.v 90 → ¬ m.v 181 ≤ m.v 90 → False := neg_trans

theorem c27694 (m : Model) : m.v 181 ≤ m.v 83 → m.v 83 ≤ m.v 123 → ¬ m.v 181 ≤ m.v 123 → False := neg_trans

theorem c27695 (m : Model) : m.v 181 ≤ m.v 83 → m.v 83 ≤ m.v 125 → ¬ m.v 181 ≤ m.v 125 → False := neg_trans

theorem c27703 (m : Model) : m.v 181 ≤ m.v 90 → m.v 90 ≤ m.v 11 → ¬ m.v 181 ≤ m.v 11 → False := neg_trans

theorem c27705 (m : Model) : m.v 181 ≤ m.v 90 → m.v 90 ≤ m.v 20 → ¬ m.v 181 ≤ m.v 20 → False := neg_trans

theorem c27707 (m : Model) : m.v 181 ≤ m.v 90 → m.v 90 ≤ m.v 27 → ¬ m.v 181 ≤ m.v 27 → False := neg_trans

theorem c27708 (m : Model) : m.v 181 ≤ m.v 90 → m.v 90 ≤ m.v 33 → ¬ m.v 181 ≤ m.v 33 → False := neg_trans

theorem c27709 (m : Model) : m.v 181 ≤ m.v 90 → m.v 90 ≤ m.v 34 → ¬ m.v 181 ≤ m.v 34 → False := neg_trans

theorem c27710 (m : Model) : m.v 181 ≤ m.v 90 → m.v 90 ≤ m.v 41 → ¬ m.v 181 ≤ m.v 41 → False := neg_trans

theorem c27711 (m : Model) : m.v 181 ≤ m.v 90 → m.v 90 ≤ m.v 66 → ¬ m.v 181 ≤ m.v 66 → False := neg_trans

theorem c27713 (m : Model) : m.v 181 ≤ m.v 90 → m.v 90 ≤ m.v 69 → ¬ m.v 181 ≤ m.v 69 → False := neg_trans

theorem c27720 (m : Model) : m.v 181 ≤ m.v 90 → m.v 90 ≤ m.v 125 → ¬ m.v 181 ≤ m.v 125 → False := neg_trans

theorem c27721 (m : Model) : m.v 181 ≤ m.v 90 → m.v 90 ≤ m.v 131 → ¬ m.v 181 ≤ m.v 131 → False := neg_trans

theorem c27722 (m : Model) : m.v 181 ≤ m.v 90 → m.v 90 ≤ m.v 132 → ¬ m.v 181 ≤ m.v 132 → False := neg_trans

theorem c27723 (m : Model) : m.v 181 ≤ m.v 90 → m.v 90 ≤ m.v 139 → ¬ m.v 181 ≤ m.v 139 → False := neg_trans

theorem c27724 (m : Model) : m.v 181 ≤ m.v 90 → m.v 90 ≤ m.v 180 → ¬ m.v 181 ≤ m.v 180 → False := neg_trans

theorem c27758 (m : Model) : m.v 181 ≤ m.v 124 → m.v 124 ≤ m.v 26 → ¬ m.v 181 ≤ m.v 26 → False := neg_trans

theorem c27759 (m : Model) : m.v 181 ≤ m.v 124 → m.v 124 ≤ m.v 27 → ¬ m.v 181 ≤ m.v 27 → False := neg_trans

theorem c27767 (m : Model) : m.v 181 ≤ m.v 124 → m.v 124 ≤ m.v 76 → ¬ m.v 181 ≤ m.v 76 → False := neg_trans

theorem c27810 (m : Model) : m.v 181 ≤ m.v 131 → m.v 131 ≤ m.v 33 → ¬ m.v 181 ≤ m.v 33 → False := neg_trans

theorem c27811 (m : Model) : m.v 181 ≤ m.v 131 → m.v 131 ≤ m.v 34 → ¬ m.v 181 ≤ m.v 34 → False := neg_trans

theorem c27819 (m : Model) : m.v 181 ≤ m.v 131 → m.v 131 ≤ m.v 83 → ¬ m.v 181 ≤ m.v 83 → False := neg_trans

theorem c27824 (m : Model) : m.v 181 ≤ m.v 131 → m.v 131 ≤ m.v 132 → ¬ m.v 181 ≤ m.v 132 → False := neg_trans

theorem c27837 (m : Model) : m.v 181 ≤ m.v 132 → m.v 132 ≤ m.v 34 → ¬ m.v 181 ≤ m.v 34 → False := neg_trans

theorem c27838 (m : Model) : m.v 181 ≤ m.v 132 → m.v 132 ≤ m.v 41 → ¬ m.v 181 ≤ m.v 41 → False := neg_trans

theorem c27855 (m : Model) : m.v 181 ≤ m.v 139 → m.v 139 ≤ m.v 13 → ¬ m.v 181 ≤ m.v 13 → False := neg_trans

theorem c27856 (m : Model) : m.v 181 ≤ m.v 139 → m.v 139 ≤ m.v 17 → ¬ m.v 181 ≤ m.v 17 → False := neg_trans

theorem c27857 (m : Model) : m.v 181 ≤ m.v 139 → m.v 139 ≤ m.v 18 → ¬ m.v 181 ≤ m.v 18 → False := neg_trans

theorem c27860 (m : Model) : m.v 181 ≤ m.v 139 → m.v 139 ≤ m.v 27 → ¬ m.v 181 ≤ m.v 27 → False := neg_trans

theorem c27861 (m : Model) : m.v 181 ≤ m.v 139 → m.v 139 ≤ m.v 33 → ¬ m.v 181 ≤ m.v 33 → False := neg_trans

theorem c27862 (m : Model) : m.v 181 ≤ m.v 139 → m.v 139 ≤ m.v 34 → ¬ m.v 181 ≤ m.v 34 → False := neg_trans

theorem c27863 (m : Model) : m.v 181 ≤ m.v 139 → m.v 139 ≤ m.v 41 → ¬ m.v 181 ≤ m.v 41 → False := neg_trans

theorem c27864 (m : Model) : m.v 181 ≤ m.v 139 → m.v 139 ≤ m.v 66 → ¬ m.v 181 ≤ m.v 66 → False := neg_trans

theorem c27865 (m : Model) : m.v 181 ≤ m.v 139 → m.v 139 ≤ m.v 67 → ¬ m.v 181 ≤ m.v 67 → False := neg_trans

theorem c27866 (m : Model) : m.v 181 ≤ m.v 139 → m.v 139 ≤ m.v 69 → ¬ m.v 181 ≤ m.v 69 → False := neg_trans

theorem c27870 (m : Model) : m.v 181 ≤ m.v 139 → m.v 139 ≤ m.v 83 → ¬ m.v 181 ≤ m.v 83 → False := neg_trans

theorem c27906 (m : Model) : m.v 181 ≤ m.v 188 → m.v 188 ≤ m.v 10 → ¬ m.v 181 ≤ m.v 10 → False := neg_trans

theorem c27907 (m : Model) : m.v 181 ≤ m.v 188 → m.v 188 ≤ m.v 13 → ¬ m.v 181 ≤ m.v 13 → False := neg_trans

theorem c27908 (m : Model) : m.v 181 ≤ m.v 188 → m.v 188 ≤ m.v 17 → ¬ m.v 181 ≤ m.v 17 → False := neg_trans

theorem c27909 (m : Model) : m.v 181 ≤ m.v 188 → m.v 188 ≤ m.v 20 → ¬ m.v 181 ≤ m.v 20 → False := neg_trans

theorem c27910 (m : Model) : m.v 181 ≤ m.v 188 → m.v 188 ≤ m.v 25 → ¬ m.v 181 ≤ m.v 25 → False := neg_trans

theorem c27914 (m : Model) : m.v 181 ≤ m.v 188 → m.v 188 ≤ m.v 34 → ¬ m.v 181 ≤ m.v 34 → False := neg_trans

theorem c27915 (m : Model) : m.v 181 ≤ m.v 188 → m.v 188 ≤ m.v 41 → ¬ m.v 181 ≤ m.v 41 → False := neg_trans

theorem c27916 (m : Model) : m.v 181 ≤ m.v 188 → m.v 188 ≤ m.v 66 → ¬ m.v 181 ≤ m.v 66 → False := neg_trans

theorem c27918 (m : Model) : m.v 181 ≤ m.v 188 → m.v 188 ≤ m.v 74 → ¬ m.v 181 ≤ m.v 74 → False := neg_trans

theorem c27922 (m : Model) : m.v 181 ≤ m.v 188 → m.v 188 ≤ m.v 83 → ¬ m.v 181 ≤ m.v 83 → False := neg_trans

theorem c27923 (m : Model) : m.v 181 ≤ m.v 188 → m.v 188 ≤ m.v 90 → ¬ m.v 181 ≤ m.v 90 → False := neg_trans

theorem c27924 (m : Model) : m.v 181 ≤ m.v 188 → m.v 188 ≤ m.v 123 → ¬ m.v 181 ≤ m.v 123 → False := neg_trans

theorem c27928 (m : Model) : m.v 181 ≤ m.v 188 → m.v 188 ≤ m.v 132 → ¬ m.v 181 ≤ m.v 132 → False := neg_trans

theorem c27929 (m : Model) : m.v 181 ≤ m.v 188 → m.v 188 ≤ m.v 139 → ¬ m.v 181 ≤ m.v 139 → False := neg_trans

theorem c27932 (m : Model) : m.v 181 ≤ m.v 237 → m.v 237 ≤ m.v 11 → ¬ m.v 181 ≤ m.v 11 → False := neg_trans

theorem c27933 (m : Model) : m.v 181 ≤ m.v 237 → m.v 237 ≤ m.v 13 → ¬ m.v 181 ≤ m.v 13 → False := neg_trans

theorem c27934 (m : Model) : m.v 181 ≤ m.v 237 → m.v 237 ≤ m.v 18 → ¬ m.v 181 ≤ m.v 18 → False := neg_trans

theorem c27935 (m : Model) : m.v 181 ≤ m.v 237 → m.v 237 ≤ m.v 20 → ¬ m.v 181 ≤ m.v 20 → False := neg_trans

theorem c27936 (m : Model) : m.v 181 ≤ m.v 237 → m.v 237 ≤ m.v 25 → ¬ m.v 181 ≤ m.v 25 → False := neg_trans

theorem c27938 (m : Model) : m.v 181 ≤ m.v 237 → m.v 237 ≤ m.v 27 → ¬ m.v 181 ≤ m.v 27 → False := neg_trans

theorem c27939 (m : Model) : m.v 181 ≤ m.v 237 → m.v 237 ≤ m.v 33 → ¬ m.v 181 ≤ m.v 33 → False := neg_trans

theorem c27940 (m : Model) : m.v 181 ≤ m.v 237 → m.v 237 ≤ m.v 34 → ¬ m.v 181 ≤ m.v 34 → False := neg_trans

theorem c27942 (m : Model) : m.v 181 ≤ m.v 237 → m.v 237 ≤ m.v 67 → ¬ m.v 181 ≤ m.v 67 → False := neg_trans

theorem c27944 (m : Model) : m.v 181 ≤ m.v 237 → m.v 237 ≤ m.v 74 → ¬ m.v 181 ≤ m.v 74 → False := neg_trans

theorem c27946 (m : Model) : m.v 181 ≤ m.v 237 → m.v 237 ≤ m.v 76 → ¬ m.v 181 ≤ m.v 76 → False := neg_trans

theorem c27948 (m : Model) : m.v 181 ≤ m.v 237 → m.v 237 ≤ m.v 83 → ¬ m.v 181 ≤ m.v 83 → False := neg_trans

theorem c27950 (m : Model) : m.v 181 ≤ m.v 237 → m.v 237 ≤ m.v 123 → ¬ m.v 181 ≤ m.v 123 → False := neg_trans

theorem c27952 (m : Model) : m.v 181 ≤ m.v 237 → m.v 237 ≤ m.v 125 → ¬ m.v 181 ≤ m.v 125 → False := neg_trans

theorem c27967 (m : Model) : m.v 188 ≤ m.v 10 → m.v 10 ≤ m.v 34 → ¬ m.v 188 ≤ m.v 34 → False := neg_trans

theorem c27976 (m : Model) : m.v 188 ≤ m.v 10 → m.v 10 ≤ m.v 83 → ¬ m.v 188 ≤ m.v 83 → False := neg_trans

theorem c27977 (m : Model) : m.v 188 ≤ m.v 10 → m.v 10 ≤ m.v 90 → ¬ m.v 188 ≤ m.v 90 → False := neg_trans

theorem c27979 (m : Model) : m.v 188 ≤ m.v 10 → m.v 10 ≤ m.v 124 → ¬ m.v 188 ≤ m.v 124 → False := neg_trans

theorem c27981 (m : Model) : m.v 188 ≤ m.v 10 → m.v 10 ≤ m.v 180 → ¬ m.v 188 ≤ m.v 180 → False := neg_trans

theorem c27982 (m : Model) : m.v 188 ≤ m.v 10 → m.v 10 ≤ m.v 181 → ¬ m.v 188 ≤ m.v 181 → False := neg_trans

theorem c27983 (m : Model) : m.v 188 ≤ m.v 12 → m.v 12 ≤ m.v 10 → ¬ m.v 188 ≤ m.v 10 → False := neg_trans

theorem c27993 (m : Model) : m.v 188 ≤ m.v 12 → m.v 12 ≤ m.v 41 → ¬ m.v 188 ≤ m.v 41 → False := neg_trans

theorem c27994 (m : Model) : m.v 188 ≤ m.v 12 → m.v 12 ≤ m.v 66 → ¬ m.v 188 ≤ m.v 66 → False := neg_trans

theorem c28004 (m : Model) : m.v 188 ≤ m.v 12 → m.v 12 ≤ m.v 131 → ¬ m.v 188 ≤ m.v 131 → False := neg_trans

theorem c28005 (m : Model) : m.v 188 ≤ m.v 12 → m.v 12 ≤ m.v 139 → ¬ m.v 188 ≤ m.v 139 → False := neg_trans

theorem c28006 (m : Model) : m.v 188 ≤ m.v 12 → m.v 12 ≤ m.v 180 → ¬ m.v 188 ≤ m.v 180 → False := neg_trans

theorem c28008 (m : Model) : m.v 188 ≤ m.v 13 → m.v 13 ≤ m.v 10 → ¬ m.v 188 ≤ m.v 10 → False := neg_trans

theorem c28009 (m : Model) : m.v 188 ≤ m.v 13 → m.v 13 ≤ m.v 12 → ¬ m.v 188 ≤ m.v 12 → False := neg_trans

theorem c28010 (m : Model) : m.v 188 ≤ m.v 13 → m.v 13 ≤ m.v 17 → ¬ m.v 188 ≤ m.v 17 → False := neg_trans

theorem c28014 (m : Model) : m.v 188 ≤ m.v 13 → m.v 13 ≤ m.v 26 → ¬ m.v 188 ≤ m.v 26 → False := neg_trans

theorem c28018 (m : Model) : m.v 188 ≤ m.v 13 → m.v 13 ≤ m.v 41 → ¬ m.v 188 ≤ m.v 41 → False := neg_trans

theorem c28019 (m : Model) : m.v 188 ≤ m.v 13 → m.v 13 ≤ m.v 66 → ¬ m.v 188 ≤ m.v 66 → False := neg_trans

theorem c28029 (m : Model) : m.v 188 ≤ m.v 13 → m.v 13 ≤ m.v 132 → ¬ m.v 188 ≤ m.v 132 → False := neg_trans

theorem c28030 (m : Model) : m.v 188 ≤ m.v 13 → m.v 13 ≤ m.v 139 → ¬ m.v 188 ≤ m.v 139 → False := neg_trans

theorem c28031 (m : Model) : m.v 188 ≤ m.v 13 → m.v 13 ≤ m.v 181 → ¬ m.v 188 ≤ m.v 181 → False := neg_trans

theorem c28033 (m : Model) : m.v 188 ≤ m.v 17 → m.v 17 ≤ m.v 10 → ¬ m.v 188 ≤ m.v 10 → False := neg_trans

theorem c28034 (m : Model) : m.v 188 ≤ m.v 17 → m.v 17 ≤ m.v 12 → ¬ m.v 188 ≤ m.v 12 → False := neg_trans

theorem c28035 (m : Model) : m.v 188 ≤ m.v 17 → m.v 17 ≤ m.v 13 → ¬ m.v 188 ≤ m.v 13 → False := neg_trans

theorem c28043 (m : Model) : m.v 188 ≤ m.v 17 → m.v 17 ≤ m.v 41 → ¬ m.v 188 ≤ m.v 41 → False := neg_trans

theorem c28048 (m : Model) : m.v 188 ≤ m.v 17 → m.v 17 ≤ m.v 75 → ¬ m.v 188 ≤ m.v 75 → False := neg_trans

theorem c28055 (m : Model) : m.v 188 ≤ m.v 17 → m.v 17 ≤ m.v 139 → ¬ m.v 188 ≤ m.v 139 → False := neg_trans

theorem c28056 (m : Model) : m.v 188 ≤ m.v 17 → m.v 17 ≤ m.v 180 → ¬ m.v 188 ≤ m.v 180 → False := neg_trans

theorem c28057 (m : Model) : m.v 188 ≤ m.v 17 → m.v 17 ≤ m.v 181 → ¬ m.v 188 ≤ m.v 181 → False := neg_trans

theorem c28059 (m : Model) : m.v 188 ≤ m.v 19 → m.v 19 ≤ m.v 12 → ¬ m.v 188 ≤ m.v 12 → False := neg_trans

theorem c28060 (m : Model) : m.v 188 ≤ m.v 19 → m.v 19 ≤ m.v 13 → ¬ m.v 188 ≤ m.v 13 → False := neg_trans

theorem c28066 (m : Model) : m.v 188 ≤ m.v 19 → m.v 19 ≤ m.v 33 → ¬ m.v 188 ≤ m.v 33 → False := neg_trans

theorem c28068 (m : Model) : m.v 188 ≤ m.v 19 → m.v 19 ≤ m.v 41 → ¬ m.v 188 ≤ m.v 41 → False := neg_trans

theorem c28069 (m : Model) : m.v 188 ≤ m.v 19 → m.v 19 ≤ m.v 66 → ¬ m.v 188 ≤ m.v 66 → False := neg_trans

theorem c28081 (m : Model) : m.v 188 ≤ m.v 19 → m.v 19 ≤ m.v 180 → ¬ m.v 188 ≤ m.v 180 → False := neg_trans

theorem c28084 (m : Model) : m.v 188 ≤ m.v 20 → m.v 20 ≤ m.v 12 → ¬ m.v 188 ≤ m.v 12 → False := neg_trans

theorem c28087 (m : Model) : m.v 188 ≤ m.v 20 → m.v 20 ≤ m.v 19 → ¬ m.v 188 ≤ m.v 19 → False := neg_trans

theorem c28092 (m : Model) : m.v 188 ≤ m.v 20 → m.v 20 ≤ m.v 34 → ¬ m.v 188 ≤ m.v 34 → False := neg_trans

theorem c28093 (m : Model) : m.v 188 ≤ m.v 20 → m.v 20 ≤ m.v 41 → ¬ m.v 188 ≤ m.v 41 → False := neg_trans

theorem c28106 (m : Model) : m.v 188 ≤ m.v 20 → m.v 20 ≤ m.v 181 → ¬ m.v 188 ≤ m.v 181 → False := neg_trans

theorem c28112 (m : Model) : m.v 188 ≤ m.v 25 → m.v 25 ≤ m.v 19 → ¬ m.v 188 ≤ m.v 19 → False := neg_trans

theorem c28113 (m : Model) : m.v 188 ≤ m.v 25 → m.v 25 ≤ m.v 20 → ¬ m.v 188 ≤ m.v 20 → False := neg_trans

theorem c28115 (m : Model) : m.v 188 ≤ m.v 25 → m.v 25 ≤ m.v 27 → ¬ m.v 188 ≤ m.v 27 → False := neg_trans

theorem c28123 (m : Model) : m.v 188 ≤ m.v 25 → m.v 25 ≤ m.v 82 → ¬ m.v 188 ≤ m.v 82 → False := neg_trans

theorem c28127 (m : Model) : m.v 188 ≤ m.v 25 → m.v 25 ≤ m.v 125 → ¬ m.v 188 ≤ m.v 125 → False := neg_trans

theorem c28128 (m : Model) : m.v 188 ≤ m.v 25 → m.v 25 ≤ m.v 131 → ¬ m.v 188 ≤ m.v 131 → False := neg_trans

theorem c28145 (m : Model) : m.v 188 ≤ m.v 26 → m.v 26 ≤ m.v 68 → ¬ m.v 188 ≤ m.v 68 → False := neg_trans

theorem c28146 (m : Model) : m.v 188 ≤ m.v 26 → m.v 26 ≤ m.v 74 → ¬ m.v 188 ≤ m.v 74 → False := neg_trans

theorem c28192 (m : Model) : m.v 188 ≤ m.v 33 → m.v 33 ≤ m.v 26 → ¬ m.v 188 ≤ m.v 26 → False := neg_trans

theorem c28193 (m : Model) : m.v 188 ≤ m.v 33 → m.v 33 ≤ m.v 27 → ¬ m.v 188 ≤ m.v 27 → False := neg_trans

theorem c28195 (m : Model) : m.v 188 ≤ m.v 33 → m.v 33 ≤ m.v 41 → ¬ m.v 188 ≤ m.v 41 → False := neg_trans

theorem c28197 (m : Model) : m.v 188 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 188 ≤ m.v 74 → False := neg_trans

theorem c28202 (m : Model) : m.v 188 ≤ m.v 33 → m.v 33 ≤ m.v 123 → ¬ m.v 188 ≤ m.v 123 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
