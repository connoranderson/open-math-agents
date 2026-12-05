import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c15250 (m : Model) : m.v 67 ≤ m.v 25 → m.v 25 ≤ m.v 124 → ¬ m.v 67 ≤ m.v 124 → False := neg_trans

theorem c15251 (m : Model) : m.v 67 ≤ m.v 25 → m.v 25 ≤ m.v 125 → ¬ m.v 67 ≤ m.v 125 → False := neg_trans

theorem c15252 (m : Model) : m.v 67 ≤ m.v 25 → m.v 25 ≤ m.v 131 → ¬ m.v 67 ≤ m.v 131 → False := neg_trans

theorem c15253 (m : Model) : m.v 67 ≤ m.v 25 → m.v 25 ≤ m.v 132 → ¬ m.v 67 ≤ m.v 132 → False := neg_trans

theorem c15264 (m : Model) : m.v 67 ≤ m.v 33 → m.v 33 ≤ m.v 19 → ¬ m.v 67 ≤ m.v 19 → False := neg_trans

theorem c15268 (m : Model) : m.v 67 ≤ m.v 33 → m.v 33 ≤ m.v 68 → ¬ m.v 67 ≤ m.v 68 → False := neg_trans

theorem c15269 (m : Model) : m.v 67 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 67 ≤ m.v 74 → False := neg_trans

theorem c15272 (m : Model) : m.v 67 ≤ m.v 33 → m.v 33 ≤ m.v 83 → ¬ m.v 67 ≤ m.v 83 → False := neg_trans

theorem c15277 (m : Model) : m.v 67 ≤ m.v 33 → m.v 33 ≤ m.v 132 → ¬ m.v 67 ≤ m.v 132 → False := neg_trans

theorem c15295 (m : Model) : m.v 67 ≤ m.v 34 → m.v 34 ≤ m.v 76 → ¬ m.v 67 ≤ m.v 76 → False := neg_trans

theorem c15299 (m : Model) : m.v 67 ≤ m.v 34 → m.v 34 ≤ m.v 123 → ¬ m.v 67 ≤ m.v 123 → False := neg_trans

theorem c15300 (m : Model) : m.v 67 ≤ m.v 34 → m.v 34 ≤ m.v 125 → ¬ m.v 67 ≤ m.v 125 → False := neg_trans

theorem c15301 (m : Model) : m.v 67 ≤ m.v 34 → m.v 34 ≤ m.v 131 → ¬ m.v 67 ≤ m.v 131 → False := neg_trans

theorem c15305 (m : Model) : m.v 67 ≤ m.v 34 → m.v 34 ≤ m.v 181 → ¬ m.v 67 ≤ m.v 181 → False := neg_trans

theorem c15310 (m : Model) : m.v 67 ≤ m.v 66 → m.v 66 ≤ m.v 12 → ¬ m.v 67 ≤ m.v 12 → False := neg_trans

theorem c15311 (m : Model) : m.v 67 ≤ m.v 66 → m.v 66 ≤ m.v 13 → ¬ m.v 67 ≤ m.v 13 → False := neg_trans

theorem c15312 (m : Model) : m.v 67 ≤ m.v 66 → m.v 66 ≤ m.v 17 → ¬ m.v 67 ≤ m.v 17 → False := neg_trans

theorem c15314 (m : Model) : m.v 67 ≤ m.v 66 → m.v 66 ≤ m.v 19 → ¬ m.v 67 ≤ m.v 19 → False := neg_trans

theorem c15315 (m : Model) : m.v 67 ≤ m.v 66 → m.v 66 ≤ m.v 20 → ¬ m.v 67 ≤ m.v 20 → False := neg_trans

theorem c15322 (m : Model) : m.v 67 ≤ m.v 66 → m.v 66 ≤ m.v 82 → ¬ m.v 67 ≤ m.v 82 → False := neg_trans

theorem c15323 (m : Model) : m.v 67 ≤ m.v 66 → m.v 66 ≤ m.v 83 → ¬ m.v 67 ≤ m.v 83 → False := neg_trans

theorem c15328 (m : Model) : m.v 67 ≤ m.v 66 → m.v 66 ≤ m.v 131 → ¬ m.v 67 ≤ m.v 131 → False := neg_trans

theorem c15329 (m : Model) : m.v 67 ≤ m.v 66 → m.v 66 ≤ m.v 132 → ¬ m.v 67 ≤ m.v 132 → False := neg_trans

theorem c15334 (m : Model) : m.v 67 ≤ m.v 68 → m.v 68 ≤ m.v 10 → ¬ m.v 67 ≤ m.v 10 → False := neg_trans

theorem c15336 (m : Model) : m.v 67 ≤ m.v 68 → m.v 68 ≤ m.v 12 → ¬ m.v 67 ≤ m.v 12 → False := neg_trans

theorem c15337 (m : Model) : m.v 67 ≤ m.v 68 → m.v 68 ≤ m.v 13 → ¬ m.v 67 ≤ m.v 13 → False := neg_trans

theorem c15340 (m : Model) : m.v 67 ≤ m.v 68 → m.v 68 ≤ m.v 19 → ¬ m.v 67 ≤ m.v 19 → False := neg_trans

theorem c15346 (m : Model) : m.v 67 ≤ m.v 68 → m.v 68 ≤ m.v 75 → ¬ m.v 67 ≤ m.v 75 → False := neg_trans

theorem c15347 (m : Model) : m.v 67 ≤ m.v 68 → m.v 68 ≤ m.v 76 → ¬ m.v 67 ≤ m.v 76 → False := neg_trans

theorem c15352 (m : Model) : m.v 67 ≤ m.v 68 → m.v 68 ≤ m.v 124 → ¬ m.v 67 ≤ m.v 124 → False := neg_trans

theorem c15371 (m : Model) : m.v 67 ≤ m.v 69 → m.v 69 ≤ m.v 74 → ¬ m.v 67 ≤ m.v 74 → False := neg_trans

theorem c15373 (m : Model) : m.v 67 ≤ m.v 69 → m.v 69 ≤ m.v 76 → ¬ m.v 67 ≤ m.v 76 → False := neg_trans

theorem c15374 (m : Model) : m.v 67 ≤ m.v 69 → m.v 69 ≤ m.v 82 → ¬ m.v 67 ≤ m.v 82 → False := neg_trans

theorem c15376 (m : Model) : m.v 67 ≤ m.v 69 → m.v 69 ≤ m.v 90 → ¬ m.v 67 ≤ m.v 90 → False := neg_trans

theorem c15377 (m : Model) : m.v 67 ≤ m.v 69 → m.v 69 ≤ m.v 123 → ¬ m.v 67 ≤ m.v 123 → False := neg_trans

theorem c15380 (m : Model) : m.v 67 ≤ m.v 69 → m.v 69 ≤ m.v 131 → ¬ m.v 67 ≤ m.v 131 → False := neg_trans

theorem c15382 (m : Model) : m.v 67 ≤ m.v 69 → m.v 69 ≤ m.v 139 → ¬ m.v 67 ≤ m.v 139 → False := neg_trans

theorem c15385 (m : Model) : m.v 67 ≤ m.v 74 → m.v 74 ≤ m.v 9 → ¬ m.v 67 ≤ m.v 9 → False := neg_trans

theorem c15391 (m : Model) : m.v 67 ≤ m.v 74 → m.v 74 ≤ m.v 18 → ¬ m.v 67 ≤ m.v 18 → False := neg_trans

theorem c15392 (m : Model) : m.v 67 ≤ m.v 74 → m.v 74 ≤ m.v 25 → ¬ m.v 67 ≤ m.v 25 → False := neg_trans

theorem c15414 (m : Model) : m.v 67 ≤ m.v 75 → m.v 75 ≤ m.v 12 → ¬ m.v 67 ≤ m.v 12 → False := neg_trans

theorem c15418 (m : Model) : m.v 67 ≤ m.v 75 → m.v 75 ≤ m.v 25 → ¬ m.v 67 ≤ m.v 25 → False := neg_trans

theorem c15421 (m : Model) : m.v 67 ≤ m.v 75 → m.v 75 ≤ m.v 68 → ¬ m.v 67 ≤ m.v 68 → False := neg_trans

theorem c15424 (m : Model) : m.v 67 ≤ m.v 75 → m.v 75 ≤ m.v 76 → ¬ m.v 67 ≤ m.v 76 → False := neg_trans

theorem c15425 (m : Model) : m.v 67 ≤ m.v 75 → m.v 75 ≤ m.v 82 → ¬ m.v 67 ≤ m.v 82 → False := neg_trans

theorem c15443 (m : Model) : m.v 67 ≤ m.v 76 → m.v 76 ≤ m.v 25 → ¬ m.v 67 ≤ m.v 25 → False := neg_trans

theorem c15446 (m : Model) : m.v 67 ≤ m.v 76 → m.v 76 ≤ m.v 68 → ¬ m.v 67 ≤ m.v 68 → False := neg_trans

theorem c15450 (m : Model) : m.v 67 ≤ m.v 76 → m.v 76 ≤ m.v 82 → ¬ m.v 67 ≤ m.v 82 → False := neg_trans

theorem c15451 (m : Model) : m.v 67 ≤ m.v 76 → m.v 76 ≤ m.v 83 → ¬ m.v 67 ≤ m.v 83 → False := neg_trans

theorem c15452 (m : Model) : m.v 67 ≤ m.v 76 → m.v 76 ≤ m.v 90 → ¬ m.v 67 ≤ m.v 90 → False := neg_trans

theorem c15459 (m : Model) : m.v 67 ≤ m.v 76 → m.v 76 ≤ m.v 181 → ¬ m.v 67 ≤ m.v 181 → False := neg_trans

theorem c15468 (m : Model) : m.v 67 ≤ m.v 82 → m.v 82 ≤ m.v 25 → ¬ m.v 67 ≤ m.v 25 → False := neg_trans

theorem c15469 (m : Model) : m.v 67 ≤ m.v 82 → m.v 82 ≤ m.v 33 → ¬ m.v 67 ≤ m.v 33 → False := neg_trans

theorem c15476 (m : Model) : m.v 67 ≤ m.v 82 → m.v 82 ≤ m.v 76 → ¬ m.v 67 ≤ m.v 76 → False := neg_trans

theorem c15484 (m : Model) : m.v 67 ≤ m.v 82 → m.v 82 ≤ m.v 180 → ¬ m.v 67 ≤ m.v 180 → False := neg_trans

theorem c15491 (m : Model) : m.v 67 ≤ m.v 83 → m.v 83 ≤ m.v 13 → ¬ m.v 67 ≤ m.v 13 → False := neg_trans

theorem c15494 (m : Model) : m.v 67 ≤ m.v 83 → m.v 83 ≤ m.v 25 → ¬ m.v 67 ≤ m.v 25 → False := neg_trans

theorem c15504 (m : Model) : m.v 67 ≤ m.v 83 → m.v 83 ≤ m.v 90 → ¬ m.v 67 ≤ m.v 90 → False := neg_trans

theorem c15505 (m : Model) : m.v 67 ≤ m.v 83 → m.v 83 ≤ m.v 123 → ¬ m.v 67 ≤ m.v 123 → False := neg_trans

theorem c15511 (m : Model) : m.v 67 ≤ m.v 83 → m.v 83 ≤ m.v 181 → ¬ m.v 67 ≤ m.v 181 → False := neg_trans

theorem c15517 (m : Model) : m.v 67 ≤ m.v 90 → m.v 90 ≤ m.v 13 → ¬ m.v 67 ≤ m.v 13 → False := neg_trans

theorem c15524 (m : Model) : m.v 67 ≤ m.v 90 → m.v 90 ≤ m.v 69 → ¬ m.v 67 ≤ m.v 69 → False := neg_trans

theorem c15533 (m : Model) : m.v 67 ≤ m.v 90 → m.v 90 ≤ m.v 132 → ¬ m.v 67 ≤ m.v 132 → False := neg_trans

theorem c15538 (m : Model) : m.v 67 ≤ m.v 123 → m.v 123 ≤ m.v 9 → ¬ m.v 67 ≤ m.v 9 → False := neg_trans

theorem c15571 (m : Model) : m.v 67 ≤ m.v 124 → m.v 124 ≤ m.v 25 → ¬ m.v 67 ≤ m.v 25 → False := neg_trans

theorem c15574 (m : Model) : m.v 67 ≤ m.v 124 → m.v 124 ≤ m.v 68 → ¬ m.v 67 ≤ m.v 68 → False := neg_trans

theorem c15577 (m : Model) : m.v 67 ≤ m.v 124 → m.v 124 ≤ m.v 75 → ¬ m.v 67 ≤ m.v 75 → False := neg_trans

theorem c15582 (m : Model) : m.v 67 ≤ m.v 124 → m.v 124 ≤ m.v 125 → ¬ m.v 67 ≤ m.v 125 → False := neg_trans

theorem c15583 (m : Model) : m.v 67 ≤ m.v 124 → m.v 124 ≤ m.v 131 → ¬ m.v 67 ≤ m.v 131 → False := neg_trans

theorem c15594 (m : Model) : m.v 67 ≤ m.v 125 → m.v 125 ≤ m.v 19 → ¬ m.v 67 ≤ m.v 19 → False := neg_trans

theorem c15596 (m : Model) : m.v 67 ≤ m.v 125 → m.v 125 ≤ m.v 25 → ¬ m.v 67 ≤ m.v 25 → False := neg_trans

theorem c15597 (m : Model) : m.v 67 ≤ m.v 125 → m.v 125 ≤ m.v 34 → ¬ m.v 67 ≤ m.v 34 → False := neg_trans

theorem c15599 (m : Model) : m.v 67 ≤ m.v 125 → m.v 125 ≤ m.v 68 → ¬ m.v 67 ≤ m.v 68 → False := neg_trans

theorem c15601 (m : Model) : m.v 67 ≤ m.v 125 → m.v 125 ≤ m.v 74 → ¬ m.v 67 ≤ m.v 74 → False := neg_trans

theorem c15602 (m : Model) : m.v 67 ≤ m.v 125 → m.v 125 ≤ m.v 75 → ¬ m.v 67 ≤ m.v 75 → False := neg_trans

theorem c15603 (m : Model) : m.v 67 ≤ m.v 125 → m.v 125 ≤ m.v 76 → ¬ m.v 67 ≤ m.v 76 → False := neg_trans

theorem c15604 (m : Model) : m.v 67 ≤ m.v 125 → m.v 125 ≤ m.v 83 → ¬ m.v 67 ≤ m.v 83 → False := neg_trans

theorem c15609 (m : Model) : m.v 67 ≤ m.v 125 → m.v 125 ≤ m.v 132 → ¬ m.v 67 ≤ m.v 132 → False := neg_trans

theorem c15612 (m : Model) : m.v 67 ≤ m.v 125 → m.v 125 ≤ m.v 181 → ¬ m.v 67 ≤ m.v 181 → False := neg_trans

theorem c15622 (m : Model) : m.v 67 ≤ m.v 131 → m.v 131 ≤ m.v 33 → ¬ m.v 67 ≤ m.v 33 → False := neg_trans

theorem c15642 (m : Model) : m.v 67 ≤ m.v 132 → m.v 132 ≤ m.v 13 → ¬ m.v 67 ≤ m.v 13 → False := neg_trans

theorem c15662 (m : Model) : m.v 67 ≤ m.v 132 → m.v 132 ≤ m.v 139 → ¬ m.v 67 ≤ m.v 139 → False := neg_trans

theorem c15677 (m : Model) : m.v 67 ≤ m.v 139 → m.v 139 ≤ m.v 69 → ¬ m.v 67 ≤ m.v 69 → False := neg_trans

theorem c15696 (m : Model) : m.v 67 ≤ m.v 180 → m.v 180 ≤ m.v 19 → ¬ m.v 67 ≤ m.v 19 → False := neg_trans

theorem c15706 (m : Model) : m.v 67 ≤ m.v 180 → m.v 180 ≤ m.v 83 → ¬ m.v 67 ≤ m.v 83 → False := neg_trans

theorem c15707 (m : Model) : m.v 67 ≤ m.v 180 → m.v 180 ≤ m.v 90 → ¬ m.v 67 ≤ m.v 90 → False := neg_trans

theorem c15710 (m : Model) : m.v 67 ≤ m.v 180 → m.v 180 ≤ m.v 125 → ¬ m.v 67 ≤ m.v 125 → False := neg_trans

theorem c15712 (m : Model) : m.v 67 ≤ m.v 180 → m.v 180 ≤ m.v 132 → ¬ m.v 67 ≤ m.v 132 → False := neg_trans

theorem c15713 (m : Model) : m.v 67 ≤ m.v 180 → m.v 180 ≤ m.v 139 → ¬ m.v 67 ≤ m.v 139 → False := neg_trans

theorem c15718 (m : Model) : m.v 67 ≤ m.v 181 → m.v 181 ≤ m.v 13 → ¬ m.v 67 ≤ m.v 13 → False := neg_trans

theorem c15724 (m : Model) : m.v 67 ≤ m.v 181 → m.v 181 ≤ m.v 34 → ¬ m.v 67 ≤ m.v 34 → False := neg_trans

theorem c15732 (m : Model) : m.v 67 ≤ m.v 181 → m.v 181 ≤ m.v 90 → ¬ m.v 67 ≤ m.v 90 → False := neg_trans

theorem c15735 (m : Model) : m.v 67 ≤ m.v 181 → m.v 181 ≤ m.v 125 → ¬ m.v 67 ≤ m.v 125 → False := neg_trans

theorem c15738 (m : Model) : m.v 67 ≤ m.v 181 → m.v 181 ≤ m.v 139 → ¬ m.v 67 ≤ m.v 139 → False := neg_trans

theorem c15792 (m : Model) : m.v 68 ≤ m.v 10 → m.v 10 ≤ m.v 9 → ¬ m.v 68 ≤ m.v 9 → False := neg_trans

theorem c15795 (m : Model) : m.v 68 ≤ m.v 10 → m.v 10 ≤ m.v 13 → ¬ m.v 68 ≤ m.v 13 → False := neg_trans

theorem c15798 (m : Model) : m.v 68 ≤ m.v 10 → m.v 10 ≤ m.v 19 → ¬ m.v 68 ≤ m.v 19 → False := neg_trans

theorem c15845 (m : Model) : m.v 68 ≤ m.v 12 → m.v 12 ≤ m.v 13 → ¬ m.v 68 ≤ m.v 13 → False := neg_trans

theorem c15852 (m : Model) : m.v 68 ≤ m.v 12 → m.v 12 ≤ m.v 41 → ¬ m.v 68 ≤ m.v 41 → False := neg_trans

theorem c15853 (m : Model) : m.v 68 ≤ m.v 12 → m.v 12 ≤ m.v 66 → ¬ m.v 68 ≤ m.v 66 → False := neg_trans

theorem c15854 (m : Model) : m.v 68 ≤ m.v 12 → m.v 12 ≤ m.v 67 → ¬ m.v 68 ≤ m.v 67 → False := neg_trans

theorem c15856 (m : Model) : m.v 68 ≤ m.v 12 → m.v 12 ≤ m.v 74 → ¬ m.v 68 ≤ m.v 74 → False := neg_trans

theorem c15865 (m : Model) : m.v 68 ≤ m.v 12 → m.v 12 ≤ m.v 180 → ¬ m.v 68 ≤ m.v 180 → False := neg_trans

theorem c15874 (m : Model) : m.v 68 ≤ m.v 13 → m.v 13 ≤ m.v 19 → ¬ m.v 68 ≤ m.v 19 → False := neg_trans

theorem c15883 (m : Model) : m.v 68 ≤ m.v 13 → m.v 13 ≤ m.v 75 → ¬ m.v 68 ≤ m.v 75 → False := neg_trans

theorem c15893 (m : Model) : m.v 68 ≤ m.v 17 → m.v 17 ≤ m.v 9 → ¬ m.v 68 ≤ m.v 9 → False := neg_trans

theorem c15897 (m : Model) : m.v 68 ≤ m.v 17 → m.v 17 ≤ m.v 13 → ¬ m.v 68 ≤ m.v 13 → False := neg_trans

theorem c15899 (m : Model) : m.v 68 ≤ m.v 17 → m.v 17 ≤ m.v 19 → ¬ m.v 68 ≤ m.v 19 → False := neg_trans

theorem c15905 (m : Model) : m.v 68 ≤ m.v 17 → m.v 17 ≤ m.v 67 → ¬ m.v 68 ≤ m.v 67 → False := neg_trans

theorem c15906 (m : Model) : m.v 68 ≤ m.v 17 → m.v 17 ≤ m.v 69 → ¬ m.v 68 ≤ m.v 69 → False := neg_trans

theorem c15915 (m : Model) : m.v 68 ≤ m.v 17 → m.v 17 ≤ m.v 139 → ¬ m.v 68 ≤ m.v 139 → False := neg_trans

theorem c15931 (m : Model) : m.v 68 ≤ m.v 18 → m.v 18 ≤ m.v 69 → ¬ m.v 68 ≤ m.v 69 → False := neg_trans

theorem c15933 (m : Model) : m.v 68 ≤ m.v 18 → m.v 18 ≤ m.v 82 → ¬ m.v 68 ≤ m.v 82 → False := neg_trans

theorem c15936 (m : Model) : m.v 68 ≤ m.v 18 → m.v 18 ≤ m.v 124 → ¬ m.v 68 ≤ m.v 124 → False := neg_trans

theorem c15937 (m : Model) : m.v 68 ≤ m.v 18 → m.v 18 ≤ m.v 125 → ¬ m.v 68 ≤ m.v 125 → False := neg_trans

theorem c15940 (m : Model) : m.v 68 ≤ m.v 18 → m.v 18 ≤ m.v 139 → ¬ m.v 68 ≤ m.v 139 → False := neg_trans

theorem c15948 (m : Model) : m.v 68 ≤ m.v 19 → m.v 19 ≤ m.v 17 → ¬ m.v 68 ≤ m.v 17 → False := neg_trans

theorem c15949 (m : Model) : m.v 68 ≤ m.v 19 → m.v 19 ≤ m.v 18 → ¬ m.v 68 ≤ m.v 18 → False := neg_trans

theorem c15950 (m : Model) : m.v 68 ≤ m.v 19 → m.v 19 ≤ m.v 20 → ¬ m.v 68 ≤ m.v 20 → False := neg_trans

theorem c15951 (m : Model) : m.v 68 ≤ m.v 19 → m.v 19 ≤ m.v 26 → ¬ m.v 68 ≤ m.v 26 → False := neg_trans

theorem c15952 (m : Model) : m.v 68 ≤ m.v 19 → m.v 19 ≤ m.v 33 → ¬ m.v 68 ≤ m.v 33 → False := neg_trans

theorem c15953 (m : Model) : m.v 68 ≤ m.v 19 → m.v 19 ≤ m.v 41 → ¬ m.v 68 ≤ m.v 41 → False := neg_trans

theorem c15954 (m : Model) : m.v 68 ≤ m.v 19 → m.v 19 ≤ m.v 66 → ¬ m.v 68 ≤ m.v 66 → False := neg_trans

theorem c15955 (m : Model) : m.v 68 ≤ m.v 19 → m.v 19 ≤ m.v 67 → ¬ m.v 68 ≤ m.v 67 → False := neg_trans

theorem c15956 (m : Model) : m.v 68 ≤ m.v 19 → m.v 19 ≤ m.v 69 → ¬ m.v 68 ≤ m.v 69 → False := neg_trans

theorem c15957 (m : Model) : m.v 68 ≤ m.v 19 → m.v 19 ≤ m.v 75 → ¬ m.v 68 ≤ m.v 75 → False := neg_trans

theorem c15958 (m : Model) : m.v 68 ≤ m.v 19 → m.v 19 ≤ m.v 82 → ¬ m.v 68 ≤ m.v 82 → False := neg_trans

theorem c15960 (m : Model) : m.v 68 ≤ m.v 19 → m.v 19 ≤ m.v 123 → ¬ m.v 68 ≤ m.v 123 → False := neg_trans

theorem c15962 (m : Model) : m.v 68 ≤ m.v 19 → m.v 19 ≤ m.v 125 → ¬ m.v 68 ≤ m.v 125 → False := neg_trans

theorem c15966 (m : Model) : m.v 68 ≤ m.v 19 → m.v 19 ≤ m.v 180 → ¬ m.v 68 ≤ m.v 180 → False := neg_trans

theorem c15984 (m : Model) : m.v 68 ≤ m.v 20 → m.v 20 ≤ m.v 83 → ¬ m.v 68 ≤ m.v 83 → False := neg_trans

theorem c15986 (m : Model) : m.v 68 ≤ m.v 20 → m.v 20 ≤ m.v 123 → ¬ m.v 68 ≤ m.v 123 → False := neg_trans

theorem c15989 (m : Model) : m.v 68 ≤ m.v 20 → m.v 20 ≤ m.v 131 → ¬ m.v 68 ≤ m.v 131 → False := neg_trans

theorem c16001 (m : Model) : m.v 68 ≤ m.v 26 → m.v 26 ≤ m.v 19 → ¬ m.v 68 ≤ m.v 19 → False := neg_trans

theorem c16002 (m : Model) : m.v 68 ≤ m.v 26 → m.v 26 ≤ m.v 20 → ¬ m.v 68 ≤ m.v 20 → False := neg_trans

theorem c16003 (m : Model) : m.v 68 ≤ m.v 26 → m.v 26 ≤ m.v 33 → ¬ m.v 68 ≤ m.v 33 → False := neg_trans

theorem c16004 (m : Model) : m.v 68 ≤ m.v 26 → m.v 26 ≤ m.v 41 → ¬ m.v 68 ≤ m.v 41 → False := neg_trans

theorem c16005 (m : Model) : m.v 68 ≤ m.v 26 → m.v 26 ≤ m.v 66 → ¬ m.v 68 ≤ m.v 66 → False := neg_trans

theorem c16006 (m : Model) : m.v 68 ≤ m.v 26 → m.v 26 ≤ m.v 74 → ¬ m.v 68 ≤ m.v 74 → False := neg_trans

theorem c16008 (m : Model) : m.v 68 ≤ m.v 26 → m.v 26 ≤ m.v 76 → ¬ m.v 68 ≤ m.v 76 → False := neg_trans

theorem c16009 (m : Model) : m.v 68 ≤ m.v 26 → m.v 26 ≤ m.v 82 → ¬ m.v 68 ≤ m.v 82 → False := neg_trans

theorem c16010 (m : Model) : m.v 68 ≤ m.v 26 → m.v 26 ≤ m.v 90 → ¬ m.v 68 ≤ m.v 90 → False := neg_trans

theorem c16011 (m : Model) : m.v 68 ≤ m.v 26 → m.v 26 ≤ m.v 123 → ¬ m.v 68 ≤ m.v 123 → False := neg_trans

theorem c16013 (m : Model) : m.v 68 ≤ m.v 26 → m.v 26 ≤ m.v 125 → ¬ m.v 68 ≤ m.v 125 → False := neg_trans

theorem c16014 (m : Model) : m.v 68 ≤ m.v 26 → m.v 26 ≤ m.v 131 → ¬ m.v 68 ≤ m.v 131 → False := neg_trans

theorem c16015 (m : Model) : m.v 68 ≤ m.v 26 → m.v 26 ≤ m.v 139 → ¬ m.v 68 ≤ m.v 139 → False := neg_trans

theorem c16016 (m : Model) : m.v 68 ≤ m.v 26 → m.v 26 ≤ m.v 180 → ¬ m.v 68 ≤ m.v 180 → False := neg_trans

theorem c16031 (m : Model) : m.v 68 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 68 ≤ m.v 74 → False := neg_trans

theorem c16032 (m : Model) : m.v 68 ≤ m.v 33 → m.v 33 ≤ m.v 75 → ¬ m.v 68 ≤ m.v 75 → False := neg_trans

theorem c16036 (m : Model) : m.v 68 ≤ m.v 33 → m.v 33 ≤ m.v 123 → ¬ m.v 68 ≤ m.v 123 → False := neg_trans

theorem c16037 (m : Model) : m.v 68 ≤ m.v 33 → m.v 33 ≤ m.v 124 → ¬ m.v 68 ≤ m.v 124 → False := neg_trans

theorem c16039 (m : Model) : m.v 68 ≤ m.v 33 → m.v 33 ≤ m.v 132 → ¬ m.v 68 ≤ m.v 132 → False := neg_trans

theorem c16041 (m : Model) : m.v 68 ≤ m.v 33 → m.v 33 ≤ m.v 180 → ¬ m.v 68 ≤ m.v 180 → False := neg_trans

theorem c16044 (m : Model) : m.v 68 ≤ m.v 41 → m.v 41 ≤ m.v 9 → ¬ m.v 68 ≤ m.v 9 → False := neg_trans

theorem c16055 (m : Model) : m.v 68 ≤ m.v 41 → m.v 41 ≤ m.v 69 → ¬ m.v 68 ≤ m.v 69 → False := neg_trans

theorem c16061 (m : Model) : m.v 68 ≤ m.v 41 → m.v 41 ≤ m.v 124 → ¬ m.v 68 ≤ m.v 124 → False := neg_trans

theorem c16063 (m : Model) : m.v 68 ≤ m.v 41 → m.v 41 ≤ m.v 131 → ¬ m.v 68 ≤ m.v 131 → False := neg_trans

theorem c16073 (m : Model) : m.v 68 ≤ m.v 66 → m.v 66 ≤ m.v 13 → ¬ m.v 68 ≤ m.v 13 → False := neg_trans

theorem c16078 (m : Model) : m.v 68 ≤ m.v 66 → m.v 66 ≤ m.v 26 → ¬ m.v 68 ≤ m.v 26 → False := neg_trans

theorem c16084 (m : Model) : m.v 68 ≤ m.v 66 → m.v 66 ≤ m.v 82 → ¬ m.v 68 ≤ m.v 82 → False := neg_trans

theorem c16086 (m : Model) : m.v 68 ≤ m.v 66 → m.v 66 ≤ m.v 90 → ¬ m.v 68 ≤ m.v 90 → False := neg_trans

theorem c16089 (m : Model) : m.v 68 ≤ m.v 66 → m.v 66 ≤ m.v 125 → ¬ m.v 68 ≤ m.v 125 → False := neg_trans

theorem c16090 (m : Model) : m.v 68 ≤ m.v 66 → m.v 66 ≤ m.v 131 → ¬ m.v 68 ≤ m.v 131 → False := neg_trans

theorem c16092 (m : Model) : m.v 68 ≤ m.v 66 → m.v 66 ≤ m.v 139 → ¬ m.v 68 ≤ m.v 139 → False := neg_trans

theorem c16093 (m : Model) : m.v 68 ≤ m.v 66 → m.v 66 ≤ m.v 180 → ¬ m.v 68 ≤ m.v 180 → False := neg_trans

theorem c16104 (m : Model) : m.v 68 ≤ m.v 67 → m.v 67 ≤ m.v 33 → ¬ m.v 68 ≤ m.v 33 → False := neg_trans

theorem c16108 (m : Model) : m.v 68 ≤ m.v 67 → m.v 67 ≤ m.v 75 → ¬ m.v 68 ≤ m.v 75 → False := neg_trans

theorem c16109 (m : Model) : m.v 68 ≤ m.v 67 → m.v 67 ≤ m.v 76 → ¬ m.v 68 ≤ m.v 76 → False := neg_trans

theorem c16112 (m : Model) : m.v 68 ≤ m.v 67 → m.v 67 ≤ m.v 90 → ¬ m.v 68 ≤ m.v 90 → False := neg_trans

theorem c16114 (m : Model) : m.v 68 ≤ m.v 67 → m.v 67 ≤ m.v 124 → ¬ m.v 68 ≤ m.v 124 → False := neg_trans

theorem c16115 (m : Model) : m.v 68 ≤ m.v 67 → m.v 67 ≤ m.v 125 → ¬ m.v 68 ≤ m.v 125 → False := neg_trans

theorem c16118 (m : Model) : m.v 68 ≤ m.v 67 → m.v 67 ≤ m.v 139 → ¬ m.v 68 ≤ m.v 139 → False := neg_trans

theorem c16119 (m : Model) : m.v 68 ≤ m.v 67 → m.v 67 ≤ m.v 180 → ¬ m.v 68 ≤ m.v 180 → False := neg_trans

theorem c16122 (m : Model) : m.v 68 ≤ m.v 69 → m.v 69 ≤ m.v 10 → ¬ m.v 68 ≤ m.v 10 → False := neg_trans

theorem c16124 (m : Model) : m.v 68 ≤ m.v 69 → m.v 69 ≤ m.v 12 → ¬ m.v 68 ≤ m.v 12 → False := neg_trans

theorem c16125 (m : Model) : m.v 68 ≤ m.v 69 → m.v 69 ≤ m.v 13 → ¬ m.v 68 ≤ m.v 13 → False := neg_trans

theorem c16126 (m : Model) : m.v 68 ≤ m.v 69 → m.v 69 ≤ m.v 17 → ¬ m.v 68 ≤ m.v 17 → False := neg_trans

theorem c16127 (m : Model) : m.v 68 ≤ m.v 69 → m.v 69 ≤ m.v 18 → ¬ m.v 68 ≤ m.v 18 → False := neg_trans

theorem c16128 (m : Model) : m.v 68 ≤ m.v 69 → m.v 69 ≤ m.v 19 → ¬ m.v 68 ≤ m.v 19 → False := neg_trans

theorem c16129 (m : Model) : m.v 68 ≤ m.v 69 → m.v 69 ≤ m.v 20 → ¬ m.v 68 ≤ m.v 20 → False := neg_trans

theorem c16134 (m : Model) : m.v 68 ≤ m.v 69 → m.v 69 ≤ m.v 75 → ¬ m.v 68 ≤ m.v 75 → False := neg_trans

theorem c16135 (m : Model) : m.v 68 ≤ m.v 69 → m.v 69 ≤ m.v 76 → ¬ m.v 68 ≤ m.v 76 → False := neg_trans

theorem c16136 (m : Model) : m.v 68 ≤ m.v 69 → m.v 69 ≤ m.v 82 → ¬ m.v 68 ≤ m.v 82 → False := neg_trans

theorem c16137 (m : Model) : m.v 68 ≤ m.v 69 → m.v 69 ≤ m.v 83 → ¬ m.v 68 ≤ m.v 83 → False := neg_trans

theorem c16139 (m : Model) : m.v 68 ≤ m.v 69 → m.v 69 ≤ m.v 123 → ¬ m.v 68 ≤ m.v 123 → False := neg_trans

theorem c16140 (m : Model) : m.v 68 ≤ m.v 69 → m.v 69 ≤ m.v 124 → ¬ m.v 68 ≤ m.v 124 → False := neg_trans

theorem c16142 (m : Model) : m.v 68 ≤ m.v 69 → m.v 69 ≤ m.v 131 → ¬ m.v 68 ≤ m.v 131 → False := neg_trans

theorem c16143 (m : Model) : m.v 68 ≤ m.v 69 → m.v 69 ≤ m.v 132 → ¬ m.v 68 ≤ m.v 132 → False := neg_trans

theorem c16157 (m : Model) : m.v 68 ≤ m.v 74 → m.v 74 ≤ m.v 67 → ¬ m.v 68 ≤ m.v 67 → False := neg_trans

theorem c16159 (m : Model) : m.v 68 ≤ m.v 74 → m.v 74 ≤ m.v 75 → ¬ m.v 68 ≤ m.v 75 → False := neg_trans

theorem c16172 (m : Model) : m.v 68 ≤ m.v 75 → m.v 75 ≤ m.v 9 → ¬ m.v 68 ≤ m.v 9 → False := neg_trans

theorem c16183 (m : Model) : m.v 68 ≤ m.v 75 → m.v 75 ≤ m.v 67 → ¬ m.v 68 ≤ m.v 67 → False := neg_trans

theorem c16186 (m : Model) : m.v 68 ≤ m.v 75 → m.v 75 ≤ m.v 76 → ¬ m.v 68 ≤ m.v 76 → False := neg_trans

theorem c16198 (m : Model) : m.v 68 ≤ m.v 76 → m.v 76 ≤ m.v 9 → ¬ m.v 68 ≤ m.v 9 → False := neg_trans

theorem c16203 (m : Model) : m.v 68 ≤ m.v 76 → m.v 76 ≤ m.v 17 → ¬ m.v 68 ≤ m.v 17 → False := neg_trans

theorem c16205 (m : Model) : m.v 68 ≤ m.v 76 → m.v 76 ≤ m.v 26 → ¬ m.v 68 ≤ m.v 26 → False := neg_trans

theorem c16208 (m : Model) : m.v 68 ≤ m.v 76 → m.v 76 ≤ m.v 67 → ¬ m.v 68 ≤ m.v 67 → False := neg_trans

theorem c16212 (m : Model) : m.v 68 ≤ m.v 76 → m.v 76 ≤ m.v 82 → ¬ m.v 68 ≤ m.v 82 → False := neg_trans

theorem c16215 (m : Model) : m.v 68 ≤ m.v 76 → m.v 76 ≤ m.v 123 → ¬ m.v 68 ≤ m.v 123 → False := neg_trans

theorem c16217 (m : Model) : m.v 68 ≤ m.v 76 → m.v 76 ≤ m.v 125 → ¬ m.v 68 ≤ m.v 125 → False := neg_trans

theorem c16220 (m : Model) : m.v 68 ≤ m.v 76 → m.v 76 ≤ m.v 180 → ¬ m.v 68 ≤ m.v 180 → False := neg_trans

theorem c16228 (m : Model) : m.v 68 ≤ m.v 82 → m.v 82 ≤ m.v 18 → ¬ m.v 68 ≤ m.v 18 → False := neg_trans

theorem c16230 (m : Model) : m.v 68 ≤ m.v 82 → m.v 82 ≤ m.v 26 → ¬ m.v 68 ≤ m.v 26 → False := neg_trans

theorem c16231 (m : Model) : m.v 68 ≤ m.v 82 → m.v 82 ≤ m.v 33 → ¬ m.v 68 ≤ m.v 33 → False := neg_trans

theorem c16238 (m : Model) : m.v 68 ≤ m.v 82 → m.v 82 ≤ m.v 76 → ¬ m.v 68 ≤ m.v 76 → False := neg_trans

theorem c16246 (m : Model) : m.v 68 ≤ m.v 82 → m.v 82 ≤ m.v 180 → ¬ m.v 68 ≤ m.v 180 → False := neg_trans

theorem c16253 (m : Model) : m.v 68 ≤ m.v 83 → m.v 83 ≤ m.v 13 → ¬ m.v 68 ≤ m.v 13 → False := neg_trans

theorem c16262 (m : Model) : m.v 68 ≤ m.v 83 → m.v 83 ≤ m.v 75 → ¬ m.v 68 ≤ m.v 75 → False := neg_trans

theorem c16267 (m : Model) : m.v 68 ≤ m.v 83 → m.v 83 ≤ m.v 125 → ¬ m.v 68 ≤ m.v 125 → False := neg_trans

theorem c16271 (m : Model) : m.v 68 ≤ m.v 83 → m.v 83 ≤ m.v 180 → ¬ m.v 68 ≤ m.v 180 → False := neg_trans

theorem c16274 (m : Model) : m.v 68 ≤ m.v 90 → m.v 90 ≤ m.v 9 → ¬ m.v 68 ≤ m.v 9 → False := neg_trans

theorem c16278 (m : Model) : m.v 68 ≤ m.v 90 → m.v 90 ≤ m.v 13 → ¬ m.v 68 ≤ m.v 13 → False := neg_trans

theorem c16283 (m : Model) : m.v 68 ≤ m.v 90 → m.v 90 ≤ m.v 41 → ¬ m.v 68 ≤ m.v 41 → False := neg_trans

theorem c16295 (m : Model) : m.v 68 ≤ m.v 90 → m.v 90 ≤ m.v 132 → ¬ m.v 68 ≤ m.v 132 → False := neg_trans

theorem c16308 (m : Model) : m.v 68 ≤ m.v 123 → m.v 123 ≤ m.v 33 → ¬ m.v 68 ≤ m.v 33 → False := neg_trans

theorem c16310 (m : Model) : m.v 68 ≤ m.v 123 → m.v 123 ≤ m.v 67 → ¬ m.v 68 ≤ m.v 67 → False := neg_trans

theorem c16317 (m : Model) : m.v 68 ≤ m.v 123 → m.v 123 ≤ m.v 124 → ¬ m.v 68 ≤ m.v 124 → False := neg_trans

theorem c16318 (m : Model) : m.v 68 ≤ m.v 123 → m.v 123 ≤ m.v 125 → ¬ m.v 68 ≤ m.v 125 → False := neg_trans

theorem c16325 (m : Model) : m.v 68 ≤ m.v 124 → m.v 124 ≤ m.v 9 → ¬ m.v 68 ≤ m.v 9 → False := neg_trans

theorem c16336 (m : Model) : m.v 68 ≤ m.v 124 → m.v 124 ≤ m.v 67 → ¬ m.v 68 ≤ m.v 67 → False := neg_trans

theorem c16344 (m : Model) : m.v 68 ≤ m.v 124 → m.v 124 ≤ m.v 125 → ¬ m.v 68 ≤ m.v 125 → False := neg_trans

theorem c16345 (m : Model) : m.v 68 ≤ m.v 124 → m.v 124 ≤ m.v 131 → ¬ m.v 68 ≤ m.v 131 → False := neg_trans

theorem c16351 (m : Model) : m.v 68 ≤ m.v 125 → m.v 125 ≤ m.v 9 → ¬ m.v 68 ≤ m.v 9 → False := neg_trans

theorem c16358 (m : Model) : m.v 68 ≤ m.v 125 → m.v 125 ≤ m.v 26 → ¬ m.v 68 ≤ m.v 26 → False := neg_trans

theorem c16361 (m : Model) : m.v 68 ≤ m.v 125 → m.v 125 ≤ m.v 67 → ¬ m.v 68 ≤ m.v 67 → False := neg_trans

theorem c16363 (m : Model) : m.v 68 ≤ m.v 125 → m.v 125 ≤ m.v 74 → ¬ m.v 68 ≤ m.v 74 → False := neg_trans

theorem c16364 (m : Model) : m.v 68 ≤ m.v 125 → m.v 125 ≤ m.v 75 → ¬ m.v 68 ≤ m.v 75 → False := neg_trans

theorem c16365 (m : Model) : m.v 68 ≤ m.v 125 → m.v 125 ≤ m.v 76 → ¬ m.v 68 ≤ m.v 76 → False := neg_trans

theorem c16370 (m : Model) : m.v 68 ≤ m.v 125 → m.v 125 ≤ m.v 131 → ¬ m.v 68 ≤ m.v 131 → False := neg_trans

theorem c16384 (m : Model) : m.v 68 ≤ m.v 131 → m.v 131 ≤ m.v 33 → ¬ m.v 68 ≤ m.v 33 → False := neg_trans

theorem c16385 (m : Model) : m.v 68 ≤ m.v 131 → m.v 131 ≤ m.v 41 → ¬ m.v 68 ≤ m.v 41 → False := neg_trans

theorem c16396 (m : Model) : m.v 68 ≤ m.v 131 → m.v 131 ≤ m.v 125 → ¬ m.v 68 ≤ m.v 125 → False := neg_trans

theorem c16409 (m : Model) : m.v 68 ≤ m.v 132 → m.v 132 ≤ m.v 33 → ¬ m.v 68 ≤ m.v 33 → False := neg_trans

theorem c16414 (m : Model) : m.v 68 ≤ m.v 132 → m.v 132 ≤ m.v 74 → ¬ m.v 68 ≤ m.v 74 → False := neg_trans

theorem c16415 (m : Model) : m.v 68 ≤ m.v 132 → m.v 132 ≤ m.v 76 → ¬ m.v 68 ≤ m.v 76 → False := neg_trans

theorem c16416 (m : Model) : m.v 68 ≤ m.v 132 → m.v 132 ≤ m.v 82 → ¬ m.v 68 ≤ m.v 82 → False := neg_trans

theorem c16417 (m : Model) : m.v 68 ≤ m.v 132 → m.v 132 ≤ m.v 83 → ¬ m.v 68 ≤ m.v 83 → False := neg_trans

theorem c16427 (m : Model) : m.v 68 ≤ m.v 139 → m.v 139 ≤ m.v 9 → ¬ m.v 68 ≤ m.v 9 → False := neg_trans

theorem c16432 (m : Model) : m.v 68 ≤ m.v 139 → m.v 139 ≤ m.v 19 → ¬ m.v 68 ≤ m.v 19 → False := neg_trans

theorem c16461 (m : Model) : m.v 68 ≤ m.v 180 → m.v 180 ≤ m.v 41 → ¬ m.v 68 ≤ m.v 41 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
