import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c17658 (m : Model) : m.v 74 ≤ m.v 68 → m.v 68 ≤ m.v 76 → ¬ m.v 74 ≤ m.v 76 → False := neg_trans

theorem c17664 (m : Model) : m.v 74 ≤ m.v 68 → m.v 68 ≤ m.v 125 → ¬ m.v 74 ≤ m.v 125 → False := neg_trans

theorem c17673 (m : Model) : m.v 74 ≤ m.v 69 → m.v 69 ≤ m.v 12 → ¬ m.v 74 ≤ m.v 12 → False := neg_trans

theorem c17678 (m : Model) : m.v 74 ≤ m.v 69 → m.v 69 ≤ m.v 34 → ¬ m.v 74 ≤ m.v 34 → False := neg_trans

theorem c17686 (m : Model) : m.v 74 ≤ m.v 69 → m.v 69 ≤ m.v 90 → ¬ m.v 74 ≤ m.v 90 → False := neg_trans

theorem c17692 (m : Model) : m.v 74 ≤ m.v 69 → m.v 69 ≤ m.v 181 → ¬ m.v 74 ≤ m.v 181 → False := neg_trans

theorem c17695 (m : Model) : m.v 74 ≤ m.v 75 → m.v 75 ≤ m.v 9 → ¬ m.v 74 ≤ m.v 9 → False := neg_trans

theorem c17697 (m : Model) : m.v 74 ≤ m.v 75 → m.v 75 ≤ m.v 11 → ¬ m.v 74 ≤ m.v 11 → False := neg_trans

theorem c17698 (m : Model) : m.v 74 ≤ m.v 75 → m.v 75 ≤ m.v 12 → ¬ m.v 74 ≤ m.v 12 → False := neg_trans

theorem c17699 (m : Model) : m.v 74 ≤ m.v 75 → m.v 75 ≤ m.v 13 → ¬ m.v 74 ≤ m.v 13 → False := neg_trans

theorem c17702 (m : Model) : m.v 74 ≤ m.v 75 → m.v 75 ≤ m.v 26 → ¬ m.v 74 ≤ m.v 26 → False := neg_trans

theorem c17703 (m : Model) : m.v 74 ≤ m.v 75 → m.v 75 ≤ m.v 27 → ¬ m.v 74 ≤ m.v 27 → False := neg_trans

theorem c17706 (m : Model) : m.v 74 ≤ m.v 75 → m.v 75 ≤ m.v 67 → ¬ m.v 74 ≤ m.v 67 → False := neg_trans

theorem c17707 (m : Model) : m.v 74 ≤ m.v 75 → m.v 75 ≤ m.v 68 → ¬ m.v 74 ≤ m.v 68 → False := neg_trans

theorem c17713 (m : Model) : m.v 74 ≤ m.v 75 → m.v 75 ≤ m.v 123 → ¬ m.v 74 ≤ m.v 123 → False := neg_trans

theorem c17714 (m : Model) : m.v 74 ≤ m.v 75 → m.v 75 ≤ m.v 124 → ¬ m.v 74 ≤ m.v 124 → False := neg_trans

theorem c17715 (m : Model) : m.v 74 ≤ m.v 75 → m.v 75 ≤ m.v 125 → ¬ m.v 74 ≤ m.v 125 → False := neg_trans

theorem c17716 (m : Model) : m.v 74 ≤ m.v 75 → m.v 75 ≤ m.v 131 → ¬ m.v 74 ≤ m.v 131 → False := neg_trans

theorem c17723 (m : Model) : m.v 74 ≤ m.v 76 → m.v 76 ≤ m.v 11 → ¬ m.v 74 ≤ m.v 11 → False := neg_trans

theorem c17725 (m : Model) : m.v 74 ≤ m.v 76 → m.v 76 ≤ m.v 13 → ¬ m.v 74 ≤ m.v 13 → False := neg_trans

theorem c17727 (m : Model) : m.v 74 ≤ m.v 76 → m.v 76 ≤ m.v 25 → ¬ m.v 74 ≤ m.v 25 → False := neg_trans

theorem c17732 (m : Model) : m.v 74 ≤ m.v 76 → m.v 76 ≤ m.v 67 → ¬ m.v 74 ≤ m.v 67 → False := neg_trans

theorem c17736 (m : Model) : m.v 74 ≤ m.v 76 → m.v 76 ≤ m.v 82 → ¬ m.v 74 ≤ m.v 82 → False := neg_trans

theorem c17738 (m : Model) : m.v 74 ≤ m.v 76 → m.v 76 ≤ m.v 90 → ¬ m.v 74 ≤ m.v 90 → False := neg_trans

theorem c17739 (m : Model) : m.v 74 ≤ m.v 76 → m.v 76 ≤ m.v 123 → ¬ m.v 74 ≤ m.v 123 → False := neg_trans

theorem c17741 (m : Model) : m.v 74 ≤ m.v 76 → m.v 76 ≤ m.v 125 → ¬ m.v 74 ≤ m.v 125 → False := neg_trans

theorem c17743 (m : Model) : m.v 74 ≤ m.v 76 → m.v 76 ≤ m.v 180 → ¬ m.v 74 ≤ m.v 180 → False := neg_trans

theorem c17748 (m : Model) : m.v 74 ≤ m.v 82 → m.v 82 ≤ m.v 10 → ¬ m.v 74 ≤ m.v 10 → False := neg_trans

theorem c17750 (m : Model) : m.v 74 ≤ m.v 82 → m.v 82 ≤ m.v 12 → ¬ m.v 74 ≤ m.v 12 → False := neg_trans

theorem c17757 (m : Model) : m.v 74 ≤ m.v 82 → m.v 82 ≤ m.v 66 → ¬ m.v 74 ≤ m.v 66 → False := neg_trans

theorem c17759 (m : Model) : m.v 74 ≤ m.v 82 → m.v 82 ≤ m.v 68 → ¬ m.v 74 ≤ m.v 68 → False := neg_trans

theorem c17765 (m : Model) : m.v 74 ≤ m.v 82 → m.v 82 ≤ m.v 123 → ¬ m.v 74 ≤ m.v 123 → False := neg_trans

theorem c17774 (m : Model) : m.v 74 ≤ m.v 83 → m.v 83 ≤ m.v 10 → ¬ m.v 74 ≤ m.v 10 → False := neg_trans

theorem c17777 (m : Model) : m.v 74 ≤ m.v 83 → m.v 83 ≤ m.v 13 → ¬ m.v 74 ≤ m.v 13 → False := neg_trans

theorem c17783 (m : Model) : m.v 74 ≤ m.v 83 → m.v 83 ≤ m.v 66 → ¬ m.v 74 ≤ m.v 66 → False := neg_trans

theorem c17787 (m : Model) : m.v 74 ≤ m.v 83 → m.v 83 ≤ m.v 75 → ¬ m.v 74 ≤ m.v 75 → False := neg_trans

theorem c17790 (m : Model) : m.v 74 ≤ m.v 83 → m.v 83 ≤ m.v 90 → ¬ m.v 74 ≤ m.v 90 → False := neg_trans

theorem c17791 (m : Model) : m.v 74 ≤ m.v 83 → m.v 83 ≤ m.v 123 → ¬ m.v 74 ≤ m.v 123 → False := neg_trans

theorem c17794 (m : Model) : m.v 74 ≤ m.v 83 → m.v 83 ≤ m.v 132 → ¬ m.v 74 ≤ m.v 132 → False := neg_trans

theorem c17795 (m : Model) : m.v 74 ≤ m.v 83 → m.v 83 ≤ m.v 180 → ¬ m.v 74 ≤ m.v 180 → False := neg_trans

theorem c17803 (m : Model) : m.v 74 ≤ m.v 90 → m.v 90 ≤ m.v 13 → ¬ m.v 74 ≤ m.v 13 → False := neg_trans

theorem c17819 (m : Model) : m.v 74 ≤ m.v 90 → m.v 90 ≤ m.v 132 → ¬ m.v 74 ≤ m.v 132 → False := neg_trans

theorem c17830 (m : Model) : m.v 74 ≤ m.v 123 → m.v 123 ≤ m.v 26 → ¬ m.v 74 ≤ m.v 26 → False := neg_trans

theorem c17831 (m : Model) : m.v 74 ≤ m.v 123 → m.v 123 ≤ m.v 27 → ¬ m.v 74 ≤ m.v 27 → False := neg_trans

theorem c17837 (m : Model) : m.v 74 ≤ m.v 123 → m.v 123 ≤ m.v 69 → ¬ m.v 74 ≤ m.v 69 → False := neg_trans

theorem c17852 (m : Model) : m.v 74 ≤ m.v 124 → m.v 124 ≤ m.v 12 → ¬ m.v 74 ≤ m.v 12 → False := neg_trans

theorem c17857 (m : Model) : m.v 74 ≤ m.v 124 → m.v 124 ≤ m.v 27 → ¬ m.v 74 ≤ m.v 27 → False := neg_trans

theorem c17863 (m : Model) : m.v 74 ≤ m.v 124 → m.v 124 ≤ m.v 75 → ¬ m.v 74 ≤ m.v 75 → False := neg_trans

theorem c17864 (m : Model) : m.v 74 ≤ m.v 124 → m.v 124 ≤ m.v 76 → ¬ m.v 74 ≤ m.v 76 → False := neg_trans

theorem c17876 (m : Model) : m.v 74 ≤ m.v 125 → m.v 125 ≤ m.v 10 → ¬ m.v 74 ≤ m.v 10 → False := neg_trans

theorem c17882 (m : Model) : m.v 74 ≤ m.v 125 → m.v 125 ≤ m.v 27 → ¬ m.v 74 ≤ m.v 27 → False := neg_trans

theorem c17883 (m : Model) : m.v 74 ≤ m.v 125 → m.v 125 ≤ m.v 34 → ¬ m.v 74 ≤ m.v 34 → False := neg_trans

theorem c17889 (m : Model) : m.v 74 ≤ m.v 125 → m.v 125 ≤ m.v 76 → ¬ m.v 74 ≤ m.v 76 → False := neg_trans

theorem c17895 (m : Model) : m.v 74 ≤ m.v 125 → m.v 125 ≤ m.v 132 → ¬ m.v 74 ≤ m.v 132 → False := neg_trans

theorem c17897 (m : Model) : m.v 74 ≤ m.v 125 → m.v 125 ≤ m.v 181 → ¬ m.v 74 ≤ m.v 181 → False := neg_trans

theorem c17920 (m : Model) : m.v 74 ≤ m.v 131 → m.v 131 ≤ m.v 132 → ¬ m.v 74 ≤ m.v 132 → False := neg_trans

theorem c17922 (m : Model) : m.v 74 ≤ m.v 131 → m.v 131 ≤ m.v 181 → ¬ m.v 74 ≤ m.v 181 → False := neg_trans

theorem c17940 (m : Model) : m.v 74 ≤ m.v 132 → m.v 132 ≤ m.v 83 → ¬ m.v 74 ≤ m.v 83 → False := neg_trans

theorem c17970 (m : Model) : m.v 74 ≤ m.v 180 → m.v 180 ≤ m.v 125 → ¬ m.v 74 ≤ m.v 125 → False := neg_trans

theorem c17975 (m : Model) : m.v 74 ≤ m.v 180 → m.v 180 ≤ m.v 237 → ¬ m.v 74 ≤ m.v 237 → False := neg_trans

theorem c18026 (m : Model) : m.v 74 ≤ m.v 188 → m.v 188 ≤ m.v 237 → ¬ m.v 74 ≤ m.v 237 → False := neg_trans

theorem c18054 (m : Model) : m.v 75 ≤ m.v 9 → m.v 9 ≤ m.v 12 → ¬ m.v 75 ≤ m.v 12 → False := neg_trans

theorem c18073 (m : Model) : m.v 75 ≤ m.v 9 → m.v 9 ≤ m.v 124 → ¬ m.v 75 ≤ m.v 124 → False := neg_trans

theorem c18098 (m : Model) : m.v 75 ≤ m.v 10 → m.v 10 ≤ m.v 124 → ¬ m.v 75 ≤ m.v 124 → False := neg_trans

theorem c18131 (m : Model) : m.v 75 ≤ m.v 12 → m.v 12 ≤ m.v 13 → ¬ m.v 75 ≤ m.v 13 → False := neg_trans

theorem c18138 (m : Model) : m.v 75 ≤ m.v 12 → m.v 12 ≤ m.v 41 → ¬ m.v 75 ≤ m.v 41 → False := neg_trans

theorem c18143 (m : Model) : m.v 75 ≤ m.v 12 → m.v 12 ≤ m.v 74 → ¬ m.v 75 ≤ m.v 74 → False := neg_trans

theorem c18148 (m : Model) : m.v 75 ≤ m.v 12 → m.v 12 ≤ m.v 124 → ¬ m.v 75 ≤ m.v 124 → False := neg_trans

theorem c18151 (m : Model) : m.v 75 ≤ m.v 12 → m.v 12 ≤ m.v 180 → ¬ m.v 75 ≤ m.v 180 → False := neg_trans

theorem c18161 (m : Model) : m.v 75 ≤ m.v 13 → m.v 13 ≤ m.v 26 → ¬ m.v 75 ≤ m.v 26 → False := neg_trans

theorem c18165 (m : Model) : m.v 75 ≤ m.v 13 → m.v 13 ≤ m.v 66 → ¬ m.v 75 ≤ m.v 66 → False := neg_trans

theorem c18180 (m : Model) : m.v 75 ≤ m.v 17 → m.v 17 ≤ m.v 10 → ¬ m.v 75 ≤ m.v 10 → False := neg_trans

theorem c18184 (m : Model) : m.v 75 ≤ m.v 17 → m.v 17 ≤ m.v 19 → ¬ m.v 75 ≤ m.v 19 → False := neg_trans

theorem c18186 (m : Model) : m.v 75 ≤ m.v 17 → m.v 17 ≤ m.v 26 → ¬ m.v 75 ≤ m.v 26 → False := neg_trans

theorem c18189 (m : Model) : m.v 75 ≤ m.v 17 → m.v 17 ≤ m.v 41 → ¬ m.v 75 ≤ m.v 41 → False := neg_trans

theorem c18191 (m : Model) : m.v 75 ≤ m.v 17 → m.v 17 ≤ m.v 67 → ¬ m.v 75 ≤ m.v 67 → False := neg_trans

theorem c18194 (m : Model) : m.v 75 ≤ m.v 17 → m.v 17 ≤ m.v 74 → ¬ m.v 75 ≤ m.v 74 → False := neg_trans

theorem c18201 (m : Model) : m.v 75 ≤ m.v 17 → m.v 17 ≤ m.v 180 → ¬ m.v 75 ≤ m.v 180 → False := neg_trans

theorem c18208 (m : Model) : m.v 75 ≤ m.v 19 → m.v 19 ≤ m.v 13 → ¬ m.v 75 ≤ m.v 13 → False := neg_trans

theorem c18211 (m : Model) : m.v 75 ≤ m.v 19 → m.v 19 ≤ m.v 26 → ¬ m.v 75 ≤ m.v 26 → False := neg_trans

theorem c18213 (m : Model) : m.v 75 ≤ m.v 19 → m.v 19 ≤ m.v 33 → ¬ m.v 75 ≤ m.v 33 → False := neg_trans

theorem c18221 (m : Model) : m.v 75 ≤ m.v 19 → m.v 19 ≤ m.v 123 → ¬ m.v 75 ≤ m.v 123 → False := neg_trans

theorem c18237 (m : Model) : m.v 75 ≤ m.v 25 → m.v 25 ≤ m.v 27 → ¬ m.v 75 ≤ m.v 27 → False := neg_trans

theorem c18238 (m : Model) : m.v 75 ≤ m.v 25 → m.v 25 ≤ m.v 33 → ¬ m.v 75 ≤ m.v 33 → False := neg_trans

theorem c18241 (m : Model) : m.v 75 ≤ m.v 25 → m.v 25 ≤ m.v 67 → ¬ m.v 75 ≤ m.v 67 → False := neg_trans

theorem c18245 (m : Model) : m.v 75 ≤ m.v 25 → m.v 25 ≤ m.v 83 → ¬ m.v 75 ≤ m.v 83 → False := neg_trans

theorem c18247 (m : Model) : m.v 75 ≤ m.v 25 → m.v 25 ≤ m.v 124 → ¬ m.v 75 ≤ m.v 124 → False := neg_trans

theorem c18248 (m : Model) : m.v 75 ≤ m.v 25 → m.v 25 ≤ m.v 125 → ¬ m.v 75 ≤ m.v 125 → False := neg_trans

theorem c18249 (m : Model) : m.v 75 ≤ m.v 25 → m.v 25 ≤ m.v 131 → ¬ m.v 75 ≤ m.v 131 → False := neg_trans

theorem c18258 (m : Model) : m.v 75 ≤ m.v 26 → m.v 26 ≤ m.v 13 → ¬ m.v 75 ≤ m.v 13 → False := neg_trans

theorem c18259 (m : Model) : m.v 75 ≤ m.v 26 → m.v 26 ≤ m.v 17 → ¬ m.v 75 ≤ m.v 17 → False := neg_trans

theorem c18260 (m : Model) : m.v 75 ≤ m.v 26 → m.v 26 ≤ m.v 19 → ¬ m.v 75 ≤ m.v 19 → False := neg_trans

theorem c18261 (m : Model) : m.v 75 ≤ m.v 26 → m.v 26 ≤ m.v 25 → ¬ m.v 75 ≤ m.v 25 → False := neg_trans

theorem c18262 (m : Model) : m.v 75 ≤ m.v 26 → m.v 26 ≤ m.v 27 → ¬ m.v 75 ≤ m.v 27 → False := neg_trans

theorem c18263 (m : Model) : m.v 75 ≤ m.v 26 → m.v 26 ≤ m.v 33 → ¬ m.v 75 ≤ m.v 33 → False := neg_trans

theorem c18264 (m : Model) : m.v 75 ≤ m.v 26 → m.v 26 ≤ m.v 41 → ¬ m.v 75 ≤ m.v 41 → False := neg_trans

theorem c18265 (m : Model) : m.v 75 ≤ m.v 26 → m.v 26 ≤ m.v 66 → ¬ m.v 75 ≤ m.v 66 → False := neg_trans

theorem c18267 (m : Model) : m.v 75 ≤ m.v 26 → m.v 26 ≤ m.v 74 → ¬ m.v 75 ≤ m.v 74 → False := neg_trans

theorem c18269 (m : Model) : m.v 75 ≤ m.v 26 → m.v 26 ≤ m.v 82 → ¬ m.v 75 ≤ m.v 82 → False := neg_trans

theorem c18273 (m : Model) : m.v 75 ≤ m.v 26 → m.v 26 ≤ m.v 125 → ¬ m.v 75 ≤ m.v 125 → False := neg_trans

theorem c18274 (m : Model) : m.v 75 ≤ m.v 26 → m.v 26 ≤ m.v 131 → ¬ m.v 75 ≤ m.v 131 → False := neg_trans

theorem c18277 (m : Model) : m.v 75 ≤ m.v 26 → m.v 26 ≤ m.v 181 → ¬ m.v 75 ≤ m.v 181 → False := neg_trans

theorem c18289 (m : Model) : m.v 75 ≤ m.v 27 → m.v 27 ≤ m.v 33 → ¬ m.v 75 ≤ m.v 33 → False := neg_trans

theorem c18292 (m : Model) : m.v 75 ≤ m.v 27 → m.v 27 ≤ m.v 69 → ¬ m.v 75 ≤ m.v 69 → False := neg_trans

theorem c18293 (m : Model) : m.v 75 ≤ m.v 27 → m.v 27 ≤ m.v 74 → ¬ m.v 75 ≤ m.v 74 → False := neg_trans

theorem c18295 (m : Model) : m.v 75 ≤ m.v 27 → m.v 27 ≤ m.v 83 → ¬ m.v 75 ≤ m.v 83 → False := neg_trans

theorem c18298 (m : Model) : m.v 75 ≤ m.v 27 → m.v 27 ≤ m.v 124 → ¬ m.v 75 ≤ m.v 124 → False := neg_trans

theorem c18309 (m : Model) : m.v 75 ≤ m.v 33 → m.v 33 ≤ m.v 13 → ¬ m.v 75 ≤ m.v 13 → False := neg_trans

theorem c18311 (m : Model) : m.v 75 ≤ m.v 33 → m.v 33 ≤ m.v 19 → ¬ m.v 75 ≤ m.v 19 → False := neg_trans

theorem c18312 (m : Model) : m.v 75 ≤ m.v 33 → m.v 33 ≤ m.v 25 → ¬ m.v 75 ≤ m.v 25 → False := neg_trans

theorem c18314 (m : Model) : m.v 75 ≤ m.v 33 → m.v 33 ≤ m.v 27 → ¬ m.v 75 ≤ m.v 27 → False := neg_trans

theorem c18315 (m : Model) : m.v 75 ≤ m.v 33 → m.v 33 ≤ m.v 41 → ¬ m.v 75 ≤ m.v 41 → False := neg_trans

theorem c18316 (m : Model) : m.v 75 ≤ m.v 33 → m.v 33 ≤ m.v 67 → ¬ m.v 75 ≤ m.v 67 → False := neg_trans

theorem c18318 (m : Model) : m.v 75 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 75 ≤ m.v 74 → False := neg_trans

theorem c18319 (m : Model) : m.v 75 ≤ m.v 33 → m.v 33 ≤ m.v 82 → ¬ m.v 75 ≤ m.v 82 → False := neg_trans

theorem c18322 (m : Model) : m.v 75 ≤ m.v 33 → m.v 33 ≤ m.v 123 → ¬ m.v 75 ≤ m.v 123 → False := neg_trans

theorem c18323 (m : Model) : m.v 75 ≤ m.v 33 → m.v 33 ≤ m.v 124 → ¬ m.v 75 ≤ m.v 124 → False := neg_trans

theorem c18343 (m : Model) : m.v 75 ≤ m.v 41 → m.v 41 ≤ m.v 76 → ¬ m.v 75 ≤ m.v 76 → False := neg_trans

theorem c18344 (m : Model) : m.v 75 ≤ m.v 41 → m.v 41 ≤ m.v 82 → ¬ m.v 75 ≤ m.v 82 → False := neg_trans

theorem c18347 (m : Model) : m.v 75 ≤ m.v 41 → m.v 41 ≤ m.v 124 → ¬ m.v 75 ≤ m.v 124 → False := neg_trans

theorem c18348 (m : Model) : m.v 75 ≤ m.v 41 → m.v 41 ≤ m.v 125 → ¬ m.v 75 ≤ m.v 125 → False := neg_trans

theorem c18351 (m : Model) : m.v 75 ≤ m.v 41 → m.v 41 ≤ m.v 180 → ¬ m.v 75 ≤ m.v 180 → False := neg_trans

theorem c18359 (m : Model) : m.v 75 ≤ m.v 66 → m.v 66 ≤ m.v 13 → ¬ m.v 75 ≤ m.v 13 → False := neg_trans

theorem c18360 (m : Model) : m.v 75 ≤ m.v 66 → m.v 66 ≤ m.v 17 → ¬ m.v 75 ≤ m.v 17 → False := neg_trans

theorem c18362 (m : Model) : m.v 75 ≤ m.v 66 → m.v 66 ≤ m.v 25 → ¬ m.v 75 ≤ m.v 25 → False := neg_trans

theorem c18388 (m : Model) : m.v 75 ≤ m.v 67 → m.v 67 ≤ m.v 25 → ¬ m.v 75 ≤ m.v 25 → False := neg_trans

theorem c18391 (m : Model) : m.v 75 ≤ m.v 67 → m.v 67 ≤ m.v 68 → ¬ m.v 75 ≤ m.v 68 → False := neg_trans

theorem c18399 (m : Model) : m.v 75 ≤ m.v 67 → m.v 67 ≤ m.v 124 → ¬ m.v 75 ≤ m.v 124 → False := neg_trans

theorem c18400 (m : Model) : m.v 75 ≤ m.v 67 → m.v 67 ≤ m.v 125 → ¬ m.v 75 ≤ m.v 125 → False := neg_trans

theorem c18412 (m : Model) : m.v 75 ≤ m.v 68 → m.v 68 ≤ m.v 19 → ¬ m.v 75 ≤ m.v 19 → False := neg_trans

theorem c18413 (m : Model) : m.v 75 ≤ m.v 68 → m.v 68 ≤ m.v 26 → ¬ m.v 75 ≤ m.v 26 → False := neg_trans

theorem c18414 (m : Model) : m.v 75 ≤ m.v 68 → m.v 68 ≤ m.v 33 → ¬ m.v 75 ≤ m.v 33 → False := neg_trans

theorem c18415 (m : Model) : m.v 75 ≤ m.v 68 → m.v 68 ≤ m.v 41 → ¬ m.v 75 ≤ m.v 41 → False := neg_trans

theorem c18417 (m : Model) : m.v 75 ≤ m.v 68 → m.v 68 ≤ m.v 67 → ¬ m.v 75 ≤ m.v 67 → False := neg_trans

theorem c18418 (m : Model) : m.v 75 ≤ m.v 68 → m.v 68 ≤ m.v 69 → ¬ m.v 75 ≤ m.v 69 → False := neg_trans

theorem c18419 (m : Model) : m.v 75 ≤ m.v 68 → m.v 68 ≤ m.v 74 → ¬ m.v 75 ≤ m.v 74 → False := neg_trans

theorem c18426 (m : Model) : m.v 75 ≤ m.v 68 → m.v 68 ≤ m.v 125 → ¬ m.v 75 ≤ m.v 125 → False := neg_trans

theorem c18433 (m : Model) : m.v 75 ≤ m.v 69 → m.v 69 ≤ m.v 10 → ¬ m.v 75 ≤ m.v 10 → False := neg_trans

theorem c18435 (m : Model) : m.v 75 ≤ m.v 69 → m.v 69 ≤ m.v 12 → ¬ m.v 75 ≤ m.v 12 → False := neg_trans

theorem c18437 (m : Model) : m.v 75 ≤ m.v 69 → m.v 69 ≤ m.v 17 → ¬ m.v 75 ≤ m.v 17 → False := neg_trans

theorem c18438 (m : Model) : m.v 75 ≤ m.v 69 → m.v 69 ≤ m.v 19 → ¬ m.v 75 ≤ m.v 19 → False := neg_trans

theorem c18444 (m : Model) : m.v 75 ≤ m.v 69 → m.v 69 ≤ m.v 74 → ¬ m.v 75 ≤ m.v 74 → False := neg_trans

theorem c18449 (m : Model) : m.v 75 ≤ m.v 69 → m.v 69 ≤ m.v 123 → ¬ m.v 75 ≤ m.v 123 → False := neg_trans

theorem c18466 (m : Model) : m.v 75 ≤ m.v 74 → m.v 74 ≤ m.v 33 → ¬ m.v 75 ≤ m.v 33 → False := neg_trans

theorem c18474 (m : Model) : m.v 75 ≤ m.v 74 → m.v 74 ≤ m.v 90 → ¬ m.v 75 ≤ m.v 90 → False := neg_trans

theorem c18481 (m : Model) : m.v 75 ≤ m.v 74 → m.v 74 ≤ m.v 188 → ¬ m.v 75 ≤ m.v 188 → False := neg_trans

theorem c18483 (m : Model) : m.v 75 ≤ m.v 76 → m.v 76 ≤ m.v 9 → ¬ m.v 75 ≤ m.v 9 → False := neg_trans

theorem c18486 (m : Model) : m.v 75 ≤ m.v 76 → m.v 76 ≤ m.v 12 → ¬ m.v 75 ≤ m.v 12 → False := neg_trans

theorem c18487 (m : Model) : m.v 75 ≤ m.v 76 → m.v 76 ≤ m.v 13 → ¬ m.v 75 ≤ m.v 13 → False := neg_trans

theorem c18488 (m : Model) : m.v 75 ≤ m.v 76 → m.v 76 ≤ m.v 17 → ¬ m.v 75 ≤ m.v 17 → False := neg_trans

theorem c18489 (m : Model) : m.v 75 ≤ m.v 76 → m.v 76 ≤ m.v 25 → ¬ m.v 75 ≤ m.v 25 → False := neg_trans

theorem c18490 (m : Model) : m.v 75 ≤ m.v 76 → m.v 76 ≤ m.v 26 → ¬ m.v 75 ≤ m.v 26 → False := neg_trans

theorem c18491 (m : Model) : m.v 75 ≤ m.v 76 → m.v 76 ≤ m.v 27 → ¬ m.v 75 ≤ m.v 27 → False := neg_trans

theorem c18494 (m : Model) : m.v 75 ≤ m.v 76 → m.v 76 ≤ m.v 67 → ¬ m.v 75 ≤ m.v 67 → False := neg_trans

theorem c18495 (m : Model) : m.v 75 ≤ m.v 76 → m.v 76 ≤ m.v 68 → ¬ m.v 75 ≤ m.v 68 → False := neg_trans

theorem c18498 (m : Model) : m.v 75 ≤ m.v 76 → m.v 76 ≤ m.v 82 → ¬ m.v 75 ≤ m.v 82 → False := neg_trans

theorem c18499 (m : Model) : m.v 75 ≤ m.v 76 → m.v 76 ≤ m.v 83 → ¬ m.v 75 ≤ m.v 83 → False := neg_trans

theorem c18501 (m : Model) : m.v 75 ≤ m.v 76 → m.v 76 ≤ m.v 123 → ¬ m.v 75 ≤ m.v 123 → False := neg_trans

theorem c18502 (m : Model) : m.v 75 ≤ m.v 76 → m.v 76 ≤ m.v 124 → ¬ m.v 75 ≤ m.v 124 → False := neg_trans

theorem c18505 (m : Model) : m.v 75 ≤ m.v 76 → m.v 76 ≤ m.v 180 → ¬ m.v 75 ≤ m.v 180 → False := neg_trans

theorem c18510 (m : Model) : m.v 75 ≤ m.v 82 → m.v 82 ≤ m.v 10 → ¬ m.v 75 ≤ m.v 10 → False := neg_trans

theorem c18515 (m : Model) : m.v 75 ≤ m.v 82 → m.v 82 ≤ m.v 25 → ¬ m.v 75 ≤ m.v 25 → False := neg_trans

theorem c18516 (m : Model) : m.v 75 ≤ m.v 82 → m.v 82 ≤ m.v 26 → ¬ m.v 75 ≤ m.v 26 → False := neg_trans

theorem c18519 (m : Model) : m.v 75 ≤ m.v 82 → m.v 82 ≤ m.v 66 → ¬ m.v 75 ≤ m.v 66 → False := neg_trans

theorem c18528 (m : Model) : m.v 75 ≤ m.v 82 → m.v 82 ≤ m.v 124 → ¬ m.v 75 ≤ m.v 124 → False := neg_trans

theorem c18529 (m : Model) : m.v 75 ≤ m.v 82 → m.v 82 ≤ m.v 131 → ¬ m.v 75 ≤ m.v 131 → False := neg_trans

theorem c18536 (m : Model) : m.v 75 ≤ m.v 83 → m.v 83 ≤ m.v 10 → ¬ m.v 75 ≤ m.v 10 → False := neg_trans

theorem c18539 (m : Model) : m.v 75 ≤ m.v 83 → m.v 83 ≤ m.v 13 → ¬ m.v 75 ≤ m.v 13 → False := neg_trans

theorem c18544 (m : Model) : m.v 75 ≤ m.v 83 → m.v 83 ≤ m.v 66 → ¬ m.v 75 ≤ m.v 66 → False := neg_trans

theorem c18549 (m : Model) : m.v 75 ≤ m.v 83 → m.v 83 ≤ m.v 76 → ¬ m.v 75 ≤ m.v 76 → False := neg_trans

theorem c18550 (m : Model) : m.v 75 ≤ m.v 83 → m.v 83 ≤ m.v 82 → ¬ m.v 75 ≤ m.v 82 → False := neg_trans

theorem c18556 (m : Model) : m.v 75 ≤ m.v 83 → m.v 83 ≤ m.v 180 → ¬ m.v 75 ≤ m.v 180 → False := neg_trans

theorem c18561 (m : Model) : m.v 75 ≤ m.v 90 → m.v 90 ≤ m.v 10 → ¬ m.v 75 ≤ m.v 10 → False := neg_trans

theorem c18564 (m : Model) : m.v 75 ≤ m.v 90 → m.v 90 ≤ m.v 13 → ¬ m.v 75 ≤ m.v 13 → False := neg_trans

theorem c18569 (m : Model) : m.v 75 ≤ m.v 90 → m.v 90 ≤ m.v 41 → ¬ m.v 75 ≤ m.v 41 → False := neg_trans

theorem c18570 (m : Model) : m.v 75 ≤ m.v 90 → m.v 90 ≤ m.v 66 → ¬ m.v 75 ≤ m.v 66 → False := neg_trans

theorem c18578 (m : Model) : m.v 75 ≤ m.v 90 → m.v 90 ≤ m.v 124 → ¬ m.v 75 ≤ m.v 124 → False := neg_trans

theorem c18581 (m : Model) : m.v 75 ≤ m.v 90 → m.v 90 ≤ m.v 139 → ¬ m.v 75 ≤ m.v 139 → False := neg_trans

theorem c18592 (m : Model) : m.v 75 ≤ m.v 123 → m.v 123 ≤ m.v 26 → ¬ m.v 75 ≤ m.v 26 → False := neg_trans

theorem c18599 (m : Model) : m.v 75 ≤ m.v 123 → m.v 123 ≤ m.v 74 → ¬ m.v 75 ≤ m.v 74 → False := neg_trans

theorem c18603 (m : Model) : m.v 75 ≤ m.v 123 → m.v 123 ≤ m.v 124 → ¬ m.v 75 ≤ m.v 124 → False := neg_trans

theorem c18611 (m : Model) : m.v 75 ≤ m.v 124 → m.v 124 ≤ m.v 9 → ¬ m.v 75 ≤ m.v 9 → False := neg_trans

theorem c18612 (m : Model) : m.v 75 ≤ m.v 124 → m.v 124 ≤ m.v 10 → ¬ m.v 75 ≤ m.v 10 → False := neg_trans

theorem c18613 (m : Model) : m.v 75 ≤ m.v 124 → m.v 124 ≤ m.v 12 → ¬ m.v 75 ≤ m.v 12 → False := neg_trans

theorem c18624 (m : Model) : m.v 75 ≤ m.v 124 → m.v 124 ≤ m.v 69 → ¬ m.v 75 ≤ m.v 69 → False := neg_trans

theorem c18625 (m : Model) : m.v 75 ≤ m.v 124 → m.v 124 ≤ m.v 74 → ¬ m.v 75 ≤ m.v 74 → False := neg_trans

theorem c18630 (m : Model) : m.v 75 ≤ m.v 124 → m.v 124 ≤ m.v 125 → ¬ m.v 75 ≤ m.v 125 → False := neg_trans

theorem c18631 (m : Model) : m.v 75 ≤ m.v 124 → m.v 124 ≤ m.v 131 → ¬ m.v 75 ≤ m.v 131 → False := neg_trans

theorem c18638 (m : Model) : m.v 75 ≤ m.v 125 → m.v 125 ≤ m.v 10 → ¬ m.v 75 ≤ m.v 10 → False := neg_trans

theorem c18642 (m : Model) : m.v 75 ≤ m.v 125 → m.v 125 ≤ m.v 25 → ¬ m.v 75 ≤ m.v 25 → False := neg_trans

theorem c18647 (m : Model) : m.v 75 ≤ m.v 125 → m.v 125 ≤ m.v 67 → ¬ m.v 75 ≤ m.v 67 → False := neg_trans

theorem c18650 (m : Model) : m.v 75 ≤ m.v 125 → m.v 125 ≤ m.v 74 → ¬ m.v 75 ≤ m.v 74 → False := neg_trans

theorem c18651 (m : Model) : m.v 75 ≤ m.v 125 → m.v 125 ≤ m.v 76 → ¬ m.v 75 ≤ m.v 76 → False := neg_trans

theorem c18656 (m : Model) : m.v 75 ≤ m.v 125 → m.v 125 ≤ m.v 131 → ¬ m.v 75 ≤ m.v 131 → False := neg_trans

theorem c18664 (m : Model) : m.v 75 ≤ m.v 131 → m.v 131 ≤ m.v 12 → ¬ m.v 75 ≤ m.v 12 → False := neg_trans

theorem c18675 (m : Model) : m.v 75 ≤ m.v 131 → m.v 131 ≤ m.v 74 → ¬ m.v 75 ≤ m.v 74 → False := neg_trans

theorem c18676 (m : Model) : m.v 75 ≤ m.v 131 → m.v 131 ≤ m.v 82 → ¬ m.v 75 ≤ m.v 82 → False := neg_trans

theorem c18681 (m : Model) : m.v 75 ≤ m.v 131 → m.v 131 ≤ m.v 125 → ¬ m.v 75 ≤ m.v 125 → False := neg_trans

theorem c18690 (m : Model) : m.v 75 ≤ m.v 139 → m.v 139 ≤ m.v 17 → ¬ m.v 75 ≤ m.v 17 → False := neg_trans

theorem c18712 (m : Model) : m.v 75 ≤ m.v 180 → m.v 180 ≤ m.v 10 → ¬ m.v 75 ≤ m.v 10 → False := neg_trans

theorem c18714 (m : Model) : m.v 75 ≤ m.v 180 → m.v 180 ≤ m.v 12 → ¬ m.v 75 ≤ m.v 12 → False := neg_trans

theorem c18732 (m : Model) : m.v 75 ≤ m.v 180 → m.v 180 ≤ m.v 125 → ¬ m.v 75 ≤ m.v 125 → False := neg_trans

theorem c18735 (m : Model) : m.v 75 ≤ m.v 180 → m.v 180 ≤ m.v 181 → ¬ m.v 75 ≤ m.v 181 → False := neg_trans

theorem c18736 (m : Model) : m.v 75 ≤ m.v 180 → m.v 180 ≤ m.v 188 → ¬ m.v 75 ≤ m.v 188 → False := neg_trans

theorem c18737 (m : Model) : m.v 75 ≤ m.v 180 → m.v 180 ≤ m.v 237 → ¬ m.v 75 ≤ m.v 237 → False := neg_trans

theorem c18743 (m : Model) : m.v 75 ≤ m.v 181 → m.v 181 ≤ m.v 26 → ¬ m.v 75 ≤ m.v 26 → False := neg_trans

theorem c18754 (m : Model) : m.v 75 ≤ m.v 181 → m.v 181 ≤ m.v 90 → ¬ m.v 75 ≤ m.v 90 → False := neg_trans

theorem c18761 (m : Model) : m.v 75 ≤ m.v 181 → m.v 181 ≤ m.v 188 → ¬ m.v 75 ≤ m.v 188 → False := neg_trans

theorem c18763 (m : Model) : m.v 75 ≤ m.v 188 → m.v 188 ≤ m.v 10 → ¬ m.v 75 ≤ m.v 10 → False := neg_trans

theorem c18794 (m : Model) : m.v 75 ≤ m.v 237 → m.v 237 ≤ m.v 26 → ¬ m.v 75 ≤ m.v 26 → False := neg_trans

theorem c18830 (m : Model) : m.v 76 ≤ m.v 9 → m.v 9 ≤ m.v 75 → ¬ m.v 76 ≤ m.v 75 → False := neg_trans

theorem c18836 (m : Model) : m.v 76 ≤ m.v 9 → m.v 9 ≤ m.v 125 → ¬ m.v 76 ≤ m.v 125 → False := neg_trans

theorem c18861 (m : Model) : m.v 76 ≤ m.v 10 → m.v 10 ≤ m.v 125 → ¬ m.v 76 ≤ m.v 125 → False := neg_trans

theorem c18872 (m : Model) : m.v 76 ≤ m.v 11 → m.v 11 ≤ m.v 26 → ¬ m.v 76 ≤ m.v 26 → False := neg_trans

theorem c18873 (m : Model) : m.v 76 ≤ m.v 11 → m.v 11 ≤ m.v 27 → ¬ m.v 76 ≤ m.v 27 → False := neg_trans

theorem c18878 (m : Model) : m.v 76 ≤ m.v 11 → m.v 11 ≤ m.v 68 → ¬ m.v 76 ≤ m.v 68 → False := neg_trans

theorem c18881 (m : Model) : m.v 76 ≤ m.v 11 → m.v 11 ≤ m.v 75 → ¬ m.v 76 ≤ m.v 75 → False := neg_trans

theorem c18893 (m : Model) : m.v 76 ≤ m.v 12 → m.v 12 ≤ m.v 13 → ¬ m.v 76 ≤ m.v 13 → False := neg_trans

theorem c18907 (m : Model) : m.v 76 ≤ m.v 12 → m.v 12 ≤ m.v 82 → ¬ m.v 76 ≤ m.v 82 → False := neg_trans

theorem c18912 (m : Model) : m.v 76 ≤ m.v 12 → m.v 12 ≤ m.v 180 → ¬ m.v 76 ≤ m.v 180 → False := neg_trans

theorem c18915 (m : Model) : m.v 76 ≤ m.v 13 → m.v 13 ≤ m.v 9 → ¬ m.v 76 ≤ m.v 9 → False := neg_trans

theorem c18926 (m : Model) : m.v 76 ≤ m.v 13 → m.v 13 ≤ m.v 66 → ¬ m.v 76 ≤ m.v 66 → False := neg_trans

theorem c18931 (m : Model) : m.v 76 ≤ m.v 13 → m.v 13 ≤ m.v 75 → ¬ m.v 76 ≤ m.v 75 → False := neg_trans

theorem c18935 (m : Model) : m.v 76 ≤ m.v 13 → m.v 13 ≤ m.v 125 → ¬ m.v 76 ≤ m.v 125 → False := neg_trans

theorem c18938 (m : Model) : m.v 76 ≤ m.v 13 → m.v 13 ≤ m.v 181 → ¬ m.v 76 ≤ m.v 181 → False := neg_trans

theorem c18939 (m : Model) : m.v 76 ≤ m.v 13 → m.v 13 ≤ m.v 188 → ¬ m.v 76 ≤ m.v 188 → False := neg_trans

theorem c18942 (m : Model) : m.v 76 ≤ m.v 17 → m.v 17 ≤ m.v 10 → ¬ m.v 76 ≤ m.v 10 → False := neg_trans

theorem c18949 (m : Model) : m.v 76 ≤ m.v 17 → m.v 17 ≤ m.v 27 → ¬ m.v 76 ≤ m.v 27 → False := neg_trans

theorem c18951 (m : Model) : m.v 76 ≤ m.v 17 → m.v 17 ≤ m.v 41 → ¬ m.v 76 ≤ m.v 41 → False := neg_trans

theorem c18957 (m : Model) : m.v 76 ≤ m.v 17 → m.v 17 ≤ m.v 75 → ¬ m.v 76 ≤ m.v 75 → False := neg_trans

theorem c18963 (m : Model) : m.v 76 ≤ m.v 17 → m.v 17 ≤ m.v 180 → ¬ m.v 76 ≤ m.v 180 → False := neg_trans

theorem c18964 (m : Model) : m.v 76 ≤ m.v 17 → m.v 17 ≤ m.v 181 → ¬ m.v 76 ≤ m.v 181 → False := neg_trans

theorem c18969 (m : Model) : m.v 76 ≤ m.v 20 → m.v 20 ≤ m.v 12 → ¬ m.v 76 ≤ m.v 12 → False := neg_trans

theorem c18974 (m : Model) : m.v 76 ≤ m.v 20 → m.v 20 ≤ m.v 27 → ¬ m.v 76 ≤ m.v 27 → False := neg_trans

theorem c18975 (m : Model) : m.v 76 ≤ m.v 20 → m.v 20 ≤ m.v 34 → ¬ m.v 76 ≤ m.v 34 → False := neg_trans

theorem c18981 (m : Model) : m.v 76 ≤ m.v 20 → m.v 20 ≤ m.v 83 → ¬ m.v 76 ≤ m.v 83 → False := neg_trans

theorem c18992 (m : Model) : m.v 76 ≤ m.v 25 → m.v 25 ≤ m.v 10 → ¬ m.v 76 ≤ m.v 10 → False := neg_trans

theorem c18996 (m : Model) : m.v 76 ≤ m.v 25 → m.v 25 ≤ m.v 17 → ¬ m.v 76 ≤ m.v 17 → False := neg_trans

theorem c18998 (m : Model) : m.v 76 ≤ m.v 25 → m.v 25 ≤ m.v 26 → ¬ m.v 76 ≤ m.v 26 → False := neg_trans

theorem c18999 (m : Model) : m.v 76 ≤ m.v 25 → m.v 25 ≤ m.v 27 → ¬ m.v 76 ≤ m.v 27 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
