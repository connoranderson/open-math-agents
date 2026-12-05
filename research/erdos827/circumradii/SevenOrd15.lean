import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c9842 (m : Model) : m.v 25 ≤ m.v 18 → m.v 18 ≤ m.v 124 → ¬ m.v 25 ≤ m.v 124 → False := neg_trans

theorem c9843 (m : Model) : m.v 25 ≤ m.v 18 → m.v 18 ≤ m.v 125 → ¬ m.v 25 ≤ m.v 125 → False := neg_trans

theorem c9846 (m : Model) : m.v 25 ≤ m.v 18 → m.v 18 ≤ m.v 180 → ¬ m.v 25 ≤ m.v 180 → False := neg_trans

theorem c9850 (m : Model) : m.v 25 ≤ m.v 19 → m.v 19 ≤ m.v 10 → ¬ m.v 25 ≤ m.v 10 → False := neg_trans

theorem c9852 (m : Model) : m.v 25 ≤ m.v 19 → m.v 19 ≤ m.v 12 → ¬ m.v 25 ≤ m.v 12 → False := neg_trans

theorem c9856 (m : Model) : m.v 25 ≤ m.v 19 → m.v 19 ≤ m.v 20 → ¬ m.v 25 ≤ m.v 20 → False := neg_trans

theorem c9860 (m : Model) : m.v 25 ≤ m.v 19 → m.v 19 ≤ m.v 34 → ¬ m.v 25 ≤ m.v 34 → False := neg_trans

theorem c9863 (m : Model) : m.v 25 ≤ m.v 19 → m.v 19 ≤ m.v 67 → ¬ m.v 25 ≤ m.v 67 → False := neg_trans

theorem c9865 (m : Model) : m.v 25 ≤ m.v 19 → m.v 19 ≤ m.v 82 → ¬ m.v 25 ≤ m.v 82 → False := neg_trans

theorem c9868 (m : Model) : m.v 25 ≤ m.v 19 → m.v 19 ≤ m.v 125 → ¬ m.v 25 ≤ m.v 125 → False := neg_trans

theorem c9875 (m : Model) : m.v 25 ≤ m.v 20 → m.v 20 ≤ m.v 10 → ¬ m.v 25 ≤ m.v 10 → False := neg_trans

theorem c9878 (m : Model) : m.v 25 ≤ m.v 20 → m.v 20 ≤ m.v 13 → ¬ m.v 25 ≤ m.v 13 → False := neg_trans

theorem c9882 (m : Model) : m.v 25 ≤ m.v 20 → m.v 20 ≤ m.v 26 → ¬ m.v 25 ≤ m.v 26 → False := neg_trans

theorem c9886 (m : Model) : m.v 25 ≤ m.v 20 → m.v 20 ≤ m.v 41 → ¬ m.v 25 ≤ m.v 41 → False := neg_trans

theorem c9888 (m : Model) : m.v 25 ≤ m.v 20 → m.v 20 ≤ m.v 67 → ¬ m.v 25 ≤ m.v 67 → False := neg_trans

theorem c9891 (m : Model) : m.v 25 ≤ m.v 20 → m.v 20 ≤ m.v 123 → ¬ m.v 25 ≤ m.v 123 → False := neg_trans

theorem c9897 (m : Model) : m.v 25 ≤ m.v 20 → m.v 20 ≤ m.v 188 → ¬ m.v 25 ≤ m.v 188 → False := neg_trans

theorem c9898 (m : Model) : m.v 25 ≤ m.v 20 → m.v 20 ≤ m.v 237 → ¬ m.v 25 ≤ m.v 237 → False := neg_trans

theorem c9901 (m : Model) : m.v 25 ≤ m.v 26 → m.v 26 ≤ m.v 11 → ¬ m.v 25 ≤ m.v 11 → False := neg_trans

theorem c9902 (m : Model) : m.v 25 ≤ m.v 26 → m.v 26 ≤ m.v 12 → ¬ m.v 25 ≤ m.v 12 → False := neg_trans

theorem c9906 (m : Model) : m.v 25 ≤ m.v 26 → m.v 26 ≤ m.v 19 → ¬ m.v 25 ≤ m.v 19 → False := neg_trans

theorem c9907 (m : Model) : m.v 25 ≤ m.v 26 → m.v 26 ≤ m.v 20 → ¬ m.v 25 ≤ m.v 20 → False := neg_trans

theorem c9913 (m : Model) : m.v 25 ≤ m.v 26 → m.v 26 ≤ m.v 74 → ¬ m.v 25 ≤ m.v 74 → False := neg_trans

theorem c9914 (m : Model) : m.v 25 ≤ m.v 26 → m.v 26 ≤ m.v 75 → ¬ m.v 25 ≤ m.v 75 → False := neg_trans

theorem c9915 (m : Model) : m.v 25 ≤ m.v 26 → m.v 26 ≤ m.v 76 → ¬ m.v 25 ≤ m.v 76 → False := neg_trans

theorem c9916 (m : Model) : m.v 25 ≤ m.v 26 → m.v 26 ≤ m.v 82 → ¬ m.v 25 ≤ m.v 82 → False := neg_trans

theorem c9917 (m : Model) : m.v 25 ≤ m.v 26 → m.v 26 ≤ m.v 123 → ¬ m.v 25 ≤ m.v 123 → False := neg_trans

theorem c9918 (m : Model) : m.v 25 ≤ m.v 26 → m.v 26 ≤ m.v 124 → ¬ m.v 25 ≤ m.v 124 → False := neg_trans

theorem c9919 (m : Model) : m.v 25 ≤ m.v 26 → m.v 26 ≤ m.v 125 → ¬ m.v 25 ≤ m.v 125 → False := neg_trans

theorem c9920 (m : Model) : m.v 25 ≤ m.v 26 → m.v 26 ≤ m.v 131 → ¬ m.v 25 ≤ m.v 131 → False := neg_trans

theorem c9925 (m : Model) : m.v 25 ≤ m.v 27 → m.v 27 ≤ m.v 9 → ¬ m.v 25 ≤ m.v 9 → False := neg_trans

theorem c9926 (m : Model) : m.v 25 ≤ m.v 27 → m.v 27 ≤ m.v 10 → ¬ m.v 25 ≤ m.v 10 → False := neg_trans

theorem c9927 (m : Model) : m.v 25 ≤ m.v 27 → m.v 27 ≤ m.v 11 → ¬ m.v 25 ≤ m.v 11 → False := neg_trans

theorem c9933 (m : Model) : m.v 25 ≤ m.v 27 → m.v 27 ≤ m.v 20 → ¬ m.v 25 ≤ m.v 20 → False := neg_trans

theorem c9937 (m : Model) : m.v 25 ≤ m.v 27 → m.v 27 ≤ m.v 41 → ¬ m.v 25 ≤ m.v 41 → False := neg_trans

theorem c9939 (m : Model) : m.v 25 ≤ m.v 27 → m.v 27 ≤ m.v 74 → ¬ m.v 25 ≤ m.v 74 → False := neg_trans

theorem c9943 (m : Model) : m.v 25 ≤ m.v 27 → m.v 27 ≤ m.v 123 → ¬ m.v 25 ≤ m.v 123 → False := neg_trans

theorem c9945 (m : Model) : m.v 25 ≤ m.v 27 → m.v 27 ≤ m.v 125 → ¬ m.v 25 ≤ m.v 125 → False := neg_trans

theorem c9952 (m : Model) : m.v 25 ≤ m.v 33 → m.v 33 ≤ m.v 10 → ¬ m.v 25 ≤ m.v 10 → False := neg_trans

theorem c9958 (m : Model) : m.v 25 ≤ m.v 33 → m.v 33 ≤ m.v 19 → ¬ m.v 25 ≤ m.v 19 → False := neg_trans

theorem c9963 (m : Model) : m.v 25 ≤ m.v 33 → m.v 33 ≤ m.v 41 → ¬ m.v 25 ≤ m.v 41 → False := neg_trans

theorem c9965 (m : Model) : m.v 25 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 25 ≤ m.v 74 → False := neg_trans

theorem c9969 (m : Model) : m.v 25 ≤ m.v 33 → m.v 33 ≤ m.v 123 → ¬ m.v 25 ≤ m.v 123 → False := neg_trans

theorem c9970 (m : Model) : m.v 25 ≤ m.v 33 → m.v 33 ≤ m.v 124 → ¬ m.v 25 ≤ m.v 124 → False := neg_trans

theorem c9971 (m : Model) : m.v 25 ≤ m.v 33 → m.v 33 ≤ m.v 131 → ¬ m.v 25 ≤ m.v 131 → False := neg_trans

theorem c9978 (m : Model) : m.v 25 ≤ m.v 34 → m.v 34 ≤ m.v 10 → ¬ m.v 25 ≤ m.v 10 → False := neg_trans

theorem c9981 (m : Model) : m.v 25 ≤ m.v 34 → m.v 34 ≤ m.v 13 → ¬ m.v 25 ≤ m.v 13 → False := neg_trans

theorem c9991 (m : Model) : m.v 25 ≤ m.v 34 → m.v 34 ≤ m.v 74 → ¬ m.v 25 ≤ m.v 74 → False := neg_trans

theorem c9995 (m : Model) : m.v 25 ≤ m.v 34 → m.v 34 ≤ m.v 123 → ¬ m.v 25 ≤ m.v 123 → False := neg_trans

theorem c9998 (m : Model) : m.v 25 ≤ m.v 34 → m.v 34 ≤ m.v 132 → ¬ m.v 25 ≤ m.v 132 → False := neg_trans

theorem c9999 (m : Model) : m.v 25 ≤ m.v 34 → m.v 34 ≤ m.v 180 → ¬ m.v 25 ≤ m.v 180 → False := neg_trans

theorem c10006 (m : Model) : m.v 25 ≤ m.v 41 → m.v 41 ≤ m.v 12 → ¬ m.v 25 ≤ m.v 12 → False := neg_trans

theorem c10007 (m : Model) : m.v 25 ≤ m.v 41 → m.v 41 ≤ m.v 13 → ¬ m.v 25 ≤ m.v 13 → False := neg_trans

theorem c10008 (m : Model) : m.v 25 ≤ m.v 41 → m.v 41 ≤ m.v 17 → ¬ m.v 25 ≤ m.v 17 → False := neg_trans

theorem c10032 (m : Model) : m.v 25 ≤ m.v 66 → m.v 66 ≤ m.v 13 → ¬ m.v 25 ≤ m.v 13 → False := neg_trans

theorem c10034 (m : Model) : m.v 25 ≤ m.v 66 → m.v 66 ≤ m.v 18 → ¬ m.v 25 ≤ m.v 18 → False := neg_trans

theorem c10040 (m : Model) : m.v 25 ≤ m.v 66 → m.v 66 ≤ m.v 74 → ¬ m.v 25 ≤ m.v 74 → False := neg_trans

theorem c10044 (m : Model) : m.v 25 ≤ m.v 66 → m.v 66 ≤ m.v 83 → ¬ m.v 25 ≤ m.v 83 → False := neg_trans

theorem c10055 (m : Model) : m.v 25 ≤ m.v 67 → m.v 67 ≤ m.v 11 → ¬ m.v 25 ≤ m.v 11 → False := neg_trans

theorem c10059 (m : Model) : m.v 25 ≤ m.v 67 → m.v 67 ≤ m.v 18 → ¬ m.v 25 ≤ m.v 18 → False := neg_trans

theorem c10060 (m : Model) : m.v 25 ≤ m.v 67 → m.v 67 ≤ m.v 19 → ¬ m.v 25 ≤ m.v 19 → False := neg_trans

theorem c10062 (m : Model) : m.v 25 ≤ m.v 67 → m.v 67 ≤ m.v 33 → ¬ m.v 25 ≤ m.v 33 → False := neg_trans

theorem c10065 (m : Model) : m.v 25 ≤ m.v 67 → m.v 67 ≤ m.v 74 → ¬ m.v 25 ≤ m.v 74 → False := neg_trans

theorem c10067 (m : Model) : m.v 25 ≤ m.v 67 → m.v 67 ≤ m.v 76 → ¬ m.v 25 ≤ m.v 76 → False := neg_trans

theorem c10068 (m : Model) : m.v 25 ≤ m.v 67 → m.v 67 ≤ m.v 82 → ¬ m.v 25 ≤ m.v 82 → False := neg_trans

theorem c10069 (m : Model) : m.v 25 ≤ m.v 67 → m.v 67 ≤ m.v 83 → ¬ m.v 25 ≤ m.v 83 → False := neg_trans

theorem c10070 (m : Model) : m.v 25 ≤ m.v 67 → m.v 67 ≤ m.v 123 → ¬ m.v 25 ≤ m.v 123 → False := neg_trans

theorem c10071 (m : Model) : m.v 25 ≤ m.v 67 → m.v 67 ≤ m.v 124 → ¬ m.v 25 ≤ m.v 124 → False := neg_trans

theorem c10072 (m : Model) : m.v 25 ≤ m.v 67 → m.v 67 ≤ m.v 125 → ¬ m.v 25 ≤ m.v 125 → False := neg_trans

theorem c10073 (m : Model) : m.v 25 ≤ m.v 67 → m.v 67 ≤ m.v 131 → ¬ m.v 25 ≤ m.v 131 → False := neg_trans

theorem c10111 (m : Model) : m.v 25 ≤ m.v 75 → m.v 75 ≤ m.v 26 → ¬ m.v 25 ≤ m.v 26 → False := neg_trans

theorem c10113 (m : Model) : m.v 25 ≤ m.v 75 → m.v 75 ≤ m.v 33 → ¬ m.v 25 ≤ m.v 33 → False := neg_trans

theorem c10116 (m : Model) : m.v 25 ≤ m.v 75 → m.v 75 ≤ m.v 67 → ¬ m.v 25 ≤ m.v 67 → False := neg_trans

theorem c10118 (m : Model) : m.v 25 ≤ m.v 75 → m.v 75 ≤ m.v 76 → ¬ m.v 25 ≤ m.v 76 → False := neg_trans

theorem c10119 (m : Model) : m.v 25 ≤ m.v 75 → m.v 75 ≤ m.v 82 → ¬ m.v 25 ≤ m.v 82 → False := neg_trans

theorem c10123 (m : Model) : m.v 25 ≤ m.v 75 → m.v 75 ≤ m.v 125 → ¬ m.v 25 ≤ m.v 125 → False := neg_trans

theorem c10124 (m : Model) : m.v 25 ≤ m.v 75 → m.v 75 ≤ m.v 131 → ¬ m.v 25 ≤ m.v 131 → False := neg_trans

theorem c10136 (m : Model) : m.v 25 ≤ m.v 76 → m.v 76 ≤ m.v 26 → ¬ m.v 25 ≤ m.v 26 → False := neg_trans

theorem c10137 (m : Model) : m.v 25 ≤ m.v 76 → m.v 76 ≤ m.v 27 → ¬ m.v 25 ≤ m.v 27 → False := neg_trans

theorem c10144 (m : Model) : m.v 25 ≤ m.v 76 → m.v 76 ≤ m.v 82 → ¬ m.v 25 ≤ m.v 82 → False := neg_trans

theorem c10145 (m : Model) : m.v 25 ≤ m.v 76 → m.v 76 ≤ m.v 83 → ¬ m.v 25 ≤ m.v 83 → False := neg_trans

theorem c10146 (m : Model) : m.v 25 ≤ m.v 76 → m.v 76 ≤ m.v 123 → ¬ m.v 25 ≤ m.v 123 → False := neg_trans

theorem c10151 (m : Model) : m.v 25 ≤ m.v 76 → m.v 76 ≤ m.v 181 → ¬ m.v 25 ≤ m.v 181 → False := neg_trans

theorem c10162 (m : Model) : m.v 25 ≤ m.v 82 → m.v 82 ≤ m.v 33 → ¬ m.v 25 ≤ m.v 33 → False := neg_trans

theorem c10166 (m : Model) : m.v 25 ≤ m.v 82 → m.v 82 ≤ m.v 67 → ¬ m.v 25 ≤ m.v 67 → False := neg_trans

theorem c10167 (m : Model) : m.v 25 ≤ m.v 82 → m.v 82 ≤ m.v 74 → ¬ m.v 25 ≤ m.v 74 → False := neg_trans

theorem c10169 (m : Model) : m.v 25 ≤ m.v 82 → m.v 82 ≤ m.v 76 → ¬ m.v 25 ≤ m.v 76 → False := neg_trans

theorem c10170 (m : Model) : m.v 25 ≤ m.v 82 → m.v 82 ≤ m.v 83 → ¬ m.v 25 ≤ m.v 83 → False := neg_trans

theorem c10173 (m : Model) : m.v 25 ≤ m.v 82 → m.v 82 ≤ m.v 131 → ¬ m.v 25 ≤ m.v 131 → False := neg_trans

theorem c10175 (m : Model) : m.v 25 ≤ m.v 82 → m.v 82 ≤ m.v 180 → ¬ m.v 25 ≤ m.v 180 → False := neg_trans

theorem c10176 (m : Model) : m.v 25 ≤ m.v 82 → m.v 82 ≤ m.v 181 → ¬ m.v 25 ≤ m.v 181 → False := neg_trans

theorem c10186 (m : Model) : m.v 25 ≤ m.v 83 → m.v 83 ≤ m.v 27 → ¬ m.v 25 ≤ m.v 27 → False := neg_trans

theorem c10187 (m : Model) : m.v 25 ≤ m.v 83 → m.v 83 ≤ m.v 33 → ¬ m.v 25 ≤ m.v 33 → False := neg_trans

theorem c10188 (m : Model) : m.v 25 ≤ m.v 83 → m.v 83 ≤ m.v 34 → ¬ m.v 25 ≤ m.v 34 → False := neg_trans

theorem c10190 (m : Model) : m.v 25 ≤ m.v 83 → m.v 83 ≤ m.v 66 → ¬ m.v 25 ≤ m.v 66 → False := neg_trans

theorem c10191 (m : Model) : m.v 25 ≤ m.v 83 → m.v 83 ≤ m.v 67 → ¬ m.v 25 ≤ m.v 67 → False := neg_trans

theorem c10199 (m : Model) : m.v 25 ≤ m.v 83 → m.v 83 ≤ m.v 132 → ¬ m.v 25 ≤ m.v 132 → False := neg_trans

theorem c10200 (m : Model) : m.v 25 ≤ m.v 83 → m.v 83 ≤ m.v 180 → ¬ m.v 25 ≤ m.v 180 → False := neg_trans

theorem c10206 (m : Model) : m.v 25 ≤ m.v 123 → m.v 123 ≤ m.v 11 → ¬ m.v 25 ≤ m.v 11 → False := neg_trans

theorem c10210 (m : Model) : m.v 25 ≤ m.v 123 → m.v 123 ≤ m.v 20 → ¬ m.v 25 ≤ m.v 20 → False := neg_trans

theorem c10236 (m : Model) : m.v 25 ≤ m.v 124 → m.v 124 ≤ m.v 20 → ¬ m.v 25 ≤ m.v 20 → False := neg_trans

theorem c10237 (m : Model) : m.v 25 ≤ m.v 124 → m.v 124 ≤ m.v 26 → ¬ m.v 25 ≤ m.v 26 → False := neg_trans

theorem c10239 (m : Model) : m.v 25 ≤ m.v 124 → m.v 124 ≤ m.v 33 → ¬ m.v 25 ≤ m.v 33 → False := neg_trans

theorem c10242 (m : Model) : m.v 25 ≤ m.v 124 → m.v 124 ≤ m.v 67 → ¬ m.v 25 ≤ m.v 67 → False := neg_trans

theorem c10243 (m : Model) : m.v 25 ≤ m.v 124 → m.v 124 ≤ m.v 74 → ¬ m.v 25 ≤ m.v 74 → False := neg_trans

theorem c10244 (m : Model) : m.v 25 ≤ m.v 124 → m.v 124 ≤ m.v 75 → ¬ m.v 25 ≤ m.v 75 → False := neg_trans

theorem c10245 (m : Model) : m.v 25 ≤ m.v 124 → m.v 124 ≤ m.v 76 → ¬ m.v 25 ≤ m.v 76 → False := neg_trans

theorem c10248 (m : Model) : m.v 25 ≤ m.v 124 → m.v 124 ≤ m.v 125 → ¬ m.v 25 ≤ m.v 125 → False := neg_trans

theorem c10249 (m : Model) : m.v 25 ≤ m.v 124 → m.v 124 ≤ m.v 131 → ¬ m.v 25 ≤ m.v 131 → False := neg_trans

theorem c10257 (m : Model) : m.v 25 ≤ m.v 125 → m.v 125 ≤ m.v 13 → ¬ m.v 25 ≤ m.v 13 → False := neg_trans

theorem c10260 (m : Model) : m.v 25 ≤ m.v 125 → m.v 125 ≤ m.v 19 → ¬ m.v 25 ≤ m.v 19 → False := neg_trans

theorem c10261 (m : Model) : m.v 25 ≤ m.v 125 → m.v 125 ≤ m.v 20 → ¬ m.v 25 ≤ m.v 20 → False := neg_trans

theorem c10262 (m : Model) : m.v 25 ≤ m.v 125 → m.v 125 ≤ m.v 26 → ¬ m.v 25 ≤ m.v 26 → False := neg_trans

theorem c10263 (m : Model) : m.v 25 ≤ m.v 125 → m.v 125 ≤ m.v 27 → ¬ m.v 25 ≤ m.v 27 → False := neg_trans

theorem c10266 (m : Model) : m.v 25 ≤ m.v 125 → m.v 125 ≤ m.v 66 → ¬ m.v 25 ≤ m.v 66 → False := neg_trans

theorem c10267 (m : Model) : m.v 25 ≤ m.v 125 → m.v 125 ≤ m.v 67 → ¬ m.v 25 ≤ m.v 67 → False := neg_trans

theorem c10268 (m : Model) : m.v 25 ≤ m.v 125 → m.v 125 ≤ m.v 74 → ¬ m.v 25 ≤ m.v 74 → False := neg_trans

theorem c10269 (m : Model) : m.v 25 ≤ m.v 125 → m.v 125 ≤ m.v 75 → ¬ m.v 25 ≤ m.v 75 → False := neg_trans

theorem c10270 (m : Model) : m.v 25 ≤ m.v 125 → m.v 125 ≤ m.v 76 → ¬ m.v 25 ≤ m.v 76 → False := neg_trans

theorem c10271 (m : Model) : m.v 25 ≤ m.v 125 → m.v 125 ≤ m.v 83 → ¬ m.v 25 ≤ m.v 83 → False := neg_trans

theorem c10272 (m : Model) : m.v 25 ≤ m.v 125 → m.v 125 ≤ m.v 123 → ¬ m.v 25 ≤ m.v 123 → False := neg_trans

theorem c10274 (m : Model) : m.v 25 ≤ m.v 125 → m.v 125 ≤ m.v 131 → ¬ m.v 25 ≤ m.v 131 → False := neg_trans

theorem c10275 (m : Model) : m.v 25 ≤ m.v 125 → m.v 125 ≤ m.v 132 → ¬ m.v 25 ≤ m.v 132 → False := neg_trans

theorem c10277 (m : Model) : m.v 25 ≤ m.v 125 → m.v 125 ≤ m.v 181 → ¬ m.v 25 ≤ m.v 181 → False := neg_trans

theorem c10288 (m : Model) : m.v 25 ≤ m.v 131 → m.v 131 ≤ m.v 33 → ¬ m.v 25 ≤ m.v 33 → False := neg_trans

theorem c10291 (m : Model) : m.v 25 ≤ m.v 131 → m.v 131 ≤ m.v 66 → ¬ m.v 25 ≤ m.v 66 → False := neg_trans

theorem c10292 (m : Model) : m.v 25 ≤ m.v 131 → m.v 131 ≤ m.v 67 → ¬ m.v 25 ≤ m.v 67 → False := neg_trans

theorem c10293 (m : Model) : m.v 25 ≤ m.v 131 → m.v 131 ≤ m.v 74 → ¬ m.v 25 ≤ m.v 74 → False := neg_trans

theorem c10294 (m : Model) : m.v 25 ≤ m.v 131 → m.v 131 ≤ m.v 75 → ¬ m.v 25 ≤ m.v 75 → False := neg_trans

theorem c10295 (m : Model) : m.v 25 ≤ m.v 131 → m.v 131 ≤ m.v 82 → ¬ m.v 25 ≤ m.v 82 → False := neg_trans

theorem c10297 (m : Model) : m.v 25 ≤ m.v 131 → m.v 131 ≤ m.v 123 → ¬ m.v 25 ≤ m.v 123 → False := neg_trans

theorem c10299 (m : Model) : m.v 25 ≤ m.v 131 → m.v 131 ≤ m.v 125 → ¬ m.v 25 ≤ m.v 125 → False := neg_trans

theorem c10300 (m : Model) : m.v 25 ≤ m.v 131 → m.v 131 ≤ m.v 132 → ¬ m.v 25 ≤ m.v 132 → False := neg_trans

theorem c10301 (m : Model) : m.v 25 ≤ m.v 131 → m.v 131 ≤ m.v 180 → ¬ m.v 25 ≤ m.v 180 → False := neg_trans

theorem c10311 (m : Model) : m.v 25 ≤ m.v 132 → m.v 132 ≤ m.v 20 → ¬ m.v 25 ≤ m.v 20 → False := neg_trans

theorem c10312 (m : Model) : m.v 25 ≤ m.v 132 → m.v 132 ≤ m.v 27 → ¬ m.v 25 ≤ m.v 27 → False := neg_trans

theorem c10313 (m : Model) : m.v 25 ≤ m.v 132 → m.v 132 ≤ m.v 33 → ¬ m.v 25 ≤ m.v 33 → False := neg_trans

theorem c10314 (m : Model) : m.v 25 ≤ m.v 132 → m.v 132 ≤ m.v 34 → ¬ m.v 25 ≤ m.v 34 → False := neg_trans

theorem c10317 (m : Model) : m.v 25 ≤ m.v 132 → m.v 132 ≤ m.v 67 → ¬ m.v 25 ≤ m.v 67 → False := neg_trans

theorem c10318 (m : Model) : m.v 25 ≤ m.v 132 → m.v 132 ≤ m.v 74 → ¬ m.v 25 ≤ m.v 74 → False := neg_trans

theorem c10321 (m : Model) : m.v 25 ≤ m.v 132 → m.v 132 ≤ m.v 83 → ¬ m.v 25 ≤ m.v 83 → False := neg_trans

theorem c10322 (m : Model) : m.v 25 ≤ m.v 132 → m.v 132 ≤ m.v 123 → ¬ m.v 25 ≤ m.v 123 → False := neg_trans

theorem c10340 (m : Model) : m.v 25 ≤ m.v 180 → m.v 180 ≤ m.v 41 → ¬ m.v 25 ≤ m.v 41 → False := neg_trans

theorem c10347 (m : Model) : m.v 25 ≤ m.v 180 → m.v 180 ≤ m.v 83 → ¬ m.v 25 ≤ m.v 83 → False := neg_trans

theorem c10394 (m : Model) : m.v 25 ≤ m.v 188 → m.v 188 ≤ m.v 74 → ¬ m.v 25 ≤ m.v 74 → False := neg_trans

theorem c10419 (m : Model) : m.v 25 ≤ m.v 237 → m.v 237 ≤ m.v 74 → ¬ m.v 25 ≤ m.v 74 → False := neg_trans

theorem c10438 (m : Model) : m.v 26 ≤ m.v 9 → m.v 9 ≤ m.v 19 → ¬ m.v 26 ≤ m.v 19 → False := neg_trans

theorem c10440 (m : Model) : m.v 26 ≤ m.v 9 → m.v 9 ≤ m.v 25 → ¬ m.v 26 ≤ m.v 25 → False := neg_trans

theorem c10453 (m : Model) : m.v 26 ≤ m.v 9 → m.v 9 ≤ m.v 124 → ¬ m.v 26 ≤ m.v 124 → False := neg_trans

theorem c10455 (m : Model) : m.v 26 ≤ m.v 9 → m.v 9 ≤ m.v 131 → ¬ m.v 26 ≤ m.v 131 → False := neg_trans

theorem c10478 (m : Model) : m.v 26 ≤ m.v 10 → m.v 10 ≤ m.v 124 → ¬ m.v 26 ≤ m.v 124 → False := neg_trans

theorem c10485 (m : Model) : m.v 26 ≤ m.v 11 → m.v 11 ≤ m.v 12 → ¬ m.v 26 ≤ m.v 12 → False := neg_trans

theorem c10508 (m : Model) : m.v 26 ≤ m.v 12 → m.v 12 ≤ m.v 9 → ¬ m.v 26 ≤ m.v 9 → False := neg_trans

theorem c10511 (m : Model) : m.v 26 ≤ m.v 12 → m.v 12 ≤ m.v 13 → ¬ m.v 26 ≤ m.v 13 → False := neg_trans

theorem c10512 (m : Model) : m.v 26 ≤ m.v 12 → m.v 12 ≤ m.v 17 → ¬ m.v 26 ≤ m.v 17 → False := neg_trans

theorem c10516 (m : Model) : m.v 26 ≤ m.v 12 → m.v 12 ≤ m.v 25 → ¬ m.v 26 ≤ m.v 25 → False := neg_trans

theorem c10528 (m : Model) : m.v 26 ≤ m.v 12 → m.v 12 ≤ m.v 124 → ¬ m.v 26 ≤ m.v 124 → False := neg_trans

theorem c10529 (m : Model) : m.v 26 ≤ m.v 12 → m.v 12 ≤ m.v 131 → ¬ m.v 26 ≤ m.v 131 → False := neg_trans

theorem c10531 (m : Model) : m.v 26 ≤ m.v 12 → m.v 12 ≤ m.v 180 → ¬ m.v 26 ≤ m.v 180 → False := neg_trans

theorem c10544 (m : Model) : m.v 26 ≤ m.v 13 → m.v 13 ≤ m.v 33 → ¬ m.v 26 ≤ m.v 33 → False := neg_trans

theorem c10547 (m : Model) : m.v 26 ≤ m.v 13 → m.v 13 ≤ m.v 66 → ¬ m.v 26 ≤ m.v 66 → False := neg_trans

theorem c10549 (m : Model) : m.v 26 ≤ m.v 13 → m.v 13 ≤ m.v 74 → ¬ m.v 26 ≤ m.v 74 → False := neg_trans

theorem c10550 (m : Model) : m.v 26 ≤ m.v 13 → m.v 13 ≤ m.v 75 → ¬ m.v 26 ≤ m.v 75 → False := neg_trans

theorem c10559 (m : Model) : m.v 26 ≤ m.v 17 → m.v 17 ≤ m.v 9 → ¬ m.v 26 ≤ m.v 9 → False := neg_trans

theorem c10571 (m : Model) : m.v 26 ≤ m.v 17 → m.v 17 ≤ m.v 41 → ¬ m.v 26 ≤ m.v 41 → False := neg_trans

theorem c10575 (m : Model) : m.v 26 ≤ m.v 17 → m.v 17 ≤ m.v 75 → ¬ m.v 26 ≤ m.v 75 → False := neg_trans

theorem c10582 (m : Model) : m.v 26 ≤ m.v 17 → m.v 17 ≤ m.v 180 → ¬ m.v 26 ≤ m.v 180 → False := neg_trans

theorem c10591 (m : Model) : m.v 26 ≤ m.v 18 → m.v 18 ≤ m.v 19 → ¬ m.v 26 ≤ m.v 19 → False := neg_trans

theorem c10599 (m : Model) : m.v 26 ≤ m.v 18 → m.v 18 ≤ m.v 68 → ¬ m.v 26 ≤ m.v 68 → False := neg_trans

theorem c10601 (m : Model) : m.v 26 ≤ m.v 18 → m.v 18 ≤ m.v 82 → ¬ m.v 26 ≤ m.v 82 → False := neg_trans

theorem c10614 (m : Model) : m.v 26 ≤ m.v 19 → m.v 19 ≤ m.v 13 → ¬ m.v 26 ≤ m.v 13 → False := neg_trans

theorem c10616 (m : Model) : m.v 26 ≤ m.v 19 → m.v 19 ≤ m.v 18 → ¬ m.v 26 ≤ m.v 18 → False := neg_trans

theorem c10617 (m : Model) : m.v 26 ≤ m.v 19 → m.v 19 ≤ m.v 20 → ¬ m.v 26 ≤ m.v 20 → False := neg_trans

theorem c10618 (m : Model) : m.v 26 ≤ m.v 19 → m.v 19 ≤ m.v 25 → ¬ m.v 26 ≤ m.v 25 → False := neg_trans

theorem c10619 (m : Model) : m.v 26 ≤ m.v 19 → m.v 19 ≤ m.v 27 → ¬ m.v 26 ≤ m.v 27 → False := neg_trans

theorem c10621 (m : Model) : m.v 26 ≤ m.v 19 → m.v 19 ≤ m.v 34 → ¬ m.v 26 ≤ m.v 34 → False := neg_trans

theorem c10625 (m : Model) : m.v 26 ≤ m.v 19 → m.v 19 ≤ m.v 75 → ¬ m.v 26 ≤ m.v 75 → False := neg_trans

theorem c10626 (m : Model) : m.v 26 ≤ m.v 19 → m.v 19 ≤ m.v 82 → ¬ m.v 26 ≤ m.v 82 → False := neg_trans

theorem c10630 (m : Model) : m.v 26 ≤ m.v 19 → m.v 19 ≤ m.v 125 → ¬ m.v 26 ≤ m.v 125 → False := neg_trans

theorem c10633 (m : Model) : m.v 26 ≤ m.v 19 → m.v 19 ≤ m.v 180 → ¬ m.v 26 ≤ m.v 180 → False := neg_trans

theorem c10634 (m : Model) : m.v 26 ≤ m.v 19 → m.v 19 ≤ m.v 188 → ¬ m.v 26 ≤ m.v 188 → False := neg_trans

theorem c10640 (m : Model) : m.v 26 ≤ m.v 20 → m.v 20 ≤ m.v 13 → ¬ m.v 26 ≤ m.v 13 → False := neg_trans

theorem c10644 (m : Model) : m.v 26 ≤ m.v 20 → m.v 20 ≤ m.v 25 → ¬ m.v 26 ≤ m.v 25 → False := neg_trans

theorem c10646 (m : Model) : m.v 26 ≤ m.v 20 → m.v 20 ≤ m.v 33 → ¬ m.v 26 ≤ m.v 33 → False := neg_trans

theorem c10649 (m : Model) : m.v 26 ≤ m.v 20 → m.v 20 ≤ m.v 66 → ¬ m.v 26 ≤ m.v 66 → False := neg_trans

theorem c10653 (m : Model) : m.v 26 ≤ m.v 20 → m.v 20 ≤ m.v 123 → ¬ m.v 26 ≤ m.v 123 → False := neg_trans

theorem c10654 (m : Model) : m.v 26 ≤ m.v 20 → m.v 20 ≤ m.v 124 → ¬ m.v 26 ≤ m.v 124 → False := neg_trans

theorem c10677 (m : Model) : m.v 26 ≤ m.v 25 → m.v 25 ≤ m.v 76 → ¬ m.v 26 ≤ m.v 76 → False := neg_trans

theorem c10680 (m : Model) : m.v 26 ≤ m.v 25 → m.v 25 ≤ m.v 124 → ¬ m.v 26 ≤ m.v 124 → False := neg_trans

theorem c10681 (m : Model) : m.v 26 ≤ m.v 25 → m.v 25 ≤ m.v 125 → ¬ m.v 26 ≤ m.v 125 → False := neg_trans

theorem c10691 (m : Model) : m.v 26 ≤ m.v 27 → m.v 27 ≤ m.v 13 → ¬ m.v 26 ≤ m.v 13 → False := neg_trans

theorem c10694 (m : Model) : m.v 26 ≤ m.v 27 → m.v 27 ≤ m.v 19 → ¬ m.v 26 ≤ m.v 19 → False := neg_trans

theorem c10695 (m : Model) : m.v 26 ≤ m.v 27 → m.v 27 ≤ m.v 20 → ¬ m.v 26 ≤ m.v 20 → False := neg_trans

theorem c10697 (m : Model) : m.v 26 ≤ m.v 27 → m.v 27 ≤ m.v 33 → ¬ m.v 26 ≤ m.v 33 → False := neg_trans

theorem c10698 (m : Model) : m.v 26 ≤ m.v 27 → m.v 27 ≤ m.v 34 → ¬ m.v 26 ≤ m.v 34 → False := neg_trans

theorem c10700 (m : Model) : m.v 26 ≤ m.v 27 → m.v 27 ≤ m.v 66 → ¬ m.v 26 ≤ m.v 66 → False := neg_trans

theorem c10701 (m : Model) : m.v 26 ≤ m.v 27 → m.v 27 ≤ m.v 74 → ¬ m.v 26 ≤ m.v 74 → False := neg_trans

theorem c10702 (m : Model) : m.v 26 ≤ m.v 27 → m.v 27 ≤ m.v 75 → ¬ m.v 26 ≤ m.v 75 → False := neg_trans

theorem c10704 (m : Model) : m.v 26 ≤ m.v 27 → m.v 27 ≤ m.v 90 → ¬ m.v 26 ≤ m.v 90 → False := neg_trans

theorem c10706 (m : Model) : m.v 26 ≤ m.v 27 → m.v 27 ≤ m.v 124 → ¬ m.v 26 ≤ m.v 124 → False := neg_trans

theorem c10708 (m : Model) : m.v 26 ≤ m.v 27 → m.v 27 ≤ m.v 139 → ¬ m.v 26 ≤ m.v 139 → False := neg_trans

theorem c10709 (m : Model) : m.v 26 ≤ m.v 27 → m.v 27 ≤ m.v 180 → ¬ m.v 26 ≤ m.v 180 → False := neg_trans

theorem c10714 (m : Model) : m.v 26 ≤ m.v 33 → m.v 33 ≤ m.v 10 → ¬ m.v 26 ≤ m.v 10 → False := neg_trans

theorem c10718 (m : Model) : m.v 26 ≤ m.v 33 → m.v 33 ≤ m.v 17 → ¬ m.v 26 ≤ m.v 17 → False := neg_trans

theorem c10721 (m : Model) : m.v 26 ≤ m.v 33 → m.v 33 ≤ m.v 20 → ¬ m.v 26 ≤ m.v 20 → False := neg_trans

theorem c10723 (m : Model) : m.v 26 ≤ m.v 33 → m.v 33 ≤ m.v 27 → ¬ m.v 26 ≤ m.v 27 → False := neg_trans

theorem c10724 (m : Model) : m.v 26 ≤ m.v 33 → m.v 33 ≤ m.v 34 → ¬ m.v 26 ≤ m.v 34 → False := neg_trans

theorem c10726 (m : Model) : m.v 26 ≤ m.v 33 → m.v 33 ≤ m.v 68 → ¬ m.v 26 ≤ m.v 68 → False := neg_trans

theorem c10727 (m : Model) : m.v 26 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 26 ≤ m.v 74 → False := neg_trans

theorem c10728 (m : Model) : m.v 26 ≤ m.v 33 → m.v 33 ≤ m.v 75 → ¬ m.v 26 ≤ m.v 75 → False := neg_trans

theorem c10729 (m : Model) : m.v 26 ≤ m.v 33 → m.v 33 ≤ m.v 82 → ¬ m.v 26 ≤ m.v 82 → False := neg_trans

theorem c10732 (m : Model) : m.v 26 ≤ m.v 33 → m.v 33 ≤ m.v 124 → ¬ m.v 26 ≤ m.v 124 → False := neg_trans

theorem c10733 (m : Model) : m.v 26 ≤ m.v 33 → m.v 33 ≤ m.v 131 → ¬ m.v 26 ≤ m.v 131 → False := neg_trans

theorem c10740 (m : Model) : m.v 26 ≤ m.v 34 → m.v 34 ≤ m.v 10 → ¬ m.v 26 ≤ m.v 10 → False := neg_trans

theorem c10743 (m : Model) : m.v 26 ≤ m.v 34 → m.v 34 ≤ m.v 13 → ¬ m.v 26 ≤ m.v 13 → False := neg_trans

theorem c10744 (m : Model) : m.v 26 ≤ m.v 34 → m.v 34 ≤ m.v 17 → ¬ m.v 26 ≤ m.v 17 → False := neg_trans

theorem c10749 (m : Model) : m.v 26 ≤ m.v 34 → m.v 34 ≤ m.v 27 → ¬ m.v 26 ≤ m.v 27 → False := neg_trans

theorem c10765 (m : Model) : m.v 26 ≤ m.v 41 → m.v 41 ≤ m.v 10 → ¬ m.v 26 ≤ m.v 10 → False := neg_trans

theorem c10768 (m : Model) : m.v 26 ≤ m.v 41 → m.v 41 ≤ m.v 13 → ¬ m.v 26 ≤ m.v 13 → False := neg_trans

theorem c10769 (m : Model) : m.v 26 ≤ m.v 41 → m.v 41 ≤ m.v 17 → ¬ m.v 26 ≤ m.v 17 → False := neg_trans

theorem c10778 (m : Model) : m.v 26 ≤ m.v 41 → m.v 41 ≤ m.v 75 → ¬ m.v 26 ≤ m.v 75 → False := neg_trans

theorem c10782 (m : Model) : m.v 26 ≤ m.v 41 → m.v 41 ≤ m.v 124 → ¬ m.v 26 ≤ m.v 124 → False := neg_trans

theorem c10786 (m : Model) : m.v 26 ≤ m.v 41 → m.v 41 ≤ m.v 180 → ¬ m.v 26 ≤ m.v 180 → False := neg_trans

theorem c10791 (m : Model) : m.v 26 ≤ m.v 66 → m.v 66 ≤ m.v 10 → ¬ m.v 26 ≤ m.v 10 → False := neg_trans

theorem c10794 (m : Model) : m.v 26 ≤ m.v 66 → m.v 66 ≤ m.v 13 → ¬ m.v 26 ≤ m.v 13 → False := neg_trans

theorem c10795 (m : Model) : m.v 26 ≤ m.v 66 → m.v 66 ≤ m.v 17 → ¬ m.v 26 ≤ m.v 17 → False := neg_trans

theorem c10799 (m : Model) : m.v 26 ≤ m.v 66 → m.v 66 ≤ m.v 25 → ¬ m.v 26 ≤ m.v 25 → False := neg_trans

theorem c10800 (m : Model) : m.v 26 ≤ m.v 66 → m.v 66 ≤ m.v 27 → ¬ m.v 26 ≤ m.v 27 → False := neg_trans

theorem c10803 (m : Model) : m.v 26 ≤ m.v 66 → m.v 66 ≤ m.v 75 → ¬ m.v 26 ≤ m.v 75 → False := neg_trans

theorem c10805 (m : Model) : m.v 26 ≤ m.v 66 → m.v 66 ≤ m.v 82 → ¬ m.v 26 ≤ m.v 82 → False := neg_trans

theorem c10812 (m : Model) : m.v 26 ≤ m.v 66 → m.v 66 ≤ m.v 180 → ¬ m.v 26 ≤ m.v 180 → False := neg_trans

theorem c10816 (m : Model) : m.v 26 ≤ m.v 68 → m.v 68 ≤ m.v 10 → ¬ m.v 26 ≤ m.v 10 → False := neg_trans

theorem c10820 (m : Model) : m.v 26 ≤ m.v 68 → m.v 68 ≤ m.v 17 → ¬ m.v 26 ≤ m.v 17 → False := neg_trans

theorem c10824 (m : Model) : m.v 26 ≤ m.v 68 → m.v 68 ≤ m.v 33 → ¬ m.v 26 ≤ m.v 33 → False := neg_trans

theorem c10825 (m : Model) : m.v 26 ≤ m.v 68 → m.v 68 ≤ m.v 41 → ¬ m.v 26 ≤ m.v 41 → False := neg_trans

theorem c10826 (m : Model) : m.v 26 ≤ m.v 68 → m.v 68 ≤ m.v 66 → ¬ m.v 26 ≤ m.v 66 → False := neg_trans

theorem c10828 (m : Model) : m.v 26 ≤ m.v 68 → m.v 68 ≤ m.v 75 → ¬ m.v 26 ≤ m.v 75 → False := neg_trans

theorem c10829 (m : Model) : m.v 26 ≤ m.v 68 → m.v 68 ≤ m.v 76 → ¬ m.v 26 ≤ m.v 76 → False := neg_trans

theorem c10830 (m : Model) : m.v 26 ≤ m.v 68 → m.v 68 ≤ m.v 82 → ¬ m.v 26 ≤ m.v 82 → False := neg_trans

theorem c10831 (m : Model) : m.v 26 ≤ m.v 68 → m.v 68 ≤ m.v 90 → ¬ m.v 26 ≤ m.v 90 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
