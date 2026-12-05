import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c8803 (m : Model) : m.v 19 ≤ m.v 132 → m.v 132 ≤ m.v 139 → ¬ m.v 19 ≤ m.v 139 → False := neg_trans

theorem c8804 (m : Model) : m.v 19 ≤ m.v 132 → m.v 132 ≤ m.v 180 → ¬ m.v 19 ≤ m.v 180 → False := neg_trans

theorem c8831 (m : Model) : m.v 19 ≤ m.v 139 → m.v 139 ≤ m.v 188 → ¬ m.v 19 ≤ m.v 188 → False := neg_trans

theorem c8837 (m : Model) : m.v 19 ≤ m.v 180 → m.v 180 ≤ m.v 18 → ¬ m.v 19 ≤ m.v 18 → False := neg_trans

theorem c8840 (m : Model) : m.v 19 ≤ m.v 180 → m.v 180 ≤ m.v 27 → ¬ m.v 19 ≤ m.v 27 → False := neg_trans

theorem c8841 (m : Model) : m.v 19 ≤ m.v 180 → m.v 180 ≤ m.v 33 → ¬ m.v 19 ≤ m.v 33 → False := neg_trans

theorem c8842 (m : Model) : m.v 19 ≤ m.v 180 → m.v 180 ≤ m.v 34 → ¬ m.v 19 ≤ m.v 34 → False := neg_trans

theorem c8843 (m : Model) : m.v 19 ≤ m.v 180 → m.v 180 ≤ m.v 41 → ¬ m.v 19 ≤ m.v 41 → False := neg_trans

theorem c8845 (m : Model) : m.v 19 ≤ m.v 180 → m.v 180 ≤ m.v 67 → ¬ m.v 19 ≤ m.v 67 → False := neg_trans

theorem c8846 (m : Model) : m.v 19 ≤ m.v 180 → m.v 180 ≤ m.v 68 → ¬ m.v 19 ≤ m.v 68 → False := neg_trans

theorem c8849 (m : Model) : m.v 19 ≤ m.v 180 → m.v 180 ≤ m.v 90 → ¬ m.v 19 ≤ m.v 90 → False := neg_trans

theorem c8852 (m : Model) : m.v 19 ≤ m.v 180 → m.v 180 ≤ m.v 125 → ¬ m.v 19 ≤ m.v 125 → False := neg_trans

theorem c8854 (m : Model) : m.v 19 ≤ m.v 180 → m.v 180 ≤ m.v 132 → ¬ m.v 19 ≤ m.v 132 → False := neg_trans

theorem c8855 (m : Model) : m.v 19 ≤ m.v 180 → m.v 180 ≤ m.v 139 → ¬ m.v 19 ≤ m.v 139 → False := neg_trans

theorem c8869 (m : Model) : m.v 19 ≤ m.v 188 → m.v 188 ≤ m.v 66 → ¬ m.v 19 ≤ m.v 66 → False := neg_trans

theorem c8882 (m : Model) : m.v 19 ≤ m.v 188 → m.v 188 ≤ m.v 237 → ¬ m.v 19 ≤ m.v 237 → False := neg_trans

theorem c8895 (m : Model) : m.v 19 ≤ m.v 237 → m.v 237 ≤ m.v 68 → ¬ m.v 19 ≤ m.v 68 → False := neg_trans

theorem c8896 (m : Model) : m.v 19 ≤ m.v 237 → m.v 237 ≤ m.v 69 → ¬ m.v 19 ≤ m.v 69 → False := neg_trans

theorem c8919 (m : Model) : m.v 20 ≤ m.v 9 → m.v 9 ≤ m.v 34 → ¬ m.v 20 ≤ m.v 34 → False := neg_trans

theorem c8926 (m : Model) : m.v 20 ≤ m.v 9 → m.v 9 ≤ m.v 83 → ¬ m.v 20 ≤ m.v 83 → False := neg_trans

theorem c8932 (m : Model) : m.v 20 ≤ m.v 9 → m.v 9 ≤ m.v 132 → ¬ m.v 20 ≤ m.v 132 → False := neg_trans

theorem c8934 (m : Model) : m.v 20 ≤ m.v 10 → m.v 10 ≤ m.v 9 → ¬ m.v 20 ≤ m.v 9 → False := neg_trans

theorem c8937 (m : Model) : m.v 20 ≤ m.v 10 → m.v 10 ≤ m.v 13 → ¬ m.v 20 ≤ m.v 13 → False := neg_trans

theorem c8941 (m : Model) : m.v 20 ≤ m.v 10 → m.v 10 ≤ m.v 25 → ¬ m.v 20 ≤ m.v 25 → False := neg_trans

theorem c8944 (m : Model) : m.v 20 ≤ m.v 10 → m.v 10 ≤ m.v 33 → ¬ m.v 20 ≤ m.v 33 → False := neg_trans

theorem c8945 (m : Model) : m.v 20 ≤ m.v 10 → m.v 10 ≤ m.v 34 → ¬ m.v 20 ≤ m.v 34 → False := neg_trans

theorem c8946 (m : Model) : m.v 20 ≤ m.v 10 → m.v 10 ≤ m.v 41 → ¬ m.v 20 ≤ m.v 41 → False := neg_trans

theorem c8950 (m : Model) : m.v 20 ≤ m.v 10 → m.v 10 ≤ m.v 69 → ¬ m.v 20 ≤ m.v 69 → False := neg_trans

theorem c8952 (m : Model) : m.v 20 ≤ m.v 10 → m.v 10 ≤ m.v 83 → ¬ m.v 20 ≤ m.v 83 → False := neg_trans

theorem c8962 (m : Model) : m.v 20 ≤ m.v 11 → m.v 11 ≤ m.v 13 → ¬ m.v 20 ≤ m.v 13 → False := neg_trans

theorem c8965 (m : Model) : m.v 20 ≤ m.v 11 → m.v 11 ≤ m.v 19 → ¬ m.v 20 ≤ m.v 19 → False := neg_trans

theorem c8971 (m : Model) : m.v 20 ≤ m.v 11 → m.v 11 ≤ m.v 41 → ¬ m.v 20 ≤ m.v 41 → False := neg_trans

theorem c8981 (m : Model) : m.v 20 ≤ m.v 11 → m.v 11 ≤ m.v 132 → ¬ m.v 20 ≤ m.v 132 → False := neg_trans

theorem c8987 (m : Model) : m.v 20 ≤ m.v 12 → m.v 12 ≤ m.v 13 → ¬ m.v 20 ≤ m.v 13 → False := neg_trans

theorem c8989 (m : Model) : m.v 20 ≤ m.v 12 → m.v 12 ≤ m.v 18 → ¬ m.v 20 ≤ m.v 18 → False := neg_trans

theorem c8993 (m : Model) : m.v 20 ≤ m.v 12 → m.v 12 ≤ m.v 27 → ¬ m.v 20 ≤ m.v 27 → False := neg_trans

theorem c9002 (m : Model) : m.v 20 ≤ m.v 12 → m.v 12 ≤ m.v 83 → ¬ m.v 20 ≤ m.v 83 → False := neg_trans

theorem c9012 (m : Model) : m.v 20 ≤ m.v 13 → m.v 13 ≤ m.v 12 → ¬ m.v 20 ≤ m.v 12 → False := neg_trans

theorem c9013 (m : Model) : m.v 20 ≤ m.v 13 → m.v 13 ≤ m.v 17 → ¬ m.v 20 ≤ m.v 17 → False := neg_trans

theorem c9015 (m : Model) : m.v 20 ≤ m.v 13 → m.v 13 ≤ m.v 19 → ¬ m.v 20 ≤ m.v 19 → False := neg_trans

theorem c9016 (m : Model) : m.v 20 ≤ m.v 13 → m.v 13 ≤ m.v 25 → ¬ m.v 20 ≤ m.v 25 → False := neg_trans

theorem c9017 (m : Model) : m.v 20 ≤ m.v 13 → m.v 13 ≤ m.v 26 → ¬ m.v 20 ≤ m.v 26 → False := neg_trans

theorem c9024 (m : Model) : m.v 20 ≤ m.v 13 → m.v 13 ≤ m.v 68 → ¬ m.v 20 ≤ m.v 68 → False := neg_trans

theorem c9030 (m : Model) : m.v 20 ≤ m.v 13 → m.v 13 ≤ m.v 132 → ¬ m.v 20 ≤ m.v 132 → False := neg_trans

theorem c9031 (m : Model) : m.v 20 ≤ m.v 13 → m.v 13 ≤ m.v 139 → ¬ m.v 20 ≤ m.v 139 → False := neg_trans

theorem c9032 (m : Model) : m.v 20 ≤ m.v 13 → m.v 13 ≤ m.v 181 → ¬ m.v 20 ≤ m.v 181 → False := neg_trans

theorem c9034 (m : Model) : m.v 20 ≤ m.v 13 → m.v 13 ≤ m.v 237 → ¬ m.v 20 ≤ m.v 237 → False := neg_trans

theorem c9035 (m : Model) : m.v 20 ≤ m.v 17 → m.v 17 ≤ m.v 9 → ¬ m.v 20 ≤ m.v 9 → False := neg_trans

theorem c9036 (m : Model) : m.v 20 ≤ m.v 17 → m.v 17 ≤ m.v 10 → ¬ m.v 20 ≤ m.v 10 → False := neg_trans

theorem c9038 (m : Model) : m.v 20 ≤ m.v 17 → m.v 17 ≤ m.v 12 → ¬ m.v 20 ≤ m.v 12 → False := neg_trans

theorem c9045 (m : Model) : m.v 20 ≤ m.v 17 → m.v 17 ≤ m.v 33 → ¬ m.v 20 ≤ m.v 33 → False := neg_trans

theorem c9046 (m : Model) : m.v 20 ≤ m.v 17 → m.v 17 ≤ m.v 34 → ¬ m.v 20 ≤ m.v 34 → False := neg_trans

theorem c9047 (m : Model) : m.v 20 ≤ m.v 17 → m.v 17 ≤ m.v 41 → ¬ m.v 20 ≤ m.v 41 → False := neg_trans

theorem c9051 (m : Model) : m.v 20 ≤ m.v 17 → m.v 17 ≤ m.v 69 → ¬ m.v 20 ≤ m.v 69 → False := neg_trans

theorem c9057 (m : Model) : m.v 20 ≤ m.v 17 → m.v 17 ≤ m.v 132 → ¬ m.v 20 ≤ m.v 132 → False := neg_trans

theorem c9058 (m : Model) : m.v 20 ≤ m.v 17 → m.v 17 ≤ m.v 139 → ¬ m.v 20 ≤ m.v 139 → False := neg_trans

theorem c9059 (m : Model) : m.v 20 ≤ m.v 17 → m.v 17 ≤ m.v 181 → ¬ m.v 20 ≤ m.v 181 → False := neg_trans

theorem c9069 (m : Model) : m.v 20 ≤ m.v 18 → m.v 18 ≤ m.v 26 → ¬ m.v 20 ≤ m.v 26 → False := neg_trans

theorem c9070 (m : Model) : m.v 20 ≤ m.v 18 → m.v 18 ≤ m.v 27 → ¬ m.v 20 ≤ m.v 27 → False := neg_trans

theorem c9073 (m : Model) : m.v 20 ≤ m.v 18 → m.v 18 ≤ m.v 41 → ¬ m.v 20 ≤ m.v 41 → False := neg_trans

theorem c9074 (m : Model) : m.v 20 ≤ m.v 18 → m.v 18 ≤ m.v 66 → ¬ m.v 20 ≤ m.v 66 → False := neg_trans

theorem c9076 (m : Model) : m.v 20 ≤ m.v 18 → m.v 18 ≤ m.v 68 → ¬ m.v 20 ≤ m.v 68 → False := neg_trans

theorem c9077 (m : Model) : m.v 20 ≤ m.v 18 → m.v 18 ≤ m.v 69 → ¬ m.v 20 ≤ m.v 69 → False := neg_trans

theorem c9084 (m : Model) : m.v 20 ≤ m.v 18 → m.v 18 ≤ m.v 139 → ¬ m.v 20 ≤ m.v 139 → False := neg_trans

theorem c9085 (m : Model) : m.v 20 ≤ m.v 18 → m.v 18 ≤ m.v 181 → ¬ m.v 20 ≤ m.v 181 → False := neg_trans

theorem c9088 (m : Model) : m.v 20 ≤ m.v 19 → m.v 19 ≤ m.v 10 → ¬ m.v 20 ≤ m.v 10 → False := neg_trans

theorem c9089 (m : Model) : m.v 20 ≤ m.v 19 → m.v 19 ≤ m.v 11 → ¬ m.v 20 ≤ m.v 11 → False := neg_trans

theorem c9090 (m : Model) : m.v 20 ≤ m.v 19 → m.v 19 ≤ m.v 12 → ¬ m.v 20 ≤ m.v 12 → False := neg_trans

theorem c9092 (m : Model) : m.v 20 ≤ m.v 19 → m.v 19 ≤ m.v 17 → ¬ m.v 20 ≤ m.v 17 → False := neg_trans

theorem c9093 (m : Model) : m.v 20 ≤ m.v 19 → m.v 19 ≤ m.v 18 → ¬ m.v 20 ≤ m.v 18 → False := neg_trans

theorem c9094 (m : Model) : m.v 20 ≤ m.v 19 → m.v 19 ≤ m.v 25 → ¬ m.v 20 ≤ m.v 25 → False := neg_trans

theorem c9096 (m : Model) : m.v 20 ≤ m.v 19 → m.v 19 ≤ m.v 27 → ¬ m.v 20 ≤ m.v 27 → False := neg_trans

theorem c9098 (m : Model) : m.v 20 ≤ m.v 19 → m.v 19 ≤ m.v 34 → ¬ m.v 20 ≤ m.v 34 → False := neg_trans

theorem c9103 (m : Model) : m.v 20 ≤ m.v 19 → m.v 19 ≤ m.v 69 → ¬ m.v 20 ≤ m.v 69 → False := neg_trans

theorem c9105 (m : Model) : m.v 20 ≤ m.v 19 → m.v 19 ≤ m.v 123 → ¬ m.v 20 ≤ m.v 123 → False := neg_trans

theorem c9107 (m : Model) : m.v 20 ≤ m.v 19 → m.v 19 ≤ m.v 125 → ¬ m.v 20 ≤ m.v 125 → False := neg_trans

theorem c9109 (m : Model) : m.v 20 ≤ m.v 19 → m.v 19 ≤ m.v 132 → ¬ m.v 20 ≤ m.v 132 → False := neg_trans

theorem c9111 (m : Model) : m.v 20 ≤ m.v 19 → m.v 19 ≤ m.v 188 → ¬ m.v 20 ≤ m.v 188 → False := neg_trans

theorem c9113 (m : Model) : m.v 20 ≤ m.v 25 → m.v 25 ≤ m.v 9 → ¬ m.v 20 ≤ m.v 9 → False := neg_trans

theorem c9118 (m : Model) : m.v 20 ≤ m.v 25 → m.v 25 ≤ m.v 17 → ¬ m.v 20 ≤ m.v 17 → False := neg_trans

theorem c9119 (m : Model) : m.v 20 ≤ m.v 25 → m.v 25 ≤ m.v 18 → ¬ m.v 20 ≤ m.v 18 → False := neg_trans

theorem c9120 (m : Model) : m.v 20 ≤ m.v 25 → m.v 25 ≤ m.v 19 → ¬ m.v 20 ≤ m.v 19 → False := neg_trans

theorem c9121 (m : Model) : m.v 20 ≤ m.v 25 → m.v 25 ≤ m.v 26 → ¬ m.v 20 ≤ m.v 26 → False := neg_trans

theorem c9122 (m : Model) : m.v 20 ≤ m.v 25 → m.v 25 ≤ m.v 27 → ¬ m.v 20 ≤ m.v 27 → False := neg_trans

theorem c9123 (m : Model) : m.v 20 ≤ m.v 25 → m.v 25 ≤ m.v 33 → ¬ m.v 20 ≤ m.v 33 → False := neg_trans

theorem c9128 (m : Model) : m.v 20 ≤ m.v 25 → m.v 25 ≤ m.v 76 → ¬ m.v 20 ≤ m.v 76 → False := neg_trans

theorem c9129 (m : Model) : m.v 20 ≤ m.v 25 → m.v 25 ≤ m.v 83 → ¬ m.v 20 ≤ m.v 83 → False := neg_trans

theorem c9130 (m : Model) : m.v 20 ≤ m.v 25 → m.v 25 ≤ m.v 123 → ¬ m.v 20 ≤ m.v 123 → False := neg_trans

theorem c9131 (m : Model) : m.v 20 ≤ m.v 25 → m.v 25 ≤ m.v 124 → ¬ m.v 20 ≤ m.v 124 → False := neg_trans

theorem c9132 (m : Model) : m.v 20 ≤ m.v 25 → m.v 25 ≤ m.v 125 → ¬ m.v 20 ≤ m.v 125 → False := neg_trans

theorem c9134 (m : Model) : m.v 20 ≤ m.v 25 → m.v 25 ≤ m.v 132 → ¬ m.v 20 ≤ m.v 132 → False := neg_trans

theorem c9138 (m : Model) : m.v 20 ≤ m.v 26 → m.v 26 ≤ m.v 9 → ¬ m.v 20 ≤ m.v 9 → False := neg_trans

theorem c9139 (m : Model) : m.v 20 ≤ m.v 26 → m.v 26 ≤ m.v 10 → ¬ m.v 20 ≤ m.v 10 → False := neg_trans

theorem c9142 (m : Model) : m.v 20 ≤ m.v 26 → m.v 26 ≤ m.v 13 → ¬ m.v 20 ≤ m.v 13 → False := neg_trans

theorem c9143 (m : Model) : m.v 20 ≤ m.v 26 → m.v 26 ≤ m.v 17 → ¬ m.v 20 ≤ m.v 17 → False := neg_trans

theorem c9144 (m : Model) : m.v 20 ≤ m.v 26 → m.v 26 ≤ m.v 18 → ¬ m.v 20 ≤ m.v 18 → False := neg_trans

theorem c9145 (m : Model) : m.v 20 ≤ m.v 26 → m.v 26 ≤ m.v 19 → ¬ m.v 20 ≤ m.v 19 → False := neg_trans

theorem c9155 (m : Model) : m.v 20 ≤ m.v 26 → m.v 26 ≤ m.v 123 → ¬ m.v 20 ≤ m.v 123 → False := neg_trans

theorem c9156 (m : Model) : m.v 20 ≤ m.v 26 → m.v 26 ≤ m.v 124 → ¬ m.v 20 ≤ m.v 124 → False := neg_trans

theorem c9159 (m : Model) : m.v 20 ≤ m.v 26 → m.v 26 ≤ m.v 139 → ¬ m.v 20 ≤ m.v 139 → False := neg_trans

theorem c9163 (m : Model) : m.v 20 ≤ m.v 27 → m.v 27 ≤ m.v 9 → ¬ m.v 20 ≤ m.v 9 → False := neg_trans

theorem c9169 (m : Model) : m.v 20 ≤ m.v 27 → m.v 27 ≤ m.v 18 → ¬ m.v 20 ≤ m.v 18 → False := neg_trans

theorem c9173 (m : Model) : m.v 20 ≤ m.v 27 → m.v 27 ≤ m.v 33 → ¬ m.v 20 ≤ m.v 33 → False := neg_trans

theorem c9175 (m : Model) : m.v 20 ≤ m.v 27 → m.v 27 ≤ m.v 41 → ¬ m.v 20 ≤ m.v 41 → False := neg_trans

theorem c9181 (m : Model) : m.v 20 ≤ m.v 27 → m.v 27 ≤ m.v 123 → ¬ m.v 20 ≤ m.v 123 → False := neg_trans

theorem c9182 (m : Model) : m.v 20 ≤ m.v 27 → m.v 27 ≤ m.v 124 → ¬ m.v 20 ≤ m.v 124 → False := neg_trans

theorem c9189 (m : Model) : m.v 20 ≤ m.v 33 → m.v 33 ≤ m.v 9 → ¬ m.v 20 ≤ m.v 9 → False := neg_trans

theorem c9196 (m : Model) : m.v 20 ≤ m.v 33 → m.v 33 ≤ m.v 19 → ¬ m.v 20 ≤ m.v 19 → False := neg_trans

theorem c9199 (m : Model) : m.v 20 ≤ m.v 33 → m.v 33 ≤ m.v 27 → ¬ m.v 20 ≤ m.v 27 → False := neg_trans

theorem c9201 (m : Model) : m.v 20 ≤ m.v 33 → m.v 33 ≤ m.v 41 → ¬ m.v 20 ≤ m.v 41 → False := neg_trans

theorem c9206 (m : Model) : m.v 20 ≤ m.v 33 → m.v 33 ≤ m.v 123 → ¬ m.v 20 ≤ m.v 123 → False := neg_trans

theorem c9207 (m : Model) : m.v 20 ≤ m.v 33 → m.v 33 ≤ m.v 124 → ¬ m.v 20 ≤ m.v 124 → False := neg_trans

theorem c9214 (m : Model) : m.v 20 ≤ m.v 34 → m.v 34 ≤ m.v 9 → ¬ m.v 20 ≤ m.v 9 → False := neg_trans

theorem c9219 (m : Model) : m.v 20 ≤ m.v 34 → m.v 34 ≤ m.v 17 → ¬ m.v 20 ≤ m.v 17 → False := neg_trans

theorem c9221 (m : Model) : m.v 20 ≤ m.v 34 → m.v 34 ≤ m.v 19 → ¬ m.v 20 ≤ m.v 19 → False := neg_trans

theorem c9226 (m : Model) : m.v 20 ≤ m.v 34 → m.v 34 ≤ m.v 41 → ¬ m.v 20 ≤ m.v 41 → False := neg_trans

theorem c9227 (m : Model) : m.v 20 ≤ m.v 34 → m.v 34 ≤ m.v 67 → ¬ m.v 20 ≤ m.v 67 → False := neg_trans

theorem c9228 (m : Model) : m.v 20 ≤ m.v 34 → m.v 34 ≤ m.v 69 → ¬ m.v 20 ≤ m.v 69 → False := neg_trans

theorem c9230 (m : Model) : m.v 20 ≤ m.v 34 → m.v 34 ≤ m.v 83 → ¬ m.v 20 ≤ m.v 83 → False := neg_trans

theorem c9231 (m : Model) : m.v 20 ≤ m.v 34 → m.v 34 ≤ m.v 90 → ¬ m.v 20 ≤ m.v 90 → False := neg_trans

theorem c9232 (m : Model) : m.v 20 ≤ m.v 34 → m.v 34 ≤ m.v 123 → ¬ m.v 20 ≤ m.v 123 → False := neg_trans

theorem c9234 (m : Model) : m.v 20 ≤ m.v 34 → m.v 34 ≤ m.v 131 → ¬ m.v 20 ≤ m.v 131 → False := neg_trans

theorem c9237 (m : Model) : m.v 20 ≤ m.v 34 → m.v 34 ≤ m.v 181 → ¬ m.v 20 ≤ m.v 181 → False := neg_trans

theorem c9240 (m : Model) : m.v 20 ≤ m.v 41 → m.v 41 ≤ m.v 9 → ¬ m.v 20 ≤ m.v 9 → False := neg_trans

theorem c9248 (m : Model) : m.v 20 ≤ m.v 41 → m.v 41 ≤ m.v 25 → ¬ m.v 20 ≤ m.v 25 → False := neg_trans

theorem c9254 (m : Model) : m.v 20 ≤ m.v 41 → m.v 41 ≤ m.v 69 → ¬ m.v 20 ≤ m.v 69 → False := neg_trans

theorem c9257 (m : Model) : m.v 20 ≤ m.v 41 → m.v 41 ≤ m.v 90 → ¬ m.v 20 ≤ m.v 90 → False := neg_trans

theorem c9258 (m : Model) : m.v 20 ≤ m.v 41 → m.v 41 ≤ m.v 124 → ¬ m.v 20 ≤ m.v 124 → False := neg_trans

theorem c9259 (m : Model) : m.v 20 ≤ m.v 41 → m.v 41 ≤ m.v 125 → ¬ m.v 20 ≤ m.v 125 → False := neg_trans

theorem c9264 (m : Model) : m.v 20 ≤ m.v 41 → m.v 41 ≤ m.v 188 → ¬ m.v 20 ≤ m.v 188 → False := neg_trans

theorem c9268 (m : Model) : m.v 20 ≤ m.v 66 → m.v 66 ≤ m.v 11 → ¬ m.v 20 ≤ m.v 11 → False := neg_trans

theorem c9269 (m : Model) : m.v 20 ≤ m.v 66 → m.v 66 ≤ m.v 12 → ¬ m.v 20 ≤ m.v 12 → False := neg_trans

theorem c9271 (m : Model) : m.v 20 ≤ m.v 66 → m.v 66 ≤ m.v 17 → ¬ m.v 20 ≤ m.v 17 → False := neg_trans

theorem c9272 (m : Model) : m.v 20 ≤ m.v 66 → m.v 66 ≤ m.v 18 → ¬ m.v 20 ≤ m.v 18 → False := neg_trans

theorem c9273 (m : Model) : m.v 20 ≤ m.v 66 → m.v 66 ≤ m.v 19 → ¬ m.v 20 ≤ m.v 19 → False := neg_trans

theorem c9274 (m : Model) : m.v 20 ≤ m.v 66 → m.v 66 ≤ m.v 25 → ¬ m.v 20 ≤ m.v 25 → False := neg_trans

theorem c9275 (m : Model) : m.v 20 ≤ m.v 66 → m.v 66 ≤ m.v 26 → ¬ m.v 20 ≤ m.v 26 → False := neg_trans

theorem c9276 (m : Model) : m.v 20 ≤ m.v 66 → m.v 66 ≤ m.v 27 → ¬ m.v 20 ≤ m.v 27 → False := neg_trans

theorem c9281 (m : Model) : m.v 20 ≤ m.v 66 → m.v 66 ≤ m.v 83 → ¬ m.v 20 ≤ m.v 83 → False := neg_trans

theorem c9282 (m : Model) : m.v 20 ≤ m.v 66 → m.v 66 ≤ m.v 90 → ¬ m.v 20 ≤ m.v 90 → False := neg_trans

theorem c9298 (m : Model) : m.v 20 ≤ m.v 67 → m.v 67 ≤ m.v 19 → ¬ m.v 20 ≤ m.v 19 → False := neg_trans

theorem c9300 (m : Model) : m.v 20 ≤ m.v 67 → m.v 67 ≤ m.v 33 → ¬ m.v 20 ≤ m.v 33 → False := neg_trans

theorem c9301 (m : Model) : m.v 20 ≤ m.v 67 → m.v 67 ≤ m.v 34 → ¬ m.v 20 ≤ m.v 34 → False := neg_trans

theorem c9302 (m : Model) : m.v 20 ≤ m.v 67 → m.v 67 ≤ m.v 66 → ¬ m.v 20 ≤ m.v 66 → False := neg_trans

theorem c9307 (m : Model) : m.v 20 ≤ m.v 67 → m.v 67 ≤ m.v 90 → ¬ m.v 20 ≤ m.v 90 → False := neg_trans

theorem c9313 (m : Model) : m.v 20 ≤ m.v 67 → m.v 67 ≤ m.v 139 → ¬ m.v 20 ≤ m.v 139 → False := neg_trans

theorem c9323 (m : Model) : m.v 20 ≤ m.v 68 → m.v 68 ≤ m.v 19 → ¬ m.v 20 ≤ m.v 19 → False := neg_trans

theorem c9324 (m : Model) : m.v 20 ≤ m.v 68 → m.v 68 ≤ m.v 26 → ¬ m.v 20 ≤ m.v 26 → False := neg_trans

theorem c9329 (m : Model) : m.v 20 ≤ m.v 68 → m.v 68 ≤ m.v 69 → ¬ m.v 20 ≤ m.v 69 → False := neg_trans

theorem c9338 (m : Model) : m.v 20 ≤ m.v 68 → m.v 68 ≤ m.v 139 → ¬ m.v 20 ≤ m.v 139 → False := neg_trans

theorem c9347 (m : Model) : m.v 20 ≤ m.v 69 → m.v 69 ≤ m.v 18 → ¬ m.v 20 ≤ m.v 18 → False := neg_trans

theorem c9375 (m : Model) : m.v 20 ≤ m.v 76 → m.v 76 ≤ m.v 27 → ¬ m.v 20 ≤ m.v 27 → False := neg_trans

theorem c9388 (m : Model) : m.v 20 ≤ m.v 76 → m.v 76 ≤ m.v 139 → ¬ m.v 20 ≤ m.v 139 → False := neg_trans

theorem c9399 (m : Model) : m.v 20 ≤ m.v 83 → m.v 83 ≤ m.v 27 → ¬ m.v 20 ≤ m.v 27 → False := neg_trans

theorem c9400 (m : Model) : m.v 20 ≤ m.v 83 → m.v 83 ≤ m.v 33 → ¬ m.v 20 ≤ m.v 33 → False := neg_trans

theorem c9401 (m : Model) : m.v 20 ≤ m.v 83 → m.v 83 ≤ m.v 34 → ¬ m.v 20 ≤ m.v 34 → False := neg_trans

theorem c9403 (m : Model) : m.v 20 ≤ m.v 83 → m.v 83 ≤ m.v 66 → ¬ m.v 20 ≤ m.v 66 → False := neg_trans

theorem c9405 (m : Model) : m.v 20 ≤ m.v 83 → m.v 83 ≤ m.v 68 → ¬ m.v 20 ≤ m.v 68 → False := neg_trans

theorem c9408 (m : Model) : m.v 20 ≤ m.v 83 → m.v 83 ≤ m.v 90 → ¬ m.v 20 ≤ m.v 90 → False := neg_trans

theorem c9410 (m : Model) : m.v 20 ≤ m.v 83 → m.v 83 ≤ m.v 125 → ¬ m.v 20 ≤ m.v 125 → False := neg_trans

theorem c9411 (m : Model) : m.v 20 ≤ m.v 83 → m.v 83 ≤ m.v 131 → ¬ m.v 20 ≤ m.v 131 → False := neg_trans

theorem c9412 (m : Model) : m.v 20 ≤ m.v 83 → m.v 83 ≤ m.v 132 → ¬ m.v 20 ≤ m.v 132 → False := neg_trans

theorem c9413 (m : Model) : m.v 20 ≤ m.v 83 → m.v 83 ≤ m.v 139 → ¬ m.v 20 ≤ m.v 139 → False := neg_trans

theorem c9426 (m : Model) : m.v 20 ≤ m.v 90 → m.v 90 ≤ m.v 34 → ¬ m.v 20 ≤ m.v 34 → False := neg_trans

theorem c9427 (m : Model) : m.v 20 ≤ m.v 90 → m.v 90 ≤ m.v 41 → ¬ m.v 20 ≤ m.v 41 → False := neg_trans

theorem c9428 (m : Model) : m.v 20 ≤ m.v 90 → m.v 90 ≤ m.v 66 → ¬ m.v 20 ≤ m.v 66 → False := neg_trans

theorem c9429 (m : Model) : m.v 20 ≤ m.v 90 → m.v 90 ≤ m.v 67 → ¬ m.v 20 ≤ m.v 67 → False := neg_trans

theorem c9437 (m : Model) : m.v 20 ≤ m.v 90 → m.v 90 ≤ m.v 132 → ¬ m.v 20 ≤ m.v 132 → False := neg_trans

theorem c9438 (m : Model) : m.v 20 ≤ m.v 90 → m.v 90 ≤ m.v 139 → ¬ m.v 20 ≤ m.v 139 → False := neg_trans

theorem c9442 (m : Model) : m.v 20 ≤ m.v 123 → m.v 123 ≤ m.v 9 → ¬ m.v 20 ≤ m.v 9 → False := neg_trans

theorem c9444 (m : Model) : m.v 20 ≤ m.v 123 → m.v 123 ≤ m.v 11 → ¬ m.v 20 ≤ m.v 11 → False := neg_trans

theorem c9446 (m : Model) : m.v 20 ≤ m.v 123 → m.v 123 ≤ m.v 18 → ¬ m.v 20 ≤ m.v 18 → False := neg_trans

theorem c9447 (m : Model) : m.v 20 ≤ m.v 123 → m.v 123 ≤ m.v 19 → ¬ m.v 20 ≤ m.v 19 → False := neg_trans

theorem c9448 (m : Model) : m.v 20 ≤ m.v 123 → m.v 123 ≤ m.v 25 → ¬ m.v 20 ≤ m.v 25 → False := neg_trans

theorem c9449 (m : Model) : m.v 20 ≤ m.v 123 → m.v 123 ≤ m.v 26 → ¬ m.v 20 ≤ m.v 26 → False := neg_trans

theorem c9450 (m : Model) : m.v 20 ≤ m.v 123 → m.v 123 ≤ m.v 27 → ¬ m.v 20 ≤ m.v 27 → False := neg_trans

theorem c9451 (m : Model) : m.v 20 ≤ m.v 123 → m.v 123 ≤ m.v 33 → ¬ m.v 20 ≤ m.v 33 → False := neg_trans

theorem c9454 (m : Model) : m.v 20 ≤ m.v 123 → m.v 123 ≤ m.v 67 → ¬ m.v 20 ≤ m.v 67 → False := neg_trans

theorem c9455 (m : Model) : m.v 20 ≤ m.v 123 → m.v 123 ≤ m.v 68 → ¬ m.v 20 ≤ m.v 68 → False := neg_trans

theorem c9456 (m : Model) : m.v 20 ≤ m.v 123 → m.v 123 ≤ m.v 69 → ¬ m.v 20 ≤ m.v 69 → False := neg_trans

theorem c9459 (m : Model) : m.v 20 ≤ m.v 123 → m.v 123 ≤ m.v 124 → ¬ m.v 20 ≤ m.v 124 → False := neg_trans

theorem c9460 (m : Model) : m.v 20 ≤ m.v 123 → m.v 123 ≤ m.v 125 → ¬ m.v 20 ≤ m.v 125 → False := neg_trans

theorem c9472 (m : Model) : m.v 20 ≤ m.v 124 → m.v 124 ≤ m.v 19 → ¬ m.v 20 ≤ m.v 19 → False := neg_trans

theorem c9474 (m : Model) : m.v 20 ≤ m.v 124 → m.v 124 ≤ m.v 26 → ¬ m.v 20 ≤ m.v 26 → False := neg_trans

theorem c9477 (m : Model) : m.v 20 ≤ m.v 124 → m.v 124 ≤ m.v 41 → ¬ m.v 20 ≤ m.v 41 → False := neg_trans

theorem c9480 (m : Model) : m.v 20 ≤ m.v 124 → m.v 124 ≤ m.v 68 → ¬ m.v 20 ≤ m.v 68 → False := neg_trans

theorem c9481 (m : Model) : m.v 20 ≤ m.v 124 → m.v 124 ≤ m.v 69 → ¬ m.v 20 ≤ m.v 69 → False := neg_trans

theorem c9485 (m : Model) : m.v 20 ≤ m.v 124 → m.v 124 ≤ m.v 125 → ¬ m.v 20 ≤ m.v 125 → False := neg_trans

theorem c9486 (m : Model) : m.v 20 ≤ m.v 124 → m.v 124 ≤ m.v 131 → ¬ m.v 20 ≤ m.v 131 → False := neg_trans

theorem c9523 (m : Model) : m.v 20 ≤ m.v 131 → m.v 131 ≤ m.v 19 → ¬ m.v 20 ≤ m.v 19 → False := neg_trans

theorem c9526 (m : Model) : m.v 20 ≤ m.v 131 → m.v 131 ≤ m.v 33 → ¬ m.v 20 ≤ m.v 33 → False := neg_trans

theorem c9527 (m : Model) : m.v 20 ≤ m.v 131 → m.v 131 ≤ m.v 34 → ¬ m.v 20 ≤ m.v 34 → False := neg_trans

theorem c9528 (m : Model) : m.v 20 ≤ m.v 131 → m.v 131 ≤ m.v 41 → ¬ m.v 20 ≤ m.v 41 → False := neg_trans

theorem c9529 (m : Model) : m.v 20 ≤ m.v 131 → m.v 131 ≤ m.v 66 → ¬ m.v 20 ≤ m.v 66 → False := neg_trans

theorem c9531 (m : Model) : m.v 20 ≤ m.v 131 → m.v 131 ≤ m.v 68 → ¬ m.v 20 ≤ m.v 68 → False := neg_trans

theorem c9532 (m : Model) : m.v 20 ≤ m.v 131 → m.v 131 ≤ m.v 69 → ¬ m.v 20 ≤ m.v 69 → False := neg_trans

theorem c9533 (m : Model) : m.v 20 ≤ m.v 131 → m.v 131 ≤ m.v 83 → ¬ m.v 20 ≤ m.v 83 → False := neg_trans

theorem c9548 (m : Model) : m.v 20 ≤ m.v 132 → m.v 132 ≤ m.v 19 → ¬ m.v 20 ≤ m.v 19 → False := neg_trans

theorem c9567 (m : Model) : m.v 20 ≤ m.v 132 → m.v 132 ≤ m.v 188 → ¬ m.v 20 ≤ m.v 188 → False := neg_trans

theorem c9568 (m : Model) : m.v 20 ≤ m.v 132 → m.v 132 ≤ m.v 237 → ¬ m.v 20 ≤ m.v 237 → False := neg_trans

theorem c9593 (m : Model) : m.v 20 ≤ m.v 139 → m.v 139 ≤ m.v 188 → ¬ m.v 20 ≤ m.v 188 → False := neg_trans

theorem c9594 (m : Model) : m.v 20 ≤ m.v 139 → m.v 139 ≤ m.v 237 → ¬ m.v 20 ≤ m.v 237 → False := neg_trans

theorem c9599 (m : Model) : m.v 20 ≤ m.v 181 → m.v 181 ≤ m.v 18 → ¬ m.v 20 ≤ m.v 18 → False := neg_trans

theorem c9605 (m : Model) : m.v 20 ≤ m.v 181 → m.v 181 ≤ m.v 41 → ¬ m.v 20 ≤ m.v 41 → False := neg_trans

theorem c9606 (m : Model) : m.v 20 ≤ m.v 181 → m.v 181 ≤ m.v 66 → ¬ m.v 20 ≤ m.v 66 → False := neg_trans

theorem c9607 (m : Model) : m.v 20 ≤ m.v 181 → m.v 181 ≤ m.v 67 → ¬ m.v 20 ≤ m.v 67 → False := neg_trans

theorem c9611 (m : Model) : m.v 20 ≤ m.v 181 → m.v 181 ≤ m.v 90 → ¬ m.v 20 ≤ m.v 90 → False := neg_trans

theorem c9617 (m : Model) : m.v 20 ≤ m.v 181 → m.v 181 ≤ m.v 139 → ¬ m.v 20 ≤ m.v 139 → False := neg_trans

theorem c9618 (m : Model) : m.v 20 ≤ m.v 181 → m.v 181 ≤ m.v 188 → ¬ m.v 20 ≤ m.v 188 → False := neg_trans

theorem c9619 (m : Model) : m.v 20 ≤ m.v 181 → m.v 181 ≤ m.v 237 → ¬ m.v 20 ≤ m.v 237 → False := neg_trans

theorem c9624 (m : Model) : m.v 20 ≤ m.v 188 → m.v 188 ≤ m.v 19 → ¬ m.v 20 ≤ m.v 19 → False := neg_trans

theorem c9625 (m : Model) : m.v 20 ≤ m.v 188 → m.v 188 ≤ m.v 25 → ¬ m.v 20 ≤ m.v 25 → False := neg_trans

theorem c9628 (m : Model) : m.v 20 ≤ m.v 188 → m.v 188 ≤ m.v 33 → ¬ m.v 20 ≤ m.v 33 → False := neg_trans

theorem c9629 (m : Model) : m.v 20 ≤ m.v 188 → m.v 188 ≤ m.v 34 → ¬ m.v 20 ≤ m.v 34 → False := neg_trans

theorem c9632 (m : Model) : m.v 20 ≤ m.v 188 → m.v 188 ≤ m.v 68 → ¬ m.v 20 ≤ m.v 68 → False := neg_trans

theorem c9637 (m : Model) : m.v 20 ≤ m.v 188 → m.v 188 ≤ m.v 123 → ¬ m.v 20 ≤ m.v 123 → False := neg_trans

theorem c9640 (m : Model) : m.v 20 ≤ m.v 188 → m.v 188 ≤ m.v 131 → ¬ m.v 20 ≤ m.v 131 → False := neg_trans

theorem c9649 (m : Model) : m.v 20 ≤ m.v 237 → m.v 237 ≤ m.v 19 → ¬ m.v 20 ≤ m.v 19 → False := neg_trans

theorem c9650 (m : Model) : m.v 20 ≤ m.v 237 → m.v 237 ≤ m.v 25 → ¬ m.v 20 ≤ m.v 25 → False := neg_trans

theorem c9652 (m : Model) : m.v 20 ≤ m.v 237 → m.v 237 ≤ m.v 27 → ¬ m.v 20 ≤ m.v 27 → False := neg_trans

theorem c9662 (m : Model) : m.v 20 ≤ m.v 237 → m.v 237 ≤ m.v 123 → ¬ m.v 20 ≤ m.v 123 → False := neg_trans

theorem c9690 (m : Model) : m.v 25 ≤ m.v 9 → m.v 9 ≤ m.v 123 → ¬ m.v 25 ≤ m.v 123 → False := neg_trans

theorem c9714 (m : Model) : m.v 25 ≤ m.v 10 → m.v 10 ≤ m.v 83 → ¬ m.v 25 ≤ m.v 83 → False := neg_trans

theorem c9715 (m : Model) : m.v 25 ≤ m.v 10 → m.v 10 ≤ m.v 123 → ¬ m.v 25 ≤ m.v 123 → False := neg_trans

theorem c9729 (m : Model) : m.v 25 ≤ m.v 11 → m.v 11 ≤ m.v 26 → ¬ m.v 25 ≤ m.v 26 → False := neg_trans

theorem c9741 (m : Model) : m.v 25 ≤ m.v 11 → m.v 11 ≤ m.v 123 → ¬ m.v 25 ≤ m.v 123 → False := neg_trans

theorem c9747 (m : Model) : m.v 25 ≤ m.v 12 → m.v 12 ≤ m.v 9 → ¬ m.v 25 ≤ m.v 9 → False := neg_trans

theorem c9750 (m : Model) : m.v 25 ≤ m.v 12 → m.v 12 ≤ m.v 13 → ¬ m.v 25 ≤ m.v 13 → False := neg_trans

theorem c9768 (m : Model) : m.v 25 ≤ m.v 12 → m.v 12 ≤ m.v 131 → ¬ m.v 25 ≤ m.v 131 → False := neg_trans

theorem c9807 (m : Model) : m.v 25 ≤ m.v 17 → m.v 17 ≤ m.v 33 → ¬ m.v 25 ≤ m.v 33 → False := neg_trans

theorem c9809 (m : Model) : m.v 25 ≤ m.v 17 → m.v 17 ≤ m.v 41 → ¬ m.v 25 ≤ m.v 41 → False := neg_trans

theorem c9812 (m : Model) : m.v 25 ≤ m.v 17 → m.v 17 ≤ m.v 74 → ¬ m.v 25 ≤ m.v 74 → False := neg_trans

theorem c9823 (m : Model) : m.v 25 ≤ m.v 18 → m.v 18 ≤ m.v 9 → ¬ m.v 25 ≤ m.v 9 → False := neg_trans

theorem c9830 (m : Model) : m.v 25 ≤ m.v 18 → m.v 18 ≤ m.v 20 → ¬ m.v 25 ≤ m.v 20 → False := neg_trans

theorem c9831 (m : Model) : m.v 25 ≤ m.v 18 → m.v 18 ≤ m.v 26 → ¬ m.v 25 ≤ m.v 26 → False := neg_trans

theorem c9832 (m : Model) : m.v 25 ≤ m.v 18 → m.v 18 ≤ m.v 27 → ¬ m.v 25 ≤ m.v 27 → False := neg_trans

theorem c9836 (m : Model) : m.v 25 ≤ m.v 18 → m.v 18 ≤ m.v 66 → ¬ m.v 25 ≤ m.v 66 → False := neg_trans

theorem c9838 (m : Model) : m.v 25 ≤ m.v 18 → m.v 18 ≤ m.v 74 → ¬ m.v 25 ≤ m.v 74 → False := neg_trans

theorem c9839 (m : Model) : m.v 25 ≤ m.v 18 → m.v 18 ≤ m.v 82 → ¬ m.v 25 ≤ m.v 82 → False := neg_trans

theorem c9840 (m : Model) : m.v 25 ≤ m.v 18 → m.v 18 ≤ m.v 83 → ¬ m.v 25 ≤ m.v 83 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
