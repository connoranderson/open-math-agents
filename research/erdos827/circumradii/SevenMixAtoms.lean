import SevenMixVectors

/-! Definitions for the seven-parameter comparison. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

def b2 (m : Model) : Prop := m.hi 66
def b3 (m : Model) : Prop := m.hi 67
def b4 (m : Model) : Prop := m.v 66 ≤ m.v 17
def b5 (m : Model) : Prop := m.v 17 ≤ m.v 66
def b6 (m : Model) : Prop := m.v 66 ≤ m.v 10
def b7 (m : Model) : Prop := m.v 10 ≤ m.v 66
def b8 (m : Model) : Prop := m.v 66 ≤ m.v 9
def b9 (m : Model) : Prop := m.v 9 ≤ m.v 66
def b10 (m : Model) : Prop := m.v 17 ≤ m.v 10
def b11 (m : Model) : Prop := m.v 10 ≤ m.v 17
def b12 (m : Model) : Prop := m.v 17 ≤ m.v 9
def b13 (m : Model) : Prop := m.v 9 ≤ m.v 17
def b14 (m : Model) : Prop := m.v 10 ≤ m.v 9
def b15 (m : Model) : Prop := m.v 9 ≤ m.v 10
def b16 (m : Model) : Prop := m.hi 74
def b17 (m : Model) : Prop := m.hi 68
def b18 (m : Model) : Prop := m.v 67 ≤ m.v 18
def b19 (m : Model) : Prop := m.v 18 ≤ m.v 67
def b20 (m : Model) : Prop := m.v 67 ≤ m.v 11
def b21 (m : Model) : Prop := m.v 11 ≤ m.v 67
def b22 (m : Model) : Prop := m.v 67 ≤ m.v 9
def b23 (m : Model) : Prop := m.v 9 ≤ m.v 67
def b24 (m : Model) : Prop := m.v 18 ≤ m.v 11
def b25 (m : Model) : Prop := m.v 11 ≤ m.v 18
def b26 (m : Model) : Prop := m.v 18 ≤ m.v 9
def b27 (m : Model) : Prop := m.v 9 ≤ m.v 18
def b28 (m : Model) : Prop := m.v 11 ≤ m.v 9
def b29 (m : Model) : Prop := m.v 9 ≤ m.v 11
def b30 (m : Model) : Prop := m.hi 75
def b31 (m : Model) : Prop := m.hi 69
def b32 (m : Model) : Prop := m.v 68 ≤ m.v 19
def b33 (m : Model) : Prop := m.v 19 ≤ m.v 68
def b34 (m : Model) : Prop := m.v 68 ≤ m.v 12
def b35 (m : Model) : Prop := m.v 12 ≤ m.v 68
def b36 (m : Model) : Prop := m.v 68 ≤ m.v 9
def b37 (m : Model) : Prop := m.v 9 ≤ m.v 68
def b38 (m : Model) : Prop := m.v 19 ≤ m.v 12
def b39 (m : Model) : Prop := m.v 12 ≤ m.v 19
def b40 (m : Model) : Prop := m.v 19 ≤ m.v 9
def b41 (m : Model) : Prop := m.v 9 ≤ m.v 19
def b42 (m : Model) : Prop := m.v 12 ≤ m.v 9
def b43 (m : Model) : Prop := m.v 9 ≤ m.v 12
def b44 (m : Model) : Prop := m.hi 76
def b45 (m : Model) : Prop := m.v 69 ≤ m.v 20
def b46 (m : Model) : Prop := m.v 20 ≤ m.v 69
def b47 (m : Model) : Prop := m.v 69 ≤ m.v 13
def b48 (m : Model) : Prop := m.v 13 ≤ m.v 69
def b49 (m : Model) : Prop := m.v 69 ≤ m.v 9
def b50 (m : Model) : Prop := m.v 9 ≤ m.v 69
def b51 (m : Model) : Prop := m.v 20 ≤ m.v 13
def b52 (m : Model) : Prop := m.v 13 ≤ m.v 20
def b53 (m : Model) : Prop := m.v 20 ≤ m.v 9
def b54 (m : Model) : Prop := m.v 9 ≤ m.v 20
def b55 (m : Model) : Prop := m.v 13 ≤ m.v 9
def b56 (m : Model) : Prop := m.v 9 ≤ m.v 13
def b57 (m : Model) : Prop := m.hi 123
def b58 (m : Model) : Prop := m.v 74 ≤ m.v 25
def b59 (m : Model) : Prop := m.v 25 ≤ m.v 74
def b60 (m : Model) : Prop := m.v 74 ≤ m.v 11
def b61 (m : Model) : Prop := m.v 11 ≤ m.v 74
def b62 (m : Model) : Prop := m.v 74 ≤ m.v 10
def b63 (m : Model) : Prop := m.v 10 ≤ m.v 74
def b64 (m : Model) : Prop := m.v 25 ≤ m.v 11
def b65 (m : Model) : Prop := m.v 11 ≤ m.v 25
def b66 (m : Model) : Prop := m.v 25 ≤ m.v 10
def b67 (m : Model) : Prop := m.v 10 ≤ m.v 25
def b68 (m : Model) : Prop := m.v 11 ≤ m.v 10
def b69 (m : Model) : Prop := m.v 10 ≤ m.v 11
def b70 (m : Model) : Prop := m.hi 124
def b71 (m : Model) : Prop := m.hi 82
def b72 (m : Model) : Prop := m.v 75 ≤ m.v 26
def b73 (m : Model) : Prop := m.v 26 ≤ m.v 75
def b74 (m : Model) : Prop := m.v 75 ≤ m.v 12
def b75 (m : Model) : Prop := m.v 12 ≤ m.v 75
def b76 (m : Model) : Prop := m.v 75 ≤ m.v 10
def b77 (m : Model) : Prop := m.v 10 ≤ m.v 75
def b78 (m : Model) : Prop := m.v 26 ≤ m.v 12
def b79 (m : Model) : Prop := m.v 12 ≤ m.v 26
def b80 (m : Model) : Prop := m.v 26 ≤ m.v 10
def b81 (m : Model) : Prop := m.v 10 ≤ m.v 26
def b82 (m : Model) : Prop := m.v 12 ≤ m.v 10
def b83 (m : Model) : Prop := m.v 10 ≤ m.v 12
def b84 (m : Model) : Prop := m.hi 125
def b85 (m : Model) : Prop := m.hi 83
def b86 (m : Model) : Prop := m.v 76 ≤ m.v 27
def b87 (m : Model) : Prop := m.v 27 ≤ m.v 76
def b88 (m : Model) : Prop := m.v 76 ≤ m.v 13
def b89 (m : Model) : Prop := m.v 13 ≤ m.v 76
def b90 (m : Model) : Prop := m.v 76 ≤ m.v 10
def b91 (m : Model) : Prop := m.v 10 ≤ m.v 76
def b92 (m : Model) : Prop := m.v 27 ≤ m.v 13
def b93 (m : Model) : Prop := m.v 13 ≤ m.v 27
def b94 (m : Model) : Prop := m.v 27 ≤ m.v 10
def b95 (m : Model) : Prop := m.v 10 ≤ m.v 27
def b96 (m : Model) : Prop := m.v 13 ≤ m.v 10
def b97 (m : Model) : Prop := m.v 10 ≤ m.v 13
def b98 (m : Model) : Prop := m.hi 131
def b99 (m : Model) : Prop := m.v 82 ≤ m.v 33
def b100 (m : Model) : Prop := m.v 33 ≤ m.v 82
def b101 (m : Model) : Prop := m.v 82 ≤ m.v 12
def b102 (m : Model) : Prop := m.v 12 ≤ m.v 82
def b103 (m : Model) : Prop := m.v 82 ≤ m.v 11
def b104 (m : Model) : Prop := m.v 11 ≤ m.v 82
def b105 (m : Model) : Prop := m.v 33 ≤ m.v 12
def b106 (m : Model) : Prop := m.v 12 ≤ m.v 33
def b107 (m : Model) : Prop := m.v 33 ≤ m.v 11
def b108 (m : Model) : Prop := m.v 11 ≤ m.v 33
def b109 (m : Model) : Prop := m.v 12 ≤ m.v 11
def b110 (m : Model) : Prop := m.v 11 ≤ m.v 12
def b111 (m : Model) : Prop := m.hi 132
def b112 (m : Model) : Prop := m.hi 90
def b113 (m : Model) : Prop := m.v 83 ≤ m.v 34
def b114 (m : Model) : Prop := m.v 34 ≤ m.v 83
def b115 (m : Model) : Prop := m.v 83 ≤ m.v 13
def b116 (m : Model) : Prop := m.v 13 ≤ m.v 83
def b117 (m : Model) : Prop := m.v 83 ≤ m.v 11
def b118 (m : Model) : Prop := m.v 11 ≤ m.v 83
def b119 (m : Model) : Prop := m.v 34 ≤ m.v 13
def b120 (m : Model) : Prop := m.v 13 ≤ m.v 34
def b121 (m : Model) : Prop := m.v 34 ≤ m.v 11
def b122 (m : Model) : Prop := m.v 11 ≤ m.v 34
def b123 (m : Model) : Prop := m.v 13 ≤ m.v 11
def b124 (m : Model) : Prop := m.v 11 ≤ m.v 13
def b125 (m : Model) : Prop := m.hi 139
def b126 (m : Model) : Prop := m.v 90 ≤ m.v 41
def b127 (m : Model) : Prop := m.v 41 ≤ m.v 90
def b128 (m : Model) : Prop := m.v 90 ≤ m.v 13
def b129 (m : Model) : Prop := m.v 13 ≤ m.v 90
def b130 (m : Model) : Prop := m.v 90 ≤ m.v 12
def b131 (m : Model) : Prop := m.v 12 ≤ m.v 90
def b132 (m : Model) : Prop := m.v 41 ≤ m.v 13
def b133 (m : Model) : Prop := m.v 13 ≤ m.v 41
def b134 (m : Model) : Prop := m.v 41 ≤ m.v 12
def b135 (m : Model) : Prop := m.v 12 ≤ m.v 41
def b136 (m : Model) : Prop := m.v 13 ≤ m.v 12
def b137 (m : Model) : Prop := m.v 12 ≤ m.v 13
def b138 (m : Model) : Prop := m.hi 466
def b139 (m : Model) : Prop := m.v 123 ≤ m.v 25
def b140 (m : Model) : Prop := m.v 25 ≤ m.v 123
def b141 (m : Model) : Prop := m.v 123 ≤ m.v 18
def b142 (m : Model) : Prop := m.v 18 ≤ m.v 123
def b143 (m : Model) : Prop := m.v 123 ≤ m.v 17
def b144 (m : Model) : Prop := m.v 17 ≤ m.v 123
def b145 (m : Model) : Prop := m.v 25 ≤ m.v 18
def b146 (m : Model) : Prop := m.v 18 ≤ m.v 25
def b147 (m : Model) : Prop := m.v 25 ≤ m.v 17
def b148 (m : Model) : Prop := m.v 17 ≤ m.v 25
def b149 (m : Model) : Prop := m.v 18 ≤ m.v 17
def b150 (m : Model) : Prop := m.v 17 ≤ m.v 18
def b151 (m : Model) : Prop := m.hi 467
def b152 (m : Model) : Prop := m.v 124 ≤ m.v 26
def b153 (m : Model) : Prop := m.v 26 ≤ m.v 124
def b154 (m : Model) : Prop := m.v 124 ≤ m.v 19
def b155 (m : Model) : Prop := m.v 19 ≤ m.v 124
def b156 (m : Model) : Prop := m.v 124 ≤ m.v 17
def b157 (m : Model) : Prop := m.v 17 ≤ m.v 124
def b158 (m : Model) : Prop := m.v 26 ≤ m.v 19
def b159 (m : Model) : Prop := m.v 19 ≤ m.v 26
def b160 (m : Model) : Prop := m.v 26 ≤ m.v 17
def b161 (m : Model) : Prop := m.v 17 ≤ m.v 26
def b162 (m : Model) : Prop := m.v 19 ≤ m.v 17
def b163 (m : Model) : Prop := m.v 17 ≤ m.v 19
def b164 (m : Model) : Prop := m.hi 468
def b165 (m : Model) : Prop := m.v 125 ≤ m.v 27
def b166 (m : Model) : Prop := m.v 27 ≤ m.v 125
def b167 (m : Model) : Prop := m.v 125 ≤ m.v 20
def b168 (m : Model) : Prop := m.v 20 ≤ m.v 125
def b169 (m : Model) : Prop := m.v 125 ≤ m.v 17
def b170 (m : Model) : Prop := m.v 17 ≤ m.v 125
def b171 (m : Model) : Prop := m.v 27 ≤ m.v 20
def b172 (m : Model) : Prop := m.v 20 ≤ m.v 27
def b173 (m : Model) : Prop := m.v 27 ≤ m.v 17
def b174 (m : Model) : Prop := m.v 17 ≤ m.v 27
def b175 (m : Model) : Prop := m.v 20 ≤ m.v 17
def b176 (m : Model) : Prop := m.v 17 ≤ m.v 20
def b177 (m : Model) : Prop := m.hi 474
def b178 (m : Model) : Prop := m.hi 180
def b179 (m : Model) : Prop := m.v 131 ≤ m.v 33
def b180 (m : Model) : Prop := m.v 33 ≤ m.v 131
def b181 (m : Model) : Prop := m.v 131 ≤ m.v 19
def b182 (m : Model) : Prop := m.v 19 ≤ m.v 131
def b183 (m : Model) : Prop := m.v 131 ≤ m.v 18
def b184 (m : Model) : Prop := m.v 18 ≤ m.v 131
def b185 (m : Model) : Prop := m.v 33 ≤ m.v 19
def b186 (m : Model) : Prop := m.v 19 ≤ m.v 33
def b187 (m : Model) : Prop := m.v 33 ≤ m.v 18
def b188 (m : Model) : Prop := m.v 18 ≤ m.v 33
def b189 (m : Model) : Prop := m.v 19 ≤ m.v 18
def b190 (m : Model) : Prop := m.v 18 ≤ m.v 19
def b191 (m : Model) : Prop := m.hi 475
def b192 (m : Model) : Prop := m.hi 181
def b193 (m : Model) : Prop := m.v 132 ≤ m.v 34
def b194 (m : Model) : Prop := m.v 34 ≤ m.v 132
def b195 (m : Model) : Prop := m.v 132 ≤ m.v 20
def b196 (m : Model) : Prop := m.v 20 ≤ m.v 132
def b197 (m : Model) : Prop := m.v 132 ≤ m.v 18
def b198 (m : Model) : Prop := m.v 18 ≤ m.v 132
def b199 (m : Model) : Prop := m.v 34 ≤ m.v 20
def b200 (m : Model) : Prop := m.v 20 ≤ m.v 34
def b201 (m : Model) : Prop := m.v 34 ≤ m.v 18
def b202 (m : Model) : Prop := m.v 18 ≤ m.v 34
def b203 (m : Model) : Prop := m.v 20 ≤ m.v 18
def b204 (m : Model) : Prop := m.v 18 ≤ m.v 20
def b205 (m : Model) : Prop := m.hi 482
def b206 (m : Model) : Prop := m.hi 188
def b207 (m : Model) : Prop := m.v 139 ≤ m.v 41
def b208 (m : Model) : Prop := m.v 41 ≤ m.v 139
def b209 (m : Model) : Prop := m.v 139 ≤ m.v 20
def b210 (m : Model) : Prop := m.v 20 ≤ m.v 139
def b211 (m : Model) : Prop := m.v 139 ≤ m.v 19
def b212 (m : Model) : Prop := m.v 19 ≤ m.v 139
def b213 (m : Model) : Prop := m.v 41 ≤ m.v 20
def b214 (m : Model) : Prop := m.v 20 ≤ m.v 41
def b215 (m : Model) : Prop := m.v 41 ≤ m.v 19
def b216 (m : Model) : Prop := m.v 19 ≤ m.v 41
def b217 (m : Model) : Prop := m.v 20 ≤ m.v 19
def b218 (m : Model) : Prop := m.v 19 ≤ m.v 20
def b219 (m : Model) : Prop := m.hi 523
def b220 (m : Model) : Prop := m.v 180 ≤ m.v 33
def b221 (m : Model) : Prop := m.v 33 ≤ m.v 180
def b222 (m : Model) : Prop := m.v 180 ≤ m.v 26
def b223 (m : Model) : Prop := m.v 26 ≤ m.v 180
def b224 (m : Model) : Prop := m.v 180 ≤ m.v 25
def b225 (m : Model) : Prop := m.v 25 ≤ m.v 180
def b226 (m : Model) : Prop := m.v 33 ≤ m.v 26
def b227 (m : Model) : Prop := m.v 26 ≤ m.v 33
def b228 (m : Model) : Prop := m.v 33 ≤ m.v 25
def b229 (m : Model) : Prop := m.v 25 ≤ m.v 33
def b230 (m : Model) : Prop := m.v 26 ≤ m.v 25
def b231 (m : Model) : Prop := m.v 25 ≤ m.v 26
def b232 (m : Model) : Prop := m.hi 524
def b233 (m : Model) : Prop := m.v 181 ≤ m.v 34
def b234 (m : Model) : Prop := m.v 34 ≤ m.v 181
def b235 (m : Model) : Prop := m.v 181 ≤ m.v 27
def b236 (m : Model) : Prop := m.v 27 ≤ m.v 181
def b237 (m : Model) : Prop := m.v 181 ≤ m.v 25
def b238 (m : Model) : Prop := m.v 25 ≤ m.v 181
def b239 (m : Model) : Prop := m.v 34 ≤ m.v 27
def b240 (m : Model) : Prop := m.v 27 ≤ m.v 34
def b241 (m : Model) : Prop := m.v 34 ≤ m.v 25
def b242 (m : Model) : Prop := m.v 25 ≤ m.v 34
def b243 (m : Model) : Prop := m.v 27 ≤ m.v 25
def b244 (m : Model) : Prop := m.v 25 ≤ m.v 27
def b245 (m : Model) : Prop := m.hi 531
def b246 (m : Model) : Prop := m.hi 237
def b247 (m : Model) : Prop := m.v 188 ≤ m.v 41
def b248 (m : Model) : Prop := m.v 41 ≤ m.v 188
def b249 (m : Model) : Prop := m.v 188 ≤ m.v 27
def b250 (m : Model) : Prop := m.v 27 ≤ m.v 188
def b251 (m : Model) : Prop := m.v 188 ≤ m.v 26
def b252 (m : Model) : Prop := m.v 26 ≤ m.v 188
def b253 (m : Model) : Prop := m.v 41 ≤ m.v 27
def b254 (m : Model) : Prop := m.v 27 ≤ m.v 41
def b255 (m : Model) : Prop := m.v 41 ≤ m.v 26
def b256 (m : Model) : Prop := m.v 26 ≤ m.v 41
def b257 (m : Model) : Prop := m.v 27 ≤ m.v 26
def b258 (m : Model) : Prop := m.v 26 ≤ m.v 27
def b259 (m : Model) : Prop := m.hi 580
def b260 (m : Model) : Prop := m.v 237 ≤ m.v 41
def b261 (m : Model) : Prop := m.v 41 ≤ m.v 237
def b262 (m : Model) : Prop := m.v 237 ≤ m.v 34
def b263 (m : Model) : Prop := m.v 34 ≤ m.v 237
def b264 (m : Model) : Prop := m.v 237 ≤ m.v 33
def b265 (m : Model) : Prop := m.v 33 ≤ m.v 237
def b266 (m : Model) : Prop := m.v 41 ≤ m.v 34
def b267 (m : Model) : Prop := m.v 34 ≤ m.v 41
def b268 (m : Model) : Prop := m.v 41 ≤ m.v 33
def b269 (m : Model) : Prop := m.v 33 ≤ m.v 41
def b270 (m : Model) : Prop := m.v 34 ≤ m.v 33
def b271 (m : Model) : Prop := m.v 33 ≤ m.v 34
def b272 (m : Model) : Prop := m.v 123 ≤ m.v 74
def b273 (m : Model) : Prop := m.v 74 ≤ m.v 123
def b274 (m : Model) : Prop := m.v 123 ≤ m.v 67
def b275 (m : Model) : Prop := m.v 67 ≤ m.v 123
def b276 (m : Model) : Prop := m.v 123 ≤ m.v 66
def b277 (m : Model) : Prop := m.v 66 ≤ m.v 123
def b278 (m : Model) : Prop := m.v 74 ≤ m.v 67
def b279 (m : Model) : Prop := m.v 67 ≤ m.v 74
def b280 (m : Model) : Prop := m.v 74 ≤ m.v 66
def b281 (m : Model) : Prop := m.v 66 ≤ m.v 74
def b282 (m : Model) : Prop := m.v 67 ≤ m.v 66
def b283 (m : Model) : Prop := m.v 66 ≤ m.v 67
def b284 (m : Model) : Prop := m.v 124 ≤ m.v 75
def b285 (m : Model) : Prop := m.v 75 ≤ m.v 124
def b286 (m : Model) : Prop := m.v 124 ≤ m.v 68
def b287 (m : Model) : Prop := m.v 68 ≤ m.v 124
def b288 (m : Model) : Prop := m.v 124 ≤ m.v 66
def b289 (m : Model) : Prop := m.v 66 ≤ m.v 124
def b290 (m : Model) : Prop := m.v 75 ≤ m.v 68
def b291 (m : Model) : Prop := m.v 68 ≤ m.v 75
def b292 (m : Model) : Prop := m.v 75 ≤ m.v 66
def b293 (m : Model) : Prop := m.v 66 ≤ m.v 75
def b294 (m : Model) : Prop := m.v 68 ≤ m.v 66
def b295 (m : Model) : Prop := m.v 66 ≤ m.v 68
def b296 (m : Model) : Prop := m.v 125 ≤ m.v 76
def b297 (m : Model) : Prop := m.v 76 ≤ m.v 125
def b298 (m : Model) : Prop := m.v 125 ≤ m.v 69
def b299 (m : Model) : Prop := m.v 69 ≤ m.v 125
def b300 (m : Model) : Prop := m.v 125 ≤ m.v 66
def b301 (m : Model) : Prop := m.v 66 ≤ m.v 125
def b302 (m : Model) : Prop := m.v 76 ≤ m.v 69
def b303 (m : Model) : Prop := m.v 69 ≤ m.v 76
def b304 (m : Model) : Prop := m.v 76 ≤ m.v 66
def b305 (m : Model) : Prop := m.v 66 ≤ m.v 76
def b306 (m : Model) : Prop := m.v 69 ≤ m.v 66
def b307 (m : Model) : Prop := m.v 66 ≤ m.v 69
def b308 (m : Model) : Prop := m.v 131 ≤ m.v 82
def b309 (m : Model) : Prop := m.v 82 ≤ m.v 131
def b310 (m : Model) : Prop := m.v 131 ≤ m.v 68
def b311 (m : Model) : Prop := m.v 68 ≤ m.v 131
def b312 (m : Model) : Prop := m.v 131 ≤ m.v 67
def b313 (m : Model) : Prop := m.v 67 ≤ m.v 131
def b314 (m : Model) : Prop := m.v 82 ≤ m.v 68
def b315 (m : Model) : Prop := m.v 68 ≤ m.v 82
def b316 (m : Model) : Prop := m.v 82 ≤ m.v 67
def b317 (m : Model) : Prop := m.v 67 ≤ m.v 82
def b318 (m : Model) : Prop := m.v 68 ≤ m.v 67
def b319 (m : Model) : Prop := m.v 67 ≤ m.v 68
def b320 (m : Model) : Prop := m.v 132 ≤ m.v 83
def b321 (m : Model) : Prop := m.v 83 ≤ m.v 132
def b322 (m : Model) : Prop := m.v 132 ≤ m.v 69
def b323 (m : Model) : Prop := m.v 69 ≤ m.v 132
def b324 (m : Model) : Prop := m.v 132 ≤ m.v 67
def b325 (m : Model) : Prop := m.v 67 ≤ m.v 132
def b326 (m : Model) : Prop := m.v 83 ≤ m.v 69
def b327 (m : Model) : Prop := m.v 69 ≤ m.v 83
def b328 (m : Model) : Prop := m.v 83 ≤ m.v 67
def b329 (m : Model) : Prop := m.v 67 ≤ m.v 83
def b330 (m : Model) : Prop := m.v 69 ≤ m.v 67
def b331 (m : Model) : Prop := m.v 67 ≤ m.v 69
def b332 (m : Model) : Prop := m.v 139 ≤ m.v 90
def b333 (m : Model) : Prop := m.v 90 ≤ m.v 139
def b334 (m : Model) : Prop := m.v 139 ≤ m.v 69
def b335 (m : Model) : Prop := m.v 69 ≤ m.v 139
def b336 (m : Model) : Prop := m.v 139 ≤ m.v 68
def b337 (m : Model) : Prop := m.v 68 ≤ m.v 139
def b338 (m : Model) : Prop := m.v 90 ≤ m.v 69
def b339 (m : Model) : Prop := m.v 69 ≤ m.v 90
def b340 (m : Model) : Prop := m.v 90 ≤ m.v 68
def b341 (m : Model) : Prop := m.v 68 ≤ m.v 90
def b342 (m : Model) : Prop := m.v 69 ≤ m.v 68
def b343 (m : Model) : Prop := m.v 68 ≤ m.v 69
def b344 (m : Model) : Prop := m.hi 866
def b345 (m : Model) : Prop := m.v 180 ≤ m.v 82
def b346 (m : Model) : Prop := m.v 82 ≤ m.v 180
def b347 (m : Model) : Prop := m.v 180 ≤ m.v 75
def b348 (m : Model) : Prop := m.v 75 ≤ m.v 180
def b349 (m : Model) : Prop := m.v 180 ≤ m.v 74
def b350 (m : Model) : Prop := m.v 74 ≤ m.v 180
def b351 (m : Model) : Prop := m.v 82 ≤ m.v 75
def b352 (m : Model) : Prop := m.v 75 ≤ m.v 82
def b353 (m : Model) : Prop := m.v 82 ≤ m.v 74
def b354 (m : Model) : Prop := m.v 74 ≤ m.v 82
def b355 (m : Model) : Prop := m.v 75 ≤ m.v 74
def b356 (m : Model) : Prop := m.v 74 ≤ m.v 75
def b357 (m : Model) : Prop := m.hi 867
def b358 (m : Model) : Prop := m.v 181 ≤ m.v 83
def b359 (m : Model) : Prop := m.v 83 ≤ m.v 181
def b360 (m : Model) : Prop := m.v 181 ≤ m.v 76
def b361 (m : Model) : Prop := m.v 76 ≤ m.v 181
def b362 (m : Model) : Prop := m.v 181 ≤ m.v 74
def b363 (m : Model) : Prop := m.v 74 ≤ m.v 181
def b364 (m : Model) : Prop := m.v 83 ≤ m.v 76
def b365 (m : Model) : Prop := m.v 76 ≤ m.v 83
def b366 (m : Model) : Prop := m.v 83 ≤ m.v 74
def b367 (m : Model) : Prop := m.v 74 ≤ m.v 83
def b368 (m : Model) : Prop := m.v 76 ≤ m.v 74
def b369 (m : Model) : Prop := m.v 74 ≤ m.v 76
def b370 (m : Model) : Prop := m.hi 874
def b371 (m : Model) : Prop := m.v 188 ≤ m.v 90
def b372 (m : Model) : Prop := m.v 90 ≤ m.v 188
def b373 (m : Model) : Prop := m.v 188 ≤ m.v 76
def b374 (m : Model) : Prop := m.v 76 ≤ m.v 188
def b375 (m : Model) : Prop := m.v 188 ≤ m.v 75
def b376 (m : Model) : Prop := m.v 75 ≤ m.v 188
def b377 (m : Model) : Prop := m.v 90 ≤ m.v 76
def b378 (m : Model) : Prop := m.v 76 ≤ m.v 90
def b379 (m : Model) : Prop := m.v 90 ≤ m.v 75
def b380 (m : Model) : Prop := m.v 75 ≤ m.v 90
def b381 (m : Model) : Prop := m.v 76 ≤ m.v 75
def b382 (m : Model) : Prop := m.v 75 ≤ m.v 76
def b383 (m : Model) : Prop := m.hi 923
def b384 (m : Model) : Prop := m.v 237 ≤ m.v 90
def b385 (m : Model) : Prop := m.v 90 ≤ m.v 237
def b386 (m : Model) : Prop := m.v 237 ≤ m.v 83
def b387 (m : Model) : Prop := m.v 83 ≤ m.v 237
def b388 (m : Model) : Prop := m.v 237 ≤ m.v 82
def b389 (m : Model) : Prop := m.v 82 ≤ m.v 237
def b390 (m : Model) : Prop := m.v 90 ≤ m.v 83
def b391 (m : Model) : Prop := m.v 83 ≤ m.v 90
def b392 (m : Model) : Prop := m.v 90 ≤ m.v 82
def b393 (m : Model) : Prop := m.v 82 ≤ m.v 90
def b394 (m : Model) : Prop := m.v 83 ≤ m.v 82
def b395 (m : Model) : Prop := m.v 82 ≤ m.v 83
def b396 (m : Model) : Prop := m.v 180 ≤ m.v 131
def b397 (m : Model) : Prop := m.v 131 ≤ m.v 180
def b398 (m : Model) : Prop := m.v 180 ≤ m.v 124
def b399 (m : Model) : Prop := m.v 124 ≤ m.v 180
def b400 (m : Model) : Prop := m.v 180 ≤ m.v 123
def b401 (m : Model) : Prop := m.v 123 ≤ m.v 180
def b402 (m : Model) : Prop := m.v 131 ≤ m.v 124
def b403 (m : Model) : Prop := m.v 124 ≤ m.v 131
def b404 (m : Model) : Prop := m.v 131 ≤ m.v 123
def b405 (m : Model) : Prop := m.v 123 ≤ m.v 131
def b406 (m : Model) : Prop := m.v 124 ≤ m.v 123
def b407 (m : Model) : Prop := m.v 123 ≤ m.v 124
def b408 (m : Model) : Prop := m.v 181 ≤ m.v 132
def b409 (m : Model) : Prop := m.v 132 ≤ m.v 181
def b410 (m : Model) : Prop := m.v 181 ≤ m.v 125
def b411 (m : Model) : Prop := m.v 125 ≤ m.v 181
def b412 (m : Model) : Prop := m.v 181 ≤ m.v 123
def b413 (m : Model) : Prop := m.v 123 ≤ m.v 181
def b414 (m : Model) : Prop := m.v 132 ≤ m.v 125
def b415 (m : Model) : Prop := m.v 125 ≤ m.v 132
def b416 (m : Model) : Prop := m.v 132 ≤ m.v 123
def b417 (m : Model) : Prop := m.v 123 ≤ m.v 132
def b418 (m : Model) : Prop := m.v 125 ≤ m.v 123
def b419 (m : Model) : Prop := m.v 123 ≤ m.v 125
def b420 (m : Model) : Prop := m.v 188 ≤ m.v 139
def b421 (m : Model) : Prop := m.v 139 ≤ m.v 188
def b422 (m : Model) : Prop := m.v 188 ≤ m.v 125
def b423 (m : Model) : Prop := m.v 125 ≤ m.v 188
def b424 (m : Model) : Prop := m.v 188 ≤ m.v 124
def b425 (m : Model) : Prop := m.v 124 ≤ m.v 188
def b426 (m : Model) : Prop := m.v 139 ≤ m.v 125
def b427 (m : Model) : Prop := m.v 125 ≤ m.v 139
def b428 (m : Model) : Prop := m.v 139 ≤ m.v 124
def b429 (m : Model) : Prop := m.v 124 ≤ m.v 139
def b430 (m : Model) : Prop := m.v 125 ≤ m.v 124
def b431 (m : Model) : Prop := m.v 124 ≤ m.v 125
def b432 (m : Model) : Prop := m.hi 1266
def b433 (m : Model) : Prop := m.v 237 ≤ m.v 139
def b434 (m : Model) : Prop := m.v 139 ≤ m.v 237
def b435 (m : Model) : Prop := m.v 237 ≤ m.v 132
def b436 (m : Model) : Prop := m.v 132 ≤ m.v 237
def b437 (m : Model) : Prop := m.v 237 ≤ m.v 131
def b438 (m : Model) : Prop := m.v 131 ≤ m.v 237
def b439 (m : Model) : Prop := m.v 139 ≤ m.v 132
def b440 (m : Model) : Prop := m.v 132 ≤ m.v 139
def b441 (m : Model) : Prop := m.v 139 ≤ m.v 131
def b442 (m : Model) : Prop := m.v 131 ≤ m.v 139
def b443 (m : Model) : Prop := m.v 132 ≤ m.v 131
def b444 (m : Model) : Prop := m.v 131 ≤ m.v 132
def b445 (m : Model) : Prop := m.v 237 ≤ m.v 188
def b446 (m : Model) : Prop := m.v 188 ≤ m.v 237
def b447 (m : Model) : Prop := m.v 237 ≤ m.v 181
def b448 (m : Model) : Prop := m.v 181 ≤ m.v 237
def b449 (m : Model) : Prop := m.v 237 ≤ m.v 180
def b450 (m : Model) : Prop := m.v 180 ≤ m.v 237
def b451 (m : Model) : Prop := m.v 188 ≤ m.v 181
def b452 (m : Model) : Prop := m.v 181 ≤ m.v 188
def b453 (m : Model) : Prop := m.v 188 ≤ m.v 180
def b454 (m : Model) : Prop := m.v 180 ≤ m.v 188
def b455 (m : Model) : Prop := m.v 181 ≤ m.v 180
def b456 (m : Model) : Prop := m.v 180 ≤ m.v 181
def b457 (m : Model) : Prop := m.v 11 = m.v 123
def b458 (m : Model) : Prop := m.v 11 ≤ m.v 123
def b459 (m : Model) : Prop := m.v 123 ≤ m.v 11
def b460 (m : Model) : Prop := m.v 12 ≤ m.v 124
def b461 (m : Model) : Prop := m.v 124 ≤ m.v 12
def b462 (m : Model) : Prop := m.v 13 ≤ m.v 125
def b463 (m : Model) : Prop := m.v 125 ≤ m.v 13
def b464 (m : Model) : Prop := m.v 12 = m.v 124
def b465 (m : Model) : Prop := m.v 13 = m.v 125
def b466 (m : Model) : Prop := m.v 18 = m.v 74
def b467 (m : Model) : Prop := m.v 18 ≤ m.v 74
def b468 (m : Model) : Prop := m.v 74 ≤ m.v 18
def b469 (m : Model) : Prop := m.v 19 ≤ m.v 75
def b470 (m : Model) : Prop := m.v 75 ≤ m.v 19
def b471 (m : Model) : Prop := m.v 20 ≤ m.v 76
def b472 (m : Model) : Prop := m.v 76 ≤ m.v 20
def b473 (m : Model) : Prop := m.v 19 = m.v 75
def b474 (m : Model) : Prop := m.v 20 = m.v 76
def b475 (m : Model) : Prop := m.v 25 = m.v 67
def b476 (m : Model) : Prop := m.v 25 ≤ m.v 67
def b477 (m : Model) : Prop := m.v 67 ≤ m.v 25
def b478 (m : Model) : Prop := m.outer 66
def b479 (m : Model) : Prop := m.v 26 ≤ m.v 68
def b480 (m : Model) : Prop := m.v 68 ≤ m.v 26
def b481 (m : Model) : Prop := m.v 27 ≤ m.v 69
def b482 (m : Model) : Prop := m.v 69 ≤ m.v 27
def b483 (m : Model) : Prop := m.v 26 = m.v 68
def b484 (m : Model) : Prop := m.v 27 = m.v 69
def b485 (m : Model) : Prop := m.v 10 = m.v 123
def b486 (m : Model) : Prop := m.v 10 ≤ m.v 123
def b487 (m : Model) : Prop := m.v 123 ≤ m.v 10
def b488 (m : Model) : Prop := m.v 12 ≤ m.v 131
def b489 (m : Model) : Prop := m.v 131 ≤ m.v 12
def b490 (m : Model) : Prop := m.v 13 ≤ m.v 132
def b491 (m : Model) : Prop := m.v 132 ≤ m.v 13
def b492 (m : Model) : Prop := m.v 12 = m.v 131
def b493 (m : Model) : Prop := m.v 13 = m.v 132
def b494 (m : Model) : Prop := m.v 17 = m.v 74
def b495 (m : Model) : Prop := m.v 17 ≤ m.v 74
def b496 (m : Model) : Prop := m.v 74 ≤ m.v 17
def b497 (m : Model) : Prop := m.v 19 ≤ m.v 82
def b498 (m : Model) : Prop := m.v 82 ≤ m.v 19
def b499 (m : Model) : Prop := m.v 20 ≤ m.v 83
def b500 (m : Model) : Prop := m.v 83 ≤ m.v 20
def b501 (m : Model) : Prop := m.v 19 = m.v 82
def b502 (m : Model) : Prop := m.v 20 = m.v 83
def b503 (m : Model) : Prop := m.v 25 = m.v 66
def b504 (m : Model) : Prop := m.v 25 ≤ m.v 66
def b505 (m : Model) : Prop := m.v 66 ≤ m.v 25
def b506 (m : Model) : Prop := m.outer 67
def b507 (m : Model) : Prop := m.v 33 ≤ m.v 68
def b508 (m : Model) : Prop := m.v 68 ≤ m.v 33
def b509 (m : Model) : Prop := m.v 34 ≤ m.v 69
def b510 (m : Model) : Prop := m.v 69 ≤ m.v 34
def b511 (m : Model) : Prop := m.v 33 = m.v 68
def b512 (m : Model) : Prop := m.v 34 = m.v 69
def b513 (m : Model) : Prop := m.v 10 = m.v 124
def b514 (m : Model) : Prop := m.v 10 ≤ m.v 124
def b515 (m : Model) : Prop := m.v 124 ≤ m.v 10
def b516 (m : Model) : Prop := m.v 11 ≤ m.v 131
def b517 (m : Model) : Prop := m.v 131 ≤ m.v 11
def b518 (m : Model) : Prop := m.v 13 ≤ m.v 139
def b519 (m : Model) : Prop := m.v 139 ≤ m.v 13
def b520 (m : Model) : Prop := m.v 11 = m.v 131
def b521 (m : Model) : Prop := m.v 13 = m.v 139
def b522 (m : Model) : Prop := m.v 17 = m.v 75
def b523 (m : Model) : Prop := m.v 17 ≤ m.v 75
def b524 (m : Model) : Prop := m.v 75 ≤ m.v 17
def b525 (m : Model) : Prop := m.v 18 ≤ m.v 82
def b526 (m : Model) : Prop := m.v 82 ≤ m.v 18
def b527 (m : Model) : Prop := m.v 20 ≤ m.v 90
def b528 (m : Model) : Prop := m.v 90 ≤ m.v 20
def b529 (m : Model) : Prop := m.v 18 = m.v 82
def b530 (m : Model) : Prop := m.v 20 = m.v 90
def b531 (m : Model) : Prop := m.v 26 = m.v 66
def b532 (m : Model) : Prop := m.v 26 ≤ m.v 66
def b533 (m : Model) : Prop := m.v 66 ≤ m.v 26
def b534 (m : Model) : Prop := m.outer 68
def b535 (m : Model) : Prop := m.v 33 ≤ m.v 67
def b536 (m : Model) : Prop := m.v 67 ≤ m.v 33
def b537 (m : Model) : Prop := m.v 41 ≤ m.v 69
def b538 (m : Model) : Prop := m.v 69 ≤ m.v 41
def b539 (m : Model) : Prop := m.v 33 = m.v 67
def b540 (m : Model) : Prop := m.v 41 = m.v 69
def b541 (m : Model) : Prop := m.v 10 = m.v 125
def b542 (m : Model) : Prop := m.v 10 ≤ m.v 125
def b543 (m : Model) : Prop := m.v 125 ≤ m.v 10
def b544 (m : Model) : Prop := m.v 11 ≤ m.v 132
def b545 (m : Model) : Prop := m.v 132 ≤ m.v 11
def b546 (m : Model) : Prop := m.v 12 ≤ m.v 139
def b547 (m : Model) : Prop := m.v 139 ≤ m.v 12
def b548 (m : Model) : Prop := m.v 11 = m.v 132
def b549 (m : Model) : Prop := m.v 12 = m.v 139
def b550 (m : Model) : Prop := m.v 17 = m.v 76
def b551 (m : Model) : Prop := m.v 17 ≤ m.v 76
def b552 (m : Model) : Prop := m.v 76 ≤ m.v 17
def b553 (m : Model) : Prop := m.v 18 ≤ m.v 83
def b554 (m : Model) : Prop := m.v 83 ≤ m.v 18
def b555 (m : Model) : Prop := m.v 19 ≤ m.v 90
def b556 (m : Model) : Prop := m.v 90 ≤ m.v 19
def b557 (m : Model) : Prop := m.v 18 = m.v 83
def b558 (m : Model) : Prop := m.v 19 = m.v 90
def b559 (m : Model) : Prop := m.v 27 = m.v 66
def b560 (m : Model) : Prop := m.v 27 ≤ m.v 66
def b561 (m : Model) : Prop := m.v 66 ≤ m.v 27
def b562 (m : Model) : Prop := m.outer 69
def b563 (m : Model) : Prop := m.v 34 ≤ m.v 67
def b564 (m : Model) : Prop := m.v 67 ≤ m.v 34
def b565 (m : Model) : Prop := m.v 41 ≤ m.v 68
def b566 (m : Model) : Prop := m.v 68 ≤ m.v 41
def b567 (m : Model) : Prop := m.v 34 = m.v 67
def b568 (m : Model) : Prop := m.v 41 = m.v 68
def b569 (m : Model) : Prop := m.v 9 = m.v 123
def b570 (m : Model) : Prop := m.v 9 ≤ m.v 123
def b571 (m : Model) : Prop := m.v 123 ≤ m.v 9
def b572 (m : Model) : Prop := m.v 12 ≤ m.v 180
def b573 (m : Model) : Prop := m.v 180 ≤ m.v 12
def b574 (m : Model) : Prop := m.v 13 ≤ m.v 181
def b575 (m : Model) : Prop := m.v 181 ≤ m.v 13
def b576 (m : Model) : Prop := m.v 12 = m.v 180
def b577 (m : Model) : Prop := m.v 13 = m.v 181
def b578 (m : Model) : Prop := m.v 17 = m.v 67
def b579 (m : Model) : Prop := m.v 17 ≤ m.v 67
def b580 (m : Model) : Prop := m.v 67 ≤ m.v 17
def b581 (m : Model) : Prop := m.v 26 ≤ m.v 82
def b582 (m : Model) : Prop := m.v 82 ≤ m.v 26
def b583 (m : Model) : Prop := m.v 27 ≤ m.v 83
def b584 (m : Model) : Prop := m.v 83 ≤ m.v 27
def b585 (m : Model) : Prop := m.v 26 = m.v 82
def b586 (m : Model) : Prop := m.v 27 = m.v 83
def b587 (m : Model) : Prop := m.v 18 = m.v 66
def b588 (m : Model) : Prop := m.v 18 ≤ m.v 66
def b589 (m : Model) : Prop := m.v 66 ≤ m.v 18
def b590 (m : Model) : Prop := m.outer 74
def b591 (m : Model) : Prop := m.v 33 ≤ m.v 75
def b592 (m : Model) : Prop := m.v 75 ≤ m.v 33
def b593 (m : Model) : Prop := m.v 34 ≤ m.v 76
def b594 (m : Model) : Prop := m.v 76 ≤ m.v 34
def b595 (m : Model) : Prop := m.v 33 = m.v 75
def b596 (m : Model) : Prop := m.v 34 = m.v 76
def b597 (m : Model) : Prop := m.v 9 = m.v 124
def b598 (m : Model) : Prop := m.v 9 ≤ m.v 124
def b599 (m : Model) : Prop := m.v 124 ≤ m.v 9
def b600 (m : Model) : Prop := m.v 11 ≤ m.v 180
def b601 (m : Model) : Prop := m.v 180 ≤ m.v 11
def b602 (m : Model) : Prop := m.v 13 ≤ m.v 188
def b603 (m : Model) : Prop := m.v 188 ≤ m.v 13
def b604 (m : Model) : Prop := m.v 11 = m.v 180
def b605 (m : Model) : Prop := m.v 13 = m.v 188
def b606 (m : Model) : Prop := m.v 17 = m.v 68
def b607 (m : Model) : Prop := m.v 17 ≤ m.v 68
def b608 (m : Model) : Prop := m.v 68 ≤ m.v 17
def b609 (m : Model) : Prop := m.v 25 ≤ m.v 82
def b610 (m : Model) : Prop := m.v 82 ≤ m.v 25
def b611 (m : Model) : Prop := m.v 27 ≤ m.v 90
def b612 (m : Model) : Prop := m.v 90 ≤ m.v 27
def b613 (m : Model) : Prop := m.v 25 = m.v 82
def b614 (m : Model) : Prop := m.v 27 = m.v 90
def b615 (m : Model) : Prop := m.v 19 = m.v 66
def b616 (m : Model) : Prop := m.v 19 ≤ m.v 66
def b617 (m : Model) : Prop := m.v 66 ≤ m.v 19
def b618 (m : Model) : Prop := m.outer 75
def b619 (m : Model) : Prop := m.v 33 ≤ m.v 74
def b620 (m : Model) : Prop := m.v 74 ≤ m.v 33
def b621 (m : Model) : Prop := m.v 41 ≤ m.v 76
def b622 (m : Model) : Prop := m.v 76 ≤ m.v 41
def b623 (m : Model) : Prop := m.v 33 = m.v 74
def b624 (m : Model) : Prop := m.v 41 = m.v 76
def b625 (m : Model) : Prop := m.v 9 = m.v 125
def b626 (m : Model) : Prop := m.v 9 ≤ m.v 125
def b627 (m : Model) : Prop := m.v 125 ≤ m.v 9
def b628 (m : Model) : Prop := m.v 11 ≤ m.v 181
def b629 (m : Model) : Prop := m.v 181 ≤ m.v 11
def b630 (m : Model) : Prop := m.v 12 ≤ m.v 188
def b631 (m : Model) : Prop := m.v 188 ≤ m.v 12
def b632 (m : Model) : Prop := m.v 11 = m.v 181
def b633 (m : Model) : Prop := m.v 12 = m.v 188
def b634 (m : Model) : Prop := m.v 17 = m.v 69
def b635 (m : Model) : Prop := m.v 17 ≤ m.v 69
def b636 (m : Model) : Prop := m.v 69 ≤ m.v 17
def b637 (m : Model) : Prop := m.v 25 ≤ m.v 83
def b638 (m : Model) : Prop := m.v 83 ≤ m.v 25
def b639 (m : Model) : Prop := m.v 26 ≤ m.v 90
def b640 (m : Model) : Prop := m.v 90 ≤ m.v 26
def b641 (m : Model) : Prop := m.v 25 = m.v 83
def b642 (m : Model) : Prop := m.v 26 = m.v 90
def b643 (m : Model) : Prop := m.v 20 = m.v 66
def b644 (m : Model) : Prop := m.v 20 ≤ m.v 66
def b645 (m : Model) : Prop := m.v 66 ≤ m.v 20
def b646 (m : Model) : Prop := m.outer 76
def b647 (m : Model) : Prop := m.v 34 ≤ m.v 74
def b648 (m : Model) : Prop := m.v 74 ≤ m.v 34
def b649 (m : Model) : Prop := m.v 41 ≤ m.v 75
def b650 (m : Model) : Prop := m.v 75 ≤ m.v 41
def b651 (m : Model) : Prop := m.v 34 = m.v 74
def b652 (m : Model) : Prop := m.v 41 = m.v 75
def b653 (m : Model) : Prop := m.v 9 = m.v 131
def b654 (m : Model) : Prop := m.v 9 ≤ m.v 131
def b656 (m : Model) : Prop := m.v 10 ≤ m.v 180
def b657 (m : Model) : Prop := m.v 180 ≤ m.v 10
def b658 (m : Model) : Prop := m.v 13 ≤ m.v 237
def b659 (m : Model) : Prop := m.v 237 ≤ m.v 13
def b660 (m : Model) : Prop := m.v 10 = m.v 180
def b661 (m : Model) : Prop := m.v 13 = m.v 237
def b662 (m : Model) : Prop := m.v 18 = m.v 68
def b663 (m : Model) : Prop := m.v 18 ≤ m.v 68
def b664 (m : Model) : Prop := m.v 68 ≤ m.v 18
def b665 (m : Model) : Prop := m.v 25 ≤ m.v 75
def b666 (m : Model) : Prop := m.v 75 ≤ m.v 25
def b667 (m : Model) : Prop := m.v 34 ≤ m.v 90
def b668 (m : Model) : Prop := m.v 90 ≤ m.v 34
def b669 (m : Model) : Prop := m.v 25 = m.v 75
def b670 (m : Model) : Prop := m.v 34 = m.v 90
def b671 (m : Model) : Prop := m.v 19 = m.v 67
def b672 (m : Model) : Prop := m.v 19 ≤ m.v 67
def b673 (m : Model) : Prop := m.v 67 ≤ m.v 19
def b674 (m : Model) : Prop := m.outer 82
def b675 (m : Model) : Prop := m.v 26 ≤ m.v 74
def b676 (m : Model) : Prop := m.v 74 ≤ m.v 26
def b677 (m : Model) : Prop := m.v 41 ≤ m.v 83
def b678 (m : Model) : Prop := m.v 83 ≤ m.v 41
def b679 (m : Model) : Prop := m.v 26 = m.v 74
def b680 (m : Model) : Prop := m.v 41 = m.v 83
def b681 (m : Model) : Prop := m.v 9 = m.v 132
def b682 (m : Model) : Prop := m.v 9 ≤ m.v 132
def b683 (m : Model) : Prop := m.v 132 ≤ m.v 9
def b684 (m : Model) : Prop := m.v 10 ≤ m.v 181
def b685 (m : Model) : Prop := m.v 181 ≤ m.v 10
def b686 (m : Model) : Prop := m.v 12 ≤ m.v 237
def b687 (m : Model) : Prop := m.v 237 ≤ m.v 12
def b688 (m : Model) : Prop := m.v 10 = m.v 181
def b689 (m : Model) : Prop := m.v 12 = m.v 237
def b690 (m : Model) : Prop := m.v 18 = m.v 69
def b691 (m : Model) : Prop := m.v 18 ≤ m.v 69
def b692 (m : Model) : Prop := m.v 69 ≤ m.v 18
def b693 (m : Model) : Prop := m.v 25 ≤ m.v 76
def b694 (m : Model) : Prop := m.v 76 ≤ m.v 25
def b695 (m : Model) : Prop := m.v 33 ≤ m.v 90
def b696 (m : Model) : Prop := m.v 90 ≤ m.v 33
def b697 (m : Model) : Prop := m.v 25 = m.v 76
def b698 (m : Model) : Prop := m.v 33 = m.v 90
def b699 (m : Model) : Prop := m.v 20 = m.v 67
def b700 (m : Model) : Prop := m.v 20 ≤ m.v 67
def b701 (m : Model) : Prop := m.v 67 ≤ m.v 20
def b703 (m : Model) : Prop := m.v 27 ≤ m.v 74
def b704 (m : Model) : Prop := m.v 74 ≤ m.v 27
def b705 (m : Model) : Prop := m.v 41 ≤ m.v 82
def b706 (m : Model) : Prop := m.v 82 ≤ m.v 41
def b707 (m : Model) : Prop := m.v 27 = m.v 74
def b708 (m : Model) : Prop := m.v 41 = m.v 82
def b709 (m : Model) : Prop := m.v 9 = m.v 139
def b710 (m : Model) : Prop := m.v 9 ≤ m.v 139
def b711 (m : Model) : Prop := m.v 139 ≤ m.v 9
def b712 (m : Model) : Prop := m.v 10 ≤ m.v 188
def b713 (m : Model) : Prop := m.v 188 ≤ m.v 10
def b714 (m : Model) : Prop := m.v 11 ≤ m.v 237
def b715 (m : Model) : Prop := m.v 237 ≤ m.v 11
def b716 (m : Model) : Prop := m.v 10 = m.v 188
def b717 (m : Model) : Prop := m.v 11 = m.v 237
def b718 (m : Model) : Prop := m.v 19 = m.v 69
def b719 (m : Model) : Prop := m.v 19 ≤ m.v 69
def b720 (m : Model) : Prop := m.v 69 ≤ m.v 19
def b721 (m : Model) : Prop := m.v 26 ≤ m.v 76
def b722 (m : Model) : Prop := m.v 76 ≤ m.v 26
def b723 (m : Model) : Prop := m.v 33 ≤ m.v 83
def b724 (m : Model) : Prop := m.v 83 ≤ m.v 33
def b725 (m : Model) : Prop := m.v 26 = m.v 76
def b726 (m : Model) : Prop := m.v 33 = m.v 83
def b727 (m : Model) : Prop := m.v 20 = m.v 68
def b728 (m : Model) : Prop := m.v 20 ≤ m.v 68
def b729 (m : Model) : Prop := m.v 68 ≤ m.v 20
def b730 (m : Model) : Prop := m.outer 90
def b731 (m : Model) : Prop := m.v 27 ≤ m.v 75
def b732 (m : Model) : Prop := m.v 75 ≤ m.v 27
def b733 (m : Model) : Prop := m.v 34 ≤ m.v 82
def b734 (m : Model) : Prop := m.v 82 ≤ m.v 34
def b735 (m : Model) : Prop := m.v 27 = m.v 75
def b736 (m : Model) : Prop := m.v 34 = m.v 82
def b737 (m : Model) : Prop := m.v 9 = m.v 74
def b738 (m : Model) : Prop := m.v 9 ≤ m.v 74
def b739 (m : Model) : Prop := m.v 74 ≤ m.v 9
def b740 (m : Model) : Prop := m.v 19 ≤ m.v 180
def b741 (m : Model) : Prop := m.v 180 ≤ m.v 19
def b742 (m : Model) : Prop := m.v 20 ≤ m.v 181
def b743 (m : Model) : Prop := m.v 181 ≤ m.v 20
def b744 (m : Model) : Prop := m.v 19 = m.v 180
def b745 (m : Model) : Prop := m.v 20 = m.v 181
def b746 (m : Model) : Prop := m.v 10 = m.v 67
def b747 (m : Model) : Prop := m.v 10 ≤ m.v 67
def b748 (m : Model) : Prop := m.v 67 ≤ m.v 10
def b749 (m : Model) : Prop := m.v 26 ≤ m.v 131
def b750 (m : Model) : Prop := m.v 131 ≤ m.v 26
def b751 (m : Model) : Prop := m.v 27 ≤ m.v 132
def b752 (m : Model) : Prop := m.v 132 ≤ m.v 27
def b753 (m : Model) : Prop := m.v 26 = m.v 131
def b754 (m : Model) : Prop := m.v 27 = m.v 132
def b755 (m : Model) : Prop := m.v 11 = m.v 66
def b756 (m : Model) : Prop := m.v 11 ≤ m.v 66
def b757 (m : Model) : Prop := m.v 66 ≤ m.v 11
def b758 (m : Model) : Prop := m.outer 123
def b759 (m : Model) : Prop := m.v 33 ≤ m.v 124
def b760 (m : Model) : Prop := m.v 124 ≤ m.v 33
def b761 (m : Model) : Prop := m.v 34 ≤ m.v 125
def b762 (m : Model) : Prop := m.v 125 ≤ m.v 34
def b763 (m : Model) : Prop := m.v 33 = m.v 124
def b764 (m : Model) : Prop := m.v 34 = m.v 125
def b765 (m : Model) : Prop := m.v 9 = m.v 75
def b766 (m : Model) : Prop := m.v 9 ≤ m.v 75
def b767 (m : Model) : Prop := m.v 75 ≤ m.v 9
def b768 (m : Model) : Prop := m.v 18 ≤ m.v 180
def b769 (m : Model) : Prop := m.v 180 ≤ m.v 18
def b770 (m : Model) : Prop := m.v 20 ≤ m.v 188
def b771 (m : Model) : Prop := m.v 188 ≤ m.v 20
def b772 (m : Model) : Prop := m.v 18 = m.v 180
def b773 (m : Model) : Prop := m.v 20 = m.v 188
def b774 (m : Model) : Prop := m.v 10 = m.v 68
def b775 (m : Model) : Prop := m.v 10 ≤ m.v 68
def b776 (m : Model) : Prop := m.v 68 ≤ m.v 10
def b777 (m : Model) : Prop := m.v 25 ≤ m.v 131
def b778 (m : Model) : Prop := m.v 131 ≤ m.v 25
def b779 (m : Model) : Prop := m.v 27 ≤ m.v 139
def b780 (m : Model) : Prop := m.v 139 ≤ m.v 27
def b781 (m : Model) : Prop := m.v 25 = m.v 131
def b782 (m : Model) : Prop := m.v 27 = m.v 139
def b783 (m : Model) : Prop := m.v 12 = m.v 66
def b784 (m : Model) : Prop := m.v 12 ≤ m.v 66
def b785 (m : Model) : Prop := m.v 66 ≤ m.v 12
def b786 (m : Model) : Prop := m.outer 124
def b787 (m : Model) : Prop := m.v 33 ≤ m.v 123
def b788 (m : Model) : Prop := m.v 123 ≤ m.v 33
def b789 (m : Model) : Prop := m.v 41 ≤ m.v 125
def b790 (m : Model) : Prop := m.v 125 ≤ m.v 41
def b791 (m : Model) : Prop := m.v 33 = m.v 123
def b792 (m : Model) : Prop := m.v 41 = m.v 125
def b793 (m : Model) : Prop := m.v 9 = m.v 76
def b794 (m : Model) : Prop := m.v 9 ≤ m.v 76
def b795 (m : Model) : Prop := m.v 76 ≤ m.v 9
def b796 (m : Model) : Prop := m.v 18 ≤ m.v 181
def b797 (m : Model) : Prop := m.v 181 ≤ m.v 18
def b798 (m : Model) : Prop := m.v 19 ≤ m.v 188
def b799 (m : Model) : Prop := m.v 188 ≤ m.v 19
def b800 (m : Model) : Prop := m.v 18 = m.v 181
def b801 (m : Model) : Prop := m.v 19 = m.v 188
def b802 (m : Model) : Prop := m.v 10 = m.v 69
def b803 (m : Model) : Prop := m.v 10 ≤ m.v 69
def b804 (m : Model) : Prop := m.v 69 ≤ m.v 10
def b805 (m : Model) : Prop := m.v 25 ≤ m.v 132
def b806 (m : Model) : Prop := m.v 132 ≤ m.v 25
def b807 (m : Model) : Prop := m.v 26 ≤ m.v 139
def b808 (m : Model) : Prop := m.v 139 ≤ m.v 26
def b809 (m : Model) : Prop := m.v 25 = m.v 132
def b810 (m : Model) : Prop := m.v 26 = m.v 139
def b811 (m : Model) : Prop := m.v 13 = m.v 66
def b812 (m : Model) : Prop := m.v 13 ≤ m.v 66
def b813 (m : Model) : Prop := m.v 66 ≤ m.v 13
def b814 (m : Model) : Prop := m.outer 125
def b815 (m : Model) : Prop := m.v 34 ≤ m.v 123
def b816 (m : Model) : Prop := m.v 123 ≤ m.v 34
def b817 (m : Model) : Prop := m.v 41 ≤ m.v 124
def b818 (m : Model) : Prop := m.v 124 ≤ m.v 41
def b819 (m : Model) : Prop := m.v 34 = m.v 123
def b820 (m : Model) : Prop := m.v 41 = m.v 124
def b821 (m : Model) : Prop := m.v 9 = m.v 82
def b822 (m : Model) : Prop := m.v 9 ≤ m.v 82
def b824 (m : Model) : Prop := m.v 17 ≤ m.v 180
def b825 (m : Model) : Prop := m.v 180 ≤ m.v 17
def b826 (m : Model) : Prop := m.v 20 ≤ m.v 237
def b827 (m : Model) : Prop := m.v 237 ≤ m.v 20
def b828 (m : Model) : Prop := m.v 17 = m.v 180
def b829 (m : Model) : Prop := m.v 20 = m.v 237
def b830 (m : Model) : Prop := m.v 11 = m.v 68
def b831 (m : Model) : Prop := m.v 11 ≤ m.v 68
def b833 (m : Model) : Prop := m.v 25 ≤ m.v 124
def b834 (m : Model) : Prop := m.v 124 ≤ m.v 25
def b835 (m : Model) : Prop := m.v 34 ≤ m.v 139
def b836 (m : Model) : Prop := m.v 139 ≤ m.v 34
def b837 (m : Model) : Prop := m.v 25 = m.v 124
def b838 (m : Model) : Prop := m.v 34 = m.v 139
def b839 (m : Model) : Prop := m.v 12 = m.v 67
def b840 (m : Model) : Prop := m.v 12 ≤ m.v 67
def b841 (m : Model) : Prop := m.v 67 ≤ m.v 12
def b842 (m : Model) : Prop := m.outer 131
def b843 (m : Model) : Prop := m.v 26 ≤ m.v 123
def b844 (m : Model) : Prop := m.v 123 ≤ m.v 26
def b845 (m : Model) : Prop := m.v 41 ≤ m.v 132
def b846 (m : Model) : Prop := m.v 132 ≤ m.v 41
def b847 (m : Model) : Prop := m.v 26 = m.v 123
def b848 (m : Model) : Prop := m.v 41 = m.v 132
def b849 (m : Model) : Prop := m.v 9 = m.v 83
def b850 (m : Model) : Prop := m.v 9 ≤ m.v 83
def b851 (m : Model) : Prop := m.v 83 ≤ m.v 9
def b852 (m : Model) : Prop := m.v 17 ≤ m.v 181
def b853 (m : Model) : Prop := m.v 181 ≤ m.v 17
def b854 (m : Model) : Prop := m.v 19 ≤ m.v 237
def b855 (m : Model) : Prop := m.v 237 ≤ m.v 19
def b856 (m : Model) : Prop := m.v 17 = m.v 181
def b857 (m : Model) : Prop := m.v 19 = m.v 237
def b858 (m : Model) : Prop := m.v 11 = m.v 69
def b859 (m : Model) : Prop := m.v 11 ≤ m.v 69
def b860 (m : Model) : Prop := m.v 69 ≤ m.v 11
def b861 (m : Model) : Prop := m.v 25 ≤ m.v 125
def b862 (m : Model) : Prop := m.v 125 ≤ m.v 25
def b863 (m : Model) : Prop := m.v 33 ≤ m.v 139
def b864 (m : Model) : Prop := m.v 139 ≤ m.v 33
def b865 (m : Model) : Prop := m.v 25 = m.v 125
def b866 (m : Model) : Prop := m.v 33 = m.v 139
def b867 (m : Model) : Prop := m.v 13 = m.v 67
def b868 (m : Model) : Prop := m.v 13 ≤ m.v 67
def b869 (m : Model) : Prop := m.v 67 ≤ m.v 13
def b870 (m : Model) : Prop := m.outer 132
def b871 (m : Model) : Prop := m.v 27 ≤ m.v 123
def b872 (m : Model) : Prop := m.v 123 ≤ m.v 27
def b873 (m : Model) : Prop := m.v 41 ≤ m.v 131
def b874 (m : Model) : Prop := m.v 131 ≤ m.v 41
def b875 (m : Model) : Prop := m.v 27 = m.v 123
def b876 (m : Model) : Prop := m.v 41 = m.v 131
def b877 (m : Model) : Prop := m.v 9 = m.v 90
def b878 (m : Model) : Prop := m.v 9 ≤ m.v 90
def b879 (m : Model) : Prop := m.v 90 ≤ m.v 9
def b880 (m : Model) : Prop := m.v 17 ≤ m.v 188
def b881 (m : Model) : Prop := m.v 188 ≤ m.v 17
def b882 (m : Model) : Prop := m.v 18 ≤ m.v 237
def b883 (m : Model) : Prop := m.v 237 ≤ m.v 18
def b884 (m : Model) : Prop := m.v 17 = m.v 188
def b885 (m : Model) : Prop := m.v 18 = m.v 237
def b886 (m : Model) : Prop := m.v 12 = m.v 69
def b887 (m : Model) : Prop := m.v 12 ≤ m.v 69
def b888 (m : Model) : Prop := m.v 69 ≤ m.v 12
def b889 (m : Model) : Prop := m.v 26 ≤ m.v 125
def b890 (m : Model) : Prop := m.v 125 ≤ m.v 26
def b891 (m : Model) : Prop := m.v 33 ≤ m.v 132
def b892 (m : Model) : Prop := m.v 132 ≤ m.v 33
def b893 (m : Model) : Prop := m.v 26 = m.v 125
def b894 (m : Model) : Prop := m.v 33 = m.v 132
def b895 (m : Model) : Prop := m.v 13 = m.v 68
def b896 (m : Model) : Prop := m.v 13 ≤ m.v 68
def b897 (m : Model) : Prop := m.v 68 ≤ m.v 13
def b898 (m : Model) : Prop := m.outer 139
def b899 (m : Model) : Prop := m.v 27 ≤ m.v 124
def b900 (m : Model) : Prop := m.v 124 ≤ m.v 27
def b901 (m : Model) : Prop := m.v 34 ≤ m.v 131
def b902 (m : Model) : Prop := m.v 131 ≤ m.v 34
def b903 (m : Model) : Prop := m.v 27 = m.v 124
def b904 (m : Model) : Prop := m.v 34 = m.v 131
def b905 (m : Model) : Prop := m.v 10 = m.v 82
def b906 (m : Model) : Prop := m.v 10 ≤ m.v 82
def b907 (m : Model) : Prop := m.v 82 ≤ m.v 10
def b908 (m : Model) : Prop := m.v 17 ≤ m.v 131
def b909 (m : Model) : Prop := m.v 131 ≤ m.v 17
def b910 (m : Model) : Prop := m.v 27 ≤ m.v 237
def b911 (m : Model) : Prop := m.v 237 ≤ m.v 27
def b912 (m : Model) : Prop := m.v 17 = m.v 131
def b913 (m : Model) : Prop := m.v 27 = m.v 237
def b914 (m : Model) : Prop := m.v 11 = m.v 75
def b915 (m : Model) : Prop := m.v 11 ≤ m.v 75
def b916 (m : Model) : Prop := m.v 75 ≤ m.v 11
def b917 (m : Model) : Prop := m.v 18 ≤ m.v 124
def b918 (m : Model) : Prop := m.v 124 ≤ m.v 18
def b919 (m : Model) : Prop := m.v 34 ≤ m.v 188
def b920 (m : Model) : Prop := m.v 188 ≤ m.v 34
def b921 (m : Model) : Prop := m.v 18 = m.v 124
def b922 (m : Model) : Prop := m.v 34 = m.v 188
def b923 (m : Model) : Prop := m.v 12 = m.v 74
def b924 (m : Model) : Prop := m.v 12 ≤ m.v 74
def b925 (m : Model) : Prop := m.v 74 ≤ m.v 12
def b926 (m : Model) : Prop := m.outer 180
def b927 (m : Model) : Prop := m.v 19 ≤ m.v 123
def b928 (m : Model) : Prop := m.v 123 ≤ m.v 19
def b929 (m : Model) : Prop := m.v 41 ≤ m.v 181
def b930 (m : Model) : Prop := m.v 181 ≤ m.v 41
def b931 (m : Model) : Prop := m.v 19 = m.v 123
def b932 (m : Model) : Prop := m.v 41 = m.v 181
def b933 (m : Model) : Prop := m.v 10 = m.v 83
def b934 (m : Model) : Prop := m.v 10 ≤ m.v 83
def b935 (m : Model) : Prop := m.v 83 ≤ m.v 10
def b936 (m : Model) : Prop := m.v 17 ≤ m.v 132
def b937 (m : Model) : Prop := m.v 132 ≤ m.v 17
def b938 (m : Model) : Prop := m.v 26 ≤ m.v 237
def b939 (m : Model) : Prop := m.v 237 ≤ m.v 26
def b940 (m : Model) : Prop := m.v 17 = m.v 132
def b941 (m : Model) : Prop := m.v 26 = m.v 237
def b942 (m : Model) : Prop := m.v 11 = m.v 76
def b943 (m : Model) : Prop := m.v 11 ≤ m.v 76
def b944 (m : Model) : Prop := m.v 76 ≤ m.v 11
def b945 (m : Model) : Prop := m.v 18 ≤ m.v 125
def b946 (m : Model) : Prop := m.v 125 ≤ m.v 18
def b947 (m : Model) : Prop := m.v 33 ≤ m.v 188
def b948 (m : Model) : Prop := m.v 188 ≤ m.v 33
def b949 (m : Model) : Prop := m.v 18 = m.v 125
def b950 (m : Model) : Prop := m.v 33 = m.v 188
def b951 (m : Model) : Prop := m.v 13 = m.v 74
def b952 (m : Model) : Prop := m.v 13 ≤ m.v 74
def b953 (m : Model) : Prop := m.v 74 ≤ m.v 13
def b954 (m : Model) : Prop := m.outer 181
def b955 (m : Model) : Prop := m.v 20 ≤ m.v 123
def b956 (m : Model) : Prop := m.v 123 ≤ m.v 20
def b957 (m : Model) : Prop := m.v 41 ≤ m.v 180
def b958 (m : Model) : Prop := m.v 180 ≤ m.v 41
def b959 (m : Model) : Prop := m.v 20 = m.v 123
def b960 (m : Model) : Prop := m.v 41 = m.v 180
def b961 (m : Model) : Prop := m.v 10 = m.v 90
def b962 (m : Model) : Prop := m.v 10 ≤ m.v 90
def b963 (m : Model) : Prop := m.v 90 ≤ m.v 10
def b964 (m : Model) : Prop := m.v 17 ≤ m.v 139
def b965 (m : Model) : Prop := m.v 139 ≤ m.v 17
def b966 (m : Model) : Prop := m.v 25 ≤ m.v 237
def b967 (m : Model) : Prop := m.v 237 ≤ m.v 25
def b968 (m : Model) : Prop := m.v 17 = m.v 139
def b969 (m : Model) : Prop := m.v 25 = m.v 237
def b970 (m : Model) : Prop := m.v 12 = m.v 76
def b971 (m : Model) : Prop := m.v 12 ≤ m.v 76
def b972 (m : Model) : Prop := m.v 76 ≤ m.v 12
def b973 (m : Model) : Prop := m.v 19 ≤ m.v 125
def b974 (m : Model) : Prop := m.v 125 ≤ m.v 19
def b975 (m : Model) : Prop := m.v 33 ≤ m.v 181
def b976 (m : Model) : Prop := m.v 181 ≤ m.v 33
def b977 (m : Model) : Prop := m.v 19 = m.v 125
def b978 (m : Model) : Prop := m.v 33 = m.v 181
def b979 (m : Model) : Prop := m.v 13 = m.v 75
def b980 (m : Model) : Prop := m.v 13 ≤ m.v 75
def b981 (m : Model) : Prop := m.v 75 ≤ m.v 13
def b982 (m : Model) : Prop := m.outer 188
def b983 (m : Model) : Prop := m.v 20 ≤ m.v 124
def b984 (m : Model) : Prop := m.v 124 ≤ m.v 20
def b985 (m : Model) : Prop := m.v 34 ≤ m.v 180
def b986 (m : Model) : Prop := m.v 180 ≤ m.v 34
def b987 (m : Model) : Prop := m.v 20 = m.v 124
def b988 (m : Model) : Prop := m.v 34 = m.v 180
def b989 (m : Model) : Prop := m.v 11 = m.v 90
def b990 (m : Model) : Prop := m.v 11 ≤ m.v 90
def b991 (m : Model) : Prop := m.v 90 ≤ m.v 11
def b992 (m : Model) : Prop := m.v 18 ≤ m.v 139
def b993 (m : Model) : Prop := m.v 139 ≤ m.v 18
def b994 (m : Model) : Prop := m.v 25 ≤ m.v 188
def b995 (m : Model) : Prop := m.v 188 ≤ m.v 25
def b996 (m : Model) : Prop := m.v 18 = m.v 139
def b997 (m : Model) : Prop := m.v 25 = m.v 188
def b998 (m : Model) : Prop := m.v 12 = m.v 83
def b999 (m : Model) : Prop := m.v 12 ≤ m.v 83
def b1000 (m : Model) : Prop := m.v 83 ≤ m.v 12
def b1001 (m : Model) : Prop := m.v 19 ≤ m.v 132
def b1002 (m : Model) : Prop := m.v 132 ≤ m.v 19
def b1003 (m : Model) : Prop := m.v 26 ≤ m.v 181
def b1004 (m : Model) : Prop := m.v 181 ≤ m.v 26
def b1005 (m : Model) : Prop := m.v 19 = m.v 132
def b1006 (m : Model) : Prop := m.v 26 = m.v 181
def b1007 (m : Model) : Prop := m.v 13 = m.v 82
def b1008 (m : Model) : Prop := m.v 13 ≤ m.v 82
def b1009 (m : Model) : Prop := m.v 82 ≤ m.v 13
def b1010 (m : Model) : Prop := m.outer 237
def b1011 (m : Model) : Prop := m.v 20 ≤ m.v 131
def b1012 (m : Model) : Prop := m.v 131 ≤ m.v 20
def b1013 (m : Model) : Prop := m.v 27 ≤ m.v 180
def b1014 (m : Model) : Prop := m.v 180 ≤ m.v 27
def b1015 (m : Model) : Prop := m.v 20 = m.v 131
def b1016 (m : Model) : Prop := m.v 27 = m.v 180
def b1017 (m : Model) : Prop := m.v 9 = m.v 25
def b1018 (m : Model) : Prop := m.v 9 ≤ m.v 25
def b1019 (m : Model) : Prop := m.v 25 ≤ m.v 9
def b1020 (m : Model) : Prop := m.v 68 ≤ m.v 180
def b1021 (m : Model) : Prop := m.v 180 ≤ m.v 68
def b1022 (m : Model) : Prop := m.v 69 ≤ m.v 181
def b1023 (m : Model) : Prop := m.v 181 ≤ m.v 69
def b1024 (m : Model) : Prop := m.v 68 = m.v 180
def b1025 (m : Model) : Prop := m.v 69 = m.v 181
def b1026 (m : Model) : Prop := m.v 10 = m.v 18
def b1027 (m : Model) : Prop := m.v 10 ≤ m.v 18
def b1028 (m : Model) : Prop := m.v 18 ≤ m.v 10
def b1029 (m : Model) : Prop := m.v 75 ≤ m.v 131
def b1030 (m : Model) : Prop := m.v 131 ≤ m.v 75
def b1031 (m : Model) : Prop := m.v 76 ≤ m.v 132
def b1032 (m : Model) : Prop := m.v 132 ≤ m.v 76
def b1033 (m : Model) : Prop := m.v 75 = m.v 131
def b1034 (m : Model) : Prop := m.v 76 = m.v 132
def b1035 (m : Model) : Prop := m.v 11 = m.v 17
def b1036 (m : Model) : Prop := m.v 11 ≤ m.v 17
def b1037 (m : Model) : Prop := m.v 17 ≤ m.v 11
def b1038 (m : Model) : Prop := m.outer 466
def b1039 (m : Model) : Prop := m.v 82 ≤ m.v 124
def b1040 (m : Model) : Prop := m.v 124 ≤ m.v 82
def b1041 (m : Model) : Prop := m.v 83 ≤ m.v 125
def b1042 (m : Model) : Prop := m.v 125 ≤ m.v 83
def b1043 (m : Model) : Prop := m.v 82 = m.v 124
def b1044 (m : Model) : Prop := m.v 83 = m.v 125
def b1045 (m : Model) : Prop := m.v 9 = m.v 26
def b1046 (m : Model) : Prop := m.v 9 ≤ m.v 26
def b1047 (m : Model) : Prop := m.v 26 ≤ m.v 9
def b1048 (m : Model) : Prop := m.v 67 ≤ m.v 180
def b1049 (m : Model) : Prop := m.v 180 ≤ m.v 67
def b1050 (m : Model) : Prop := m.v 69 ≤ m.v 188
def b1051 (m : Model) : Prop := m.v 188 ≤ m.v 69
def b1052 (m : Model) : Prop := m.v 67 = m.v 180
def b1053 (m : Model) : Prop := m.v 69 = m.v 188
def b1054 (m : Model) : Prop := m.v 10 = m.v 19
def b1055 (m : Model) : Prop := m.v 10 ≤ m.v 19
def b1056 (m : Model) : Prop := m.v 19 ≤ m.v 10
def b1057 (m : Model) : Prop := m.v 74 ≤ m.v 131
def b1058 (m : Model) : Prop := m.v 131 ≤ m.v 74
def b1059 (m : Model) : Prop := m.v 76 ≤ m.v 139
def b1060 (m : Model) : Prop := m.v 139 ≤ m.v 76
def b1061 (m : Model) : Prop := m.v 74 = m.v 131
def b1062 (m : Model) : Prop := m.v 76 = m.v 139
def b1063 (m : Model) : Prop := m.v 12 = m.v 17
def b1064 (m : Model) : Prop := m.v 12 ≤ m.v 17
def b1065 (m : Model) : Prop := m.v 17 ≤ m.v 12
def b1066 (m : Model) : Prop := m.outer 467
def b1067 (m : Model) : Prop := m.v 82 ≤ m.v 123
def b1068 (m : Model) : Prop := m.v 123 ≤ m.v 82
def b1069 (m : Model) : Prop := m.v 90 ≤ m.v 125
def b1070 (m : Model) : Prop := m.v 125 ≤ m.v 90
def b1071 (m : Model) : Prop := m.v 82 = m.v 123
def b1072 (m : Model) : Prop := m.v 90 = m.v 125
def b1073 (m : Model) : Prop := m.v 9 = m.v 27
def b1074 (m : Model) : Prop := m.v 9 ≤ m.v 27
def b1075 (m : Model) : Prop := m.v 27 ≤ m.v 9
def b1076 (m : Model) : Prop := m.v 67 ≤ m.v 181
def b1077 (m : Model) : Prop := m.v 181 ≤ m.v 67
def b1079 (m : Model) : Prop := m.v 188 ≤ m.v 68
def b1080 (m : Model) : Prop := m.v 67 = m.v 181
def b1081 (m : Model) : Prop := m.v 68 = m.v 188
def b1082 (m : Model) : Prop := m.v 10 = m.v 20
def b1083 (m : Model) : Prop := m.v 10 ≤ m.v 20
def b1084 (m : Model) : Prop := m.v 20 ≤ m.v 10
def b1085 (m : Model) : Prop := m.v 74 ≤ m.v 132
def b1086 (m : Model) : Prop := m.v 132 ≤ m.v 74
def b1087 (m : Model) : Prop := m.v 75 ≤ m.v 139
def b1088 (m : Model) : Prop := m.v 139 ≤ m.v 75
def b1089 (m : Model) : Prop := m.v 74 = m.v 132
def b1090 (m : Model) : Prop := m.v 75 = m.v 139
def b1091 (m : Model) : Prop := m.v 13 = m.v 17
def b1092 (m : Model) : Prop := m.v 13 ≤ m.v 17
def b1093 (m : Model) : Prop := m.v 17 ≤ m.v 13
def b1094 (m : Model) : Prop := m.outer 468
def b1095 (m : Model) : Prop := m.v 83 ≤ m.v 123
def b1096 (m : Model) : Prop := m.v 123 ≤ m.v 83
def b1097 (m : Model) : Prop := m.v 90 ≤ m.v 124
def b1098 (m : Model) : Prop := m.v 124 ≤ m.v 90
def b1099 (m : Model) : Prop := m.v 83 = m.v 123
def b1100 (m : Model) : Prop := m.v 90 = m.v 124
def b1101 (m : Model) : Prop := m.v 9 = m.v 33
def b1102 (m : Model) : Prop := m.v 9 ≤ m.v 33
def b1103 (m : Model) : Prop := m.v 33 ≤ m.v 9
def b1104 (m : Model) : Prop := m.v 66 ≤ m.v 180
def b1105 (m : Model) : Prop := m.v 180 ≤ m.v 66
def b1106 (m : Model) : Prop := m.v 69 ≤ m.v 237
def b1107 (m : Model) : Prop := m.v 237 ≤ m.v 69
def b1108 (m : Model) : Prop := m.v 66 = m.v 180
def b1109 (m : Model) : Prop := m.v 69 = m.v 237
def b1110 (m : Model) : Prop := m.v 11 = m.v 19
def b1111 (m : Model) : Prop := m.v 11 ≤ m.v 19
def b1112 (m : Model) : Prop := m.v 19 ≤ m.v 11
def b1113 (m : Model) : Prop := m.v 74 ≤ m.v 124
def b1114 (m : Model) : Prop := m.v 124 ≤ m.v 74
def b1115 (m : Model) : Prop := m.v 83 ≤ m.v 139
def b1116 (m : Model) : Prop := m.v 139 ≤ m.v 83
def b1117 (m : Model) : Prop := m.v 74 = m.v 124
def b1118 (m : Model) : Prop := m.v 83 = m.v 139
def b1119 (m : Model) : Prop := m.v 12 = m.v 18
def b1120 (m : Model) : Prop := m.v 12 ≤ m.v 18
def b1121 (m : Model) : Prop := m.v 18 ≤ m.v 12
def b1122 (m : Model) : Prop := m.outer 474
def b1123 (m : Model) : Prop := m.v 75 ≤ m.v 123
def b1124 (m : Model) : Prop := m.v 123 ≤ m.v 75
def b1125 (m : Model) : Prop := m.v 90 ≤ m.v 132
def b1126 (m : Model) : Prop := m.v 132 ≤ m.v 90
def b1127 (m : Model) : Prop := m.v 75 = m.v 123
def b1128 (m : Model) : Prop := m.v 90 = m.v 132
def b1129 (m : Model) : Prop := m.v 9 = m.v 34
def b1130 (m : Model) : Prop := m.v 9 ≤ m.v 34
def b1131 (m : Model) : Prop := m.v 34 ≤ m.v 9
def b1132 (m : Model) : Prop := m.v 66 ≤ m.v 181
def b1133 (m : Model) : Prop := m.v 181 ≤ m.v 66
def b1135 (m : Model) : Prop := m.v 237 ≤ m.v 68
def b1136 (m : Model) : Prop := m.v 66 = m.v 181
def b1137 (m : Model) : Prop := m.v 68 = m.v 237
def b1138 (m : Model) : Prop := m.v 11 = m.v 20
def b1139 (m : Model) : Prop := m.v 11 ≤ m.v 20
def b1140 (m : Model) : Prop := m.v 20 ≤ m.v 11
def b1141 (m : Model) : Prop := m.v 74 ≤ m.v 125
def b1142 (m : Model) : Prop := m.v 125 ≤ m.v 74
def b1143 (m : Model) : Prop := m.v 82 ≤ m.v 139
def b1144 (m : Model) : Prop := m.v 139 ≤ m.v 82
def b1145 (m : Model) : Prop := m.v 74 = m.v 125
def b1146 (m : Model) : Prop := m.v 82 = m.v 139
def b1147 (m : Model) : Prop := m.v 13 = m.v 18
def b1148 (m : Model) : Prop := m.v 13 ≤ m.v 18
def b1149 (m : Model) : Prop := m.v 18 ≤ m.v 13
def b1150 (m : Model) : Prop := m.outer 475
def b1151 (m : Model) : Prop := m.v 76 ≤ m.v 123
def b1152 (m : Model) : Prop := m.v 123 ≤ m.v 76
def b1153 (m : Model) : Prop := m.v 90 ≤ m.v 131
def b1154 (m : Model) : Prop := m.v 131 ≤ m.v 90
def b1155 (m : Model) : Prop := m.v 76 = m.v 123
def b1156 (m : Model) : Prop := m.v 90 = m.v 131
def b1157 (m : Model) : Prop := m.v 9 = m.v 41
def b1158 (m : Model) : Prop := m.v 9 ≤ m.v 41
def b1159 (m : Model) : Prop := m.v 41 ≤ m.v 9
def b1160 (m : Model) : Prop := m.v 66 ≤ m.v 188
def b1161 (m : Model) : Prop := m.v 188 ≤ m.v 66
def b1163 (m : Model) : Prop := m.v 237 ≤ m.v 67
def b1164 (m : Model) : Prop := m.v 66 = m.v 188
def b1165 (m : Model) : Prop := m.v 67 = m.v 237
def b1166 (m : Model) : Prop := m.v 12 = m.v 20
def b1167 (m : Model) : Prop := m.v 12 ≤ m.v 20
def b1168 (m : Model) : Prop := m.v 20 ≤ m.v 12
def b1169 (m : Model) : Prop := m.v 75 ≤ m.v 125
def b1170 (m : Model) : Prop := m.v 125 ≤ m.v 75
def b1171 (m : Model) : Prop := m.v 82 ≤ m.v 132
def b1172 (m : Model) : Prop := m.v 132 ≤ m.v 82
def b1173 (m : Model) : Prop := m.v 75 = m.v 125
def b1174 (m : Model) : Prop := m.v 82 = m.v 132
def b1175 (m : Model) : Prop := m.v 13 = m.v 19
def b1176 (m : Model) : Prop := m.v 13 ≤ m.v 19
def b1177 (m : Model) : Prop := m.v 19 ≤ m.v 13
def b1178 (m : Model) : Prop := m.outer 482
def b1179 (m : Model) : Prop := m.v 76 ≤ m.v 124
def b1180 (m : Model) : Prop := m.v 124 ≤ m.v 76
def b1181 (m : Model) : Prop := m.v 83 ≤ m.v 131
def b1182 (m : Model) : Prop := m.v 131 ≤ m.v 83
def b1183 (m : Model) : Prop := m.v 76 = m.v 124
def b1184 (m : Model) : Prop := m.v 83 = m.v 131
def b1185 (m : Model) : Prop := m.v 10 = m.v 33
def b1186 (m : Model) : Prop := m.v 10 ≤ m.v 33
def b1187 (m : Model) : Prop := m.v 33 ≤ m.v 10
def b1188 (m : Model) : Prop := m.v 66 ≤ m.v 131
def b1189 (m : Model) : Prop := m.v 131 ≤ m.v 66
def b1190 (m : Model) : Prop := m.v 76 ≤ m.v 237
def b1191 (m : Model) : Prop := m.v 237 ≤ m.v 76
def b1192 (m : Model) : Prop := m.v 66 = m.v 131
def b1193 (m : Model) : Prop := m.v 76 = m.v 237
def b1194 (m : Model) : Prop := m.v 11 = m.v 26
def b1195 (m : Model) : Prop := m.v 11 ≤ m.v 26
def b1196 (m : Model) : Prop := m.v 26 ≤ m.v 11
def b1197 (m : Model) : Prop := m.v 67 ≤ m.v 124
def b1198 (m : Model) : Prop := m.v 124 ≤ m.v 67
def b1199 (m : Model) : Prop := m.v 83 ≤ m.v 188
def b1200 (m : Model) : Prop := m.v 188 ≤ m.v 83
def b1201 (m : Model) : Prop := m.v 67 = m.v 124
def b1202 (m : Model) : Prop := m.v 83 = m.v 188
def b1203 (m : Model) : Prop := m.v 12 = m.v 25
def b1204 (m : Model) : Prop := m.v 12 ≤ m.v 25
def b1205 (m : Model) : Prop := m.v 25 ≤ m.v 12
def b1206 (m : Model) : Prop := m.outer 523
def b1207 (m : Model) : Prop := m.v 68 ≤ m.v 123
def b1208 (m : Model) : Prop := m.v 123 ≤ m.v 68
def b1209 (m : Model) : Prop := m.v 90 ≤ m.v 181
def b1210 (m : Model) : Prop := m.v 181 ≤ m.v 90
def b1211 (m : Model) : Prop := m.v 68 = m.v 123
def b1212 (m : Model) : Prop := m.v 90 = m.v 181
def b1213 (m : Model) : Prop := m.v 10 = m.v 34
def b1214 (m : Model) : Prop := m.v 10 ≤ m.v 34
def b1215 (m : Model) : Prop := m.v 34 ≤ m.v 10
def b1216 (m : Model) : Prop := m.v 66 ≤ m.v 132
def b1217 (m : Model) : Prop := m.v 132 ≤ m.v 66
def b1218 (m : Model) : Prop := m.v 75 ≤ m.v 237
def b1219 (m : Model) : Prop := m.v 237 ≤ m.v 75
def b1220 (m : Model) : Prop := m.v 66 = m.v 132
def b1221 (m : Model) : Prop := m.v 75 = m.v 237
def b1222 (m : Model) : Prop := m.v 11 = m.v 27
def b1223 (m : Model) : Prop := m.v 11 ≤ m.v 27
def b1224 (m : Model) : Prop := m.v 27 ≤ m.v 11
def b1225 (m : Model) : Prop := m.v 67 ≤ m.v 125
def b1226 (m : Model) : Prop := m.v 125 ≤ m.v 67
def b1227 (m : Model) : Prop := m.v 82 ≤ m.v 188
def b1228 (m : Model) : Prop := m.v 188 ≤ m.v 82
def b1229 (m : Model) : Prop := m.v 67 = m.v 125
def b1230 (m : Model) : Prop := m.v 82 = m.v 188
def b1231 (m : Model) : Prop := m.v 13 = m.v 25
def b1232 (m : Model) : Prop := m.v 13 ≤ m.v 25
def b1233 (m : Model) : Prop := m.v 25 ≤ m.v 13
def b1234 (m : Model) : Prop := m.outer 524
def b1235 (m : Model) : Prop := m.v 69 ≤ m.v 123
def b1236 (m : Model) : Prop := m.v 123 ≤ m.v 69
def b1237 (m : Model) : Prop := m.v 90 ≤ m.v 180
def b1238 (m : Model) : Prop := m.v 180 ≤ m.v 90
def b1239 (m : Model) : Prop := m.v 69 = m.v 123
def b1240 (m : Model) : Prop := m.v 90 = m.v 180
def b1241 (m : Model) : Prop := m.v 10 = m.v 41
def b1242 (m : Model) : Prop := m.v 10 ≤ m.v 41
def b1243 (m : Model) : Prop := m.v 41 ≤ m.v 10
def b1244 (m : Model) : Prop := m.v 66 ≤ m.v 139
def b1245 (m : Model) : Prop := m.v 139 ≤ m.v 66
def b1246 (m : Model) : Prop := m.v 74 ≤ m.v 237
def b1247 (m : Model) : Prop := m.v 237 ≤ m.v 74
def b1248 (m : Model) : Prop := m.v 66 = m.v 139
def b1249 (m : Model) : Prop := m.v 74 = m.v 237
def b1250 (m : Model) : Prop := m.v 12 = m.v 27
def b1251 (m : Model) : Prop := m.v 12 ≤ m.v 27
def b1252 (m : Model) : Prop := m.v 27 ≤ m.v 12
def b1253 (m : Model) : Prop := m.v 68 ≤ m.v 125
def b1254 (m : Model) : Prop := m.v 125 ≤ m.v 68
def b1255 (m : Model) : Prop := m.v 82 ≤ m.v 181
def b1256 (m : Model) : Prop := m.v 181 ≤ m.v 82
def b1257 (m : Model) : Prop := m.v 68 = m.v 125
def b1258 (m : Model) : Prop := m.v 82 = m.v 181
def b1259 (m : Model) : Prop := m.v 13 = m.v 26
def b1260 (m : Model) : Prop := m.v 13 ≤ m.v 26
def b1261 (m : Model) : Prop := m.v 26 ≤ m.v 13
def b1262 (m : Model) : Prop := m.outer 531
def b1263 (m : Model) : Prop := m.v 69 ≤ m.v 124
def b1264 (m : Model) : Prop := m.v 124 ≤ m.v 69
def b1265 (m : Model) : Prop := m.v 83 ≤ m.v 180
def b1266 (m : Model) : Prop := m.v 180 ≤ m.v 83
def b1267 (m : Model) : Prop := m.v 69 = m.v 124
def b1268 (m : Model) : Prop := m.v 83 = m.v 180
def b1269 (m : Model) : Prop := m.v 11 = m.v 41
def b1270 (m : Model) : Prop := m.v 11 ≤ m.v 41
def b1271 (m : Model) : Prop := m.v 41 ≤ m.v 11
def b1272 (m : Model) : Prop := m.v 67 ≤ m.v 139
def b1273 (m : Model) : Prop := m.v 139 ≤ m.v 67
def b1274 (m : Model) : Prop := m.v 74 ≤ m.v 188
def b1275 (m : Model) : Prop := m.v 188 ≤ m.v 74
def b1276 (m : Model) : Prop := m.v 67 = m.v 139
def b1277 (m : Model) : Prop := m.v 74 = m.v 188
def b1278 (m : Model) : Prop := m.v 12 = m.v 34
def b1279 (m : Model) : Prop := m.v 12 ≤ m.v 34
def b1280 (m : Model) : Prop := m.v 34 ≤ m.v 12
def b1281 (m : Model) : Prop := m.v 68 ≤ m.v 132
def b1282 (m : Model) : Prop := m.v 132 ≤ m.v 68
def b1283 (m : Model) : Prop := m.v 75 ≤ m.v 181
def b1284 (m : Model) : Prop := m.v 181 ≤ m.v 75
def b1285 (m : Model) : Prop := m.v 68 = m.v 132
def b1286 (m : Model) : Prop := m.v 75 = m.v 181
def b1287 (m : Model) : Prop := m.v 13 = m.v 33
def b1288 (m : Model) : Prop := m.v 13 ≤ m.v 33
def b1289 (m : Model) : Prop := m.v 33 ≤ m.v 13
def b1290 (m : Model) : Prop := m.outer 580
def b1291 (m : Model) : Prop := m.v 69 ≤ m.v 131
def b1292 (m : Model) : Prop := m.v 131 ≤ m.v 69
def b1293 (m : Model) : Prop := m.v 76 ≤ m.v 180
def b1294 (m : Model) : Prop := m.v 180 ≤ m.v 76
def b1295 (m : Model) : Prop := m.v 69 = m.v 131
def b1296 (m : Model) : Prop := m.v 76 = m.v 180
def b1297 (m : Model) : Prop := m.v 17 = m.v 33
def b1298 (m : Model) : Prop := m.v 17 ≤ m.v 33
def b1299 (m : Model) : Prop := m.v 33 ≤ m.v 17
def b1300 (m : Model) : Prop := m.v 66 ≤ m.v 82
def b1301 (m : Model) : Prop := m.v 82 ≤ m.v 66
def b1302 (m : Model) : Prop := m.v 125 ≤ m.v 237
def b1303 (m : Model) : Prop := m.v 237 ≤ m.v 125
def b1304 (m : Model) : Prop := m.v 66 = m.v 82
def b1305 (m : Model) : Prop := m.v 125 = m.v 237
def b1306 (m : Model) : Prop := m.v 18 = m.v 26
def b1307 (m : Model) : Prop := m.v 18 ≤ m.v 26
def b1308 (m : Model) : Prop := m.v 26 ≤ m.v 18
def b1309 (m : Model) : Prop := m.v 67 ≤ m.v 75
def b1310 (m : Model) : Prop := m.v 75 ≤ m.v 67
def b1311 (m : Model) : Prop := m.v 132 ≤ m.v 188
def b1312 (m : Model) : Prop := m.v 188 ≤ m.v 132
def b1313 (m : Model) : Prop := m.v 67 = m.v 75
def b1314 (m : Model) : Prop := m.v 132 = m.v 188
def b1315 (m : Model) : Prop := m.v 19 = m.v 25
def b1316 (m : Model) : Prop := m.v 19 ≤ m.v 25
def b1317 (m : Model) : Prop := m.v 25 ≤ m.v 19
def b1318 (m : Model) : Prop := m.outer 866
def b1319 (m : Model) : Prop := m.v 68 ≤ m.v 74
def b1320 (m : Model) : Prop := m.v 74 ≤ m.v 68
def b1321 (m : Model) : Prop := m.v 139 ≤ m.v 181
def b1322 (m : Model) : Prop := m.v 181 ≤ m.v 139
def b1323 (m : Model) : Prop := m.v 68 = m.v 74
def b1324 (m : Model) : Prop := m.v 139 = m.v 181
def b1325 (m : Model) : Prop := m.v 17 = m.v 34
def b1326 (m : Model) : Prop := m.v 17 ≤ m.v 34
def b1327 (m : Model) : Prop := m.v 34 ≤ m.v 17
def b1328 (m : Model) : Prop := m.v 66 ≤ m.v 83
def b1329 (m : Model) : Prop := m.v 83 ≤ m.v 66
def b1330 (m : Model) : Prop := m.v 124 ≤ m.v 237
def b1331 (m : Model) : Prop := m.v 237 ≤ m.v 124
def b1332 (m : Model) : Prop := m.v 66 = m.v 83
def b1333 (m : Model) : Prop := m.v 124 = m.v 237
def b1334 (m : Model) : Prop := m.v 18 = m.v 27
def b1335 (m : Model) : Prop := m.v 18 ≤ m.v 27
def b1336 (m : Model) : Prop := m.v 27 ≤ m.v 18
def b1337 (m : Model) : Prop := m.v 67 ≤ m.v 76
def b1338 (m : Model) : Prop := m.v 76 ≤ m.v 67
def b1339 (m : Model) : Prop := m.v 131 ≤ m.v 188
def b1340 (m : Model) : Prop := m.v 188 ≤ m.v 131
def b1341 (m : Model) : Prop := m.v 67 = m.v 76
def b1342 (m : Model) : Prop := m.v 131 = m.v 188
def b1343 (m : Model) : Prop := m.v 20 = m.v 25
def b1344 (m : Model) : Prop := m.v 20 ≤ m.v 25
def b1345 (m : Model) : Prop := m.v 25 ≤ m.v 20
def b1346 (m : Model) : Prop := m.outer 867
def b1347 (m : Model) : Prop := m.v 69 ≤ m.v 74
def b1348 (m : Model) : Prop := m.v 74 ≤ m.v 69
def b1349 (m : Model) : Prop := m.v 139 ≤ m.v 180
def b1350 (m : Model) : Prop := m.v 180 ≤ m.v 139
def b1351 (m : Model) : Prop := m.v 69 = m.v 74
def b1352 (m : Model) : Prop := m.v 139 = m.v 180
def b1353 (m : Model) : Prop := m.v 17 = m.v 41
def b1354 (m : Model) : Prop := m.v 17 ≤ m.v 41
def b1355 (m : Model) : Prop := m.v 41 ≤ m.v 17
def b1356 (m : Model) : Prop := m.v 66 ≤ m.v 90
def b1357 (m : Model) : Prop := m.v 90 ≤ m.v 66
def b1358 (m : Model) : Prop := m.v 123 ≤ m.v 237
def b1359 (m : Model) : Prop := m.v 237 ≤ m.v 123
def b1360 (m : Model) : Prop := m.v 66 = m.v 90
def b1361 (m : Model) : Prop := m.v 123 = m.v 237
def b1362 (m : Model) : Prop := m.v 19 = m.v 27
def b1363 (m : Model) : Prop := m.v 19 ≤ m.v 27
def b1364 (m : Model) : Prop := m.v 27 ≤ m.v 19
def b1365 (m : Model) : Prop := m.v 68 ≤ m.v 76
def b1366 (m : Model) : Prop := m.v 76 ≤ m.v 68
def b1367 (m : Model) : Prop := m.v 131 ≤ m.v 181
def b1368 (m : Model) : Prop := m.v 181 ≤ m.v 131
def b1369 (m : Model) : Prop := m.v 68 = m.v 76
def b1370 (m : Model) : Prop := m.v 131 = m.v 181
def b1371 (m : Model) : Prop := m.v 20 = m.v 26
def b1372 (m : Model) : Prop := m.v 20 ≤ m.v 26
def b1373 (m : Model) : Prop := m.v 26 ≤ m.v 20
def b1374 (m : Model) : Prop := m.outer 874
def b1375 (m : Model) : Prop := m.v 69 ≤ m.v 75
def b1376 (m : Model) : Prop := m.v 75 ≤ m.v 69
def b1377 (m : Model) : Prop := m.v 132 ≤ m.v 180
def b1378 (m : Model) : Prop := m.v 180 ≤ m.v 132
def b1379 (m : Model) : Prop := m.v 69 = m.v 75
def b1380 (m : Model) : Prop := m.v 132 = m.v 180
def b1381 (m : Model) : Prop := m.v 18 = m.v 41
def b1382 (m : Model) : Prop := m.v 18 ≤ m.v 41
def b1383 (m : Model) : Prop := m.v 41 ≤ m.v 18
def b1384 (m : Model) : Prop := m.v 67 ≤ m.v 90
def b1385 (m : Model) : Prop := m.v 90 ≤ m.v 67
def b1386 (m : Model) : Prop := m.v 123 ≤ m.v 188
def b1387 (m : Model) : Prop := m.v 188 ≤ m.v 123
def b1388 (m : Model) : Prop := m.v 67 = m.v 90
def b1389 (m : Model) : Prop := m.v 123 = m.v 188
def b1390 (m : Model) : Prop := m.v 19 = m.v 34
def b1391 (m : Model) : Prop := m.v 19 ≤ m.v 34
def b1392 (m : Model) : Prop := m.v 34 ≤ m.v 19
def b1393 (m : Model) : Prop := m.v 68 ≤ m.v 83
def b1394 (m : Model) : Prop := m.v 83 ≤ m.v 68
def b1395 (m : Model) : Prop := m.v 124 ≤ m.v 181
def b1396 (m : Model) : Prop := m.v 181 ≤ m.v 124
def b1397 (m : Model) : Prop := m.v 68 = m.v 83
def b1398 (m : Model) : Prop := m.v 124 = m.v 181
def b1399 (m : Model) : Prop := m.v 20 = m.v 33
def b1400 (m : Model) : Prop := m.v 20 ≤ m.v 33
def b1401 (m : Model) : Prop := m.v 33 ≤ m.v 20
def b1402 (m : Model) : Prop := m.outer 923
def b1403 (m : Model) : Prop := m.v 69 ≤ m.v 82
def b1404 (m : Model) : Prop := m.v 82 ≤ m.v 69
def b1405 (m : Model) : Prop := m.v 125 ≤ m.v 180
def b1406 (m : Model) : Prop := m.v 180 ≤ m.v 125
def b1407 (m : Model) : Prop := m.v 69 = m.v 82
def b1408 (m : Model) : Prop := m.v 125 = m.v 180
def b1409 (m : Model) : Prop := m.v 25 = m.v 41
def b1410 (m : Model) : Prop := m.v 25 ≤ m.v 41
def b1411 (m : Model) : Prop := m.v 41 ≤ m.v 25
def b1412 (m : Model) : Prop := m.v 74 ≤ m.v 90
def b1413 (m : Model) : Prop := m.v 90 ≤ m.v 74
def b1414 (m : Model) : Prop := m.v 123 ≤ m.v 139
def b1415 (m : Model) : Prop := m.v 139 ≤ m.v 123
def b1416 (m : Model) : Prop := m.v 74 = m.v 90
def b1417 (m : Model) : Prop := m.v 123 = m.v 139
def b1418 (m : Model) : Prop := m.v 26 = m.v 34
def b1419 (m : Model) : Prop := m.v 26 ≤ m.v 34
def b1420 (m : Model) : Prop := m.v 34 ≤ m.v 26
def b1421 (m : Model) : Prop := m.v 75 ≤ m.v 83
def b1422 (m : Model) : Prop := m.v 83 ≤ m.v 75
def b1423 (m : Model) : Prop := m.v 124 ≤ m.v 132
def b1424 (m : Model) : Prop := m.v 132 ≤ m.v 124
def b1425 (m : Model) : Prop := m.v 75 = m.v 83
def b1426 (m : Model) : Prop := m.v 124 = m.v 132
def b1427 (m : Model) : Prop := m.v 27 = m.v 33
def b1428 (m : Model) : Prop := m.v 27 ≤ m.v 33
def b1429 (m : Model) : Prop := m.v 33 ≤ m.v 27
def b1430 (m : Model) : Prop := m.outer 1266
def b1431 (m : Model) : Prop := m.v 76 ≤ m.v 82
def b1432 (m : Model) : Prop := m.v 82 ≤ m.v 76
def b1433 (m : Model) : Prop := m.v 125 ≤ m.v 131
def b1434 (m : Model) : Prop := m.v 131 ≤ m.v 125
def b1435 (m : Model) : Prop := m.v 76 = m.v 82
def b1436 (m : Model) : Prop := m.v 125 = m.v 131
def b1437 (m : Model) : Prop := 0 < v1437 m
def b1438 (m : Model) : Prop := 0 < v1438 m
def b1439 (m : Model) : Prop := 0 < v1439 m
def b1440 (m : Model) : Prop := 0 < v1440 m
def b1441 (m : Model) : Prop := 0 < v1441 m
def b1442 (m : Model) : Prop := 0 < v1442 m
def b1444 (m : Model) : Prop := 0 < v1444 m
def b1445 (m : Model) : Prop := 0 < v1445 m
def b1451 (m : Model) : Prop := 0 < v1451 m
def b1452 (m : Model) : Prop := 0 < v1452 m
def b1453 (m : Model) : Prop := 0 < v1453 m
def b1454 (m : Model) : Prop := 0 < v1454 m
def b1455 (m : Model) : Prop := 0 < v1455 m
def b1456 (m : Model) : Prop := 0 < v1456 m
def b1457 (m : Model) : Prop := 0 < v1457 m
def b1458 (m : Model) : Prop := 0 < v1458 m
def b1459 (m : Model) : Prop := 0 < v1459 m
def b1460 (m : Model) : Prop := 0 < v1460 m
def b1461 (m : Model) : Prop := 0 < v1461 m
def b1462 (m : Model) : Prop := 0 < v1462 m
def b1463 (m : Model) : Prop := 0 < v1463 m
def b1464 (m : Model) : Prop := 0 < v1464 m
def b1466 (m : Model) : Prop := 0 < v1466 m
def b1467 (m : Model) : Prop := 0 < v1467 m
def b1468 (m : Model) : Prop := 0 < v1468 m
def b1469 (m : Model) : Prop := 0 < v1469 m
def b1472 (m : Model) : Prop := 0 < v1472 m
def b1473 (m : Model) : Prop := 0 < v1473 m
def b1474 (m : Model) : Prop := 0 < v1474 m
def b1475 (m : Model) : Prop := 0 < v1475 m
def b1476 (m : Model) : Prop := 0 < v1476 m
def b1477 (m : Model) : Prop := 0 < v1477 m
def b1478 (m : Model) : Prop := 0 < v1478 m
def b1480 (m : Model) : Prop := 0 < v1480 m
def b1482 (m : Model) : Prop := 0 < v1482 m
def b1485 (m : Model) : Prop := 0 < v1485 m
def b1486 (m : Model) : Prop := 0 < v1486 m
def b1487 (m : Model) : Prop := 0 < v1487 m
def b1491 (m : Model) : Prop := 0 < v1491 m
def b1492 (m : Model) : Prop := 0 < v1492 m
def b1493 (m : Model) : Prop := 0 < v1493 m
def b1494 (m : Model) : Prop := 0 < v1494 m
def b1495 (m : Model) : Prop := 0 < v1495 m
def b1496 (m : Model) : Prop := 0 < v1496 m
def b1497 (m : Model) : Prop := 0 < v1497 m
def b1498 (m : Model) : Prop := 0 < v1498 m
def b1499 (m : Model) : Prop := 0 < v1499 m
def b1503 (m : Model) : Prop := 0 < v1503 m
def b1504 (m : Model) : Prop := 0 < v1504 m
def b1505 (m : Model) : Prop := 0 < v1505 m
def b1508 (m : Model) : Prop := 0 < v1508 m
def b1510 (m : Model) : Prop := 0 < v1510 m
def b1512 (m : Model) : Prop := 0 < v1512 m
def b1513 (m : Model) : Prop := 0 < v1513 m
def b1514 (m : Model) : Prop := 0 < v1514 m
def b1515 (m : Model) : Prop := 0 < v1515 m
def b1516 (m : Model) : Prop := 0 < v1516 m
def b1517 (m : Model) : Prop := 0 < v1517 m
def b1519 (m : Model) : Prop := 0 < v1519 m
def b1520 (m : Model) : Prop := 0 < v1520 m
def b1521 (m : Model) : Prop := 0 < v1521 m
def b1522 (m : Model) : Prop := 0 < v1522 m
def b1524 (m : Model) : Prop := 0 < v1524 m
def b1525 (m : Model) : Prop := 0 < v1525 m
def b1526 (m : Model) : Prop := 0 < v1526 m
def b1527 (m : Model) : Prop := 0 < v1527 m
def b1528 (m : Model) : Prop := 0 < v1528 m
def b1529 (m : Model) : Prop := 0 < v1529 m
def b1530 (m : Model) : Prop := 0 < v1530 m
def b1531 (m : Model) : Prop := 0 < v1531 m
def b1532 (m : Model) : Prop := 0 < v1532 m
def b1533 (m : Model) : Prop := 0 < v1533 m
def b1534 (m : Model) : Prop := 0 < v1534 m
def b1535 (m : Model) : Prop := 0 < v1535 m
def b1539 (m : Model) : Prop := 0 < v1539 m
def b1540 (m : Model) : Prop := 0 < v1540 m
def b1541 (m : Model) : Prop := 0 < v1541 m
def b1542 (m : Model) : Prop := 0 < v1542 m
def b1543 (m : Model) : Prop := 0 < v1543 m
def b1544 (m : Model) : Prop := 0 < v1544 m
def b1545 (m : Model) : Prop := 0 < v1545 m
def b1547 (m : Model) : Prop := 0 < v1547 m
def b1549 (m : Model) : Prop := 0 < v1549 m
def b1566 (m : Model) : Prop := 0 < v1566 m
def b1567 (m : Model) : Prop := 0 < v1567 m
def b1568 (m : Model) : Prop := 0 < v1568 m
def b1569 (m : Model) : Prop := 0 < v1569 m
def b1570 (m : Model) : Prop := 0 < v1570 m
def b1571 (m : Model) : Prop := 0 < v1571 m
def b1572 (m : Model) : Prop := 0 < v1572 m
def b1573 (m : Model) : Prop := 0 < v1573 m
def b1574 (m : Model) : Prop := 0 < v1574 m
def b1575 (m : Model) : Prop := 0 < v1575 m
def b1577 (m : Model) : Prop := 0 < v1577 m
def b1594 (m : Model) : Prop := 0 < v1594 m
def b1595 (m : Model) : Prop := 0 < v1595 m
def b1596 (m : Model) : Prop := 0 < v1596 m
def b1597 (m : Model) : Prop := 0 < v1597 m
def b1603 (m : Model) : Prop := 0 < v1603 m
def b1604 (m : Model) : Prop := 0 < v1604 m
def b1605 (m : Model) : Prop := 0 < v1605 m
def b1609 (m : Model) : Prop := 0 < v1609 m
def b1612 (m : Model) : Prop := 0 < v1612 m
def b1613 (m : Model) : Prop := 0 < v1613 m
def b1614 (m : Model) : Prop := 0 < v1614 m
def b1635 (m : Model) : Prop := 0 < v1635 m
def b1637 (m : Model) : Prop := 0 < v1637 m
def b1642 (m : Model) : Prop := 0 < v1642 m
def b1644 (m : Model) : Prop := 0 < v1644 m
def b1654 (m : Model) : Prop := 0 < v1654 m
def b1657 (m : Model) : Prop := 0 < v1657 m
def b1659 (m : Model) : Prop := 0 < v1659 m
def b1675 (m : Model) : Prop := 0 < v1675 m
def b1677 (m : Model) : Prop := 0 < v1677 m
def b1683 (m : Model) : Prop := 0 < v1683 m
def b1689 (m : Model) : Prop := 0 < v1689 m
def b1690 (m : Model) : Prop := 0 < v1690 m
def b1692 (m : Model) : Prop := 0 < v1692 m
def b1694 (m : Model) : Prop := 0 < v1694 m
def b1703 (m : Model) : Prop := 0 < v1703 m
def b1714 (m : Model) : Prop := 0 < v1714 m
def b1715 (m : Model) : Prop := 0 < v1715 m
def b1716 (m : Model) : Prop := 0 < v1716 m
def b1717 (m : Model) : Prop := 0 < v1717 m
def b1722 (m : Model) : Prop := 0 < v1722 m
def b1723 (m : Model) : Prop := 0 < v1723 m
def b1724 (m : Model) : Prop := 0 < v1724 m
def b1725 (m : Model) : Prop := 0 < v1725 m
def b1729 (m : Model) : Prop := 0 < v1729 m
def b1730 (m : Model) : Prop := 0 < v1730 m
def b1731 (m : Model) : Prop := 0 < v1731 m
def b1754 (m : Model) : Prop := 0 < v1754 m
def b1755 (m : Model) : Prop := 0 < v1755 m
def b1756 (m : Model) : Prop := 0 < v1756 m
def b1762 (m : Model) : Prop := 0 < v1762 m
def b1764 (m : Model) : Prop := 0 < v1764 m
def b1770 (m : Model) : Prop := 0 < v1770 m
def b1777 (m : Model) : Prop := 0 < v1777 m
def b1783 (m : Model) : Prop := 0 < v1783 m
def b1787 (m : Model) : Prop := 0 < v1787 m
def b1794 (m : Model) : Prop := 0 < v1794 m
def b1795 (m : Model) : Prop := 0 < v1795 m
def b1796 (m : Model) : Prop := 0 < v1796 m
def b1810 (m : Model) : Prop := 0 < v1810 m
def b1817 (m : Model) : Prop := 0 < v1817 m
def b1831 (m : Model) : Prop := 0 < v1831 m
def b1835 (m : Model) : Prop := 0 < v1835 m
def b1839 (m : Model) : Prop := 0 < v1839 m
def b1841 (m : Model) : Prop := 0 < v1841 m
def b1842 (m : Model) : Prop := 0 < v1842 m
def b1843 (m : Model) : Prop := 0 < v1843 m
def b1844 (m : Model) : Prop := 0 < v1844 m
def b1846 (m : Model) : Prop := 0 < v1846 m
def b1850 (m : Model) : Prop := 0 < v1850 m
def b1851 (m : Model) : Prop := 0 < v1851 m
def b1853 (m : Model) : Prop := 0 < v1853 m
def b1857 (m : Model) : Prop := 0 < v1857 m
def b1863 (m : Model) : Prop := 0 < v1863 m
def b1865 (m : Model) : Prop := 0 < v1865 m
def b1866 (m : Model) : Prop := 0 < v1866 m
def b1867 (m : Model) : Prop := 0 < v1867 m
def b1869 (m : Model) : Prop := 0 < v1869 m
def b1871 (m : Model) : Prop := 0 < v1871 m
def b1874 (m : Model) : Prop := 0 < v1874 m
def b1875 (m : Model) : Prop := 0 < v1875 m
def b1876 (m : Model) : Prop := 0 < v1876 m
def b1878 (m : Model) : Prop := 0 < v1878 m
def b1879 (m : Model) : Prop := 0 < v1879 m
def b1880 (m : Model) : Prop := 0 < v1880 m
def b1881 (m : Model) : Prop := 0 < v1881 m
def b1882 (m : Model) : Prop := 0 < v1882 m
def b1884 (m : Model) : Prop := 0 < v1884 m
def b1890 (m : Model) : Prop := 0 < v1890 m
def b1891 (m : Model) : Prop := 0 < v1891 m
def b1896 (m : Model) : Prop := 0 < v1896 m
def b1897 (m : Model) : Prop := 0 < v1897 m
def b1901 (m : Model) : Prop := 0 < v1901 m
def b1903 (m : Model) : Prop := 0 < v1903 m
def b1906 (m : Model) : Prop := 0 < v1906 m
def b1907 (m : Model) : Prop := 0 < v1907 m
def b1908 (m : Model) : Prop := 0 < v1908 m
def b1909 (m : Model) : Prop := 0 < v1909 m
def b1910 (m : Model) : Prop := 0 < v1910 m
def b1911 (m : Model) : Prop := 0 < v1911 m
def b1913 (m : Model) : Prop := 0 < v1913 m
def b1914 (m : Model) : Prop := 0 < v1914 m
def b1915 (m : Model) : Prop := 0 < v1915 m
def b1916 (m : Model) : Prop := 0 < v1916 m
def b1918 (m : Model) : Prop := 0 < v1918 m
def b1919 (m : Model) : Prop := 0 < v1919 m
def b1920 (m : Model) : Prop := 0 < v1920 m
def b1921 (m : Model) : Prop := 0 < v1921 m
def b1922 (m : Model) : Prop := 0 < v1922 m
def b1923 (m : Model) : Prop := 0 < v1923 m
def b1924 (m : Model) : Prop := 0 < v1924 m
def b1925 (m : Model) : Prop := 0 < v1925 m
def b1926 (m : Model) : Prop := 0 < v1926 m
def b1927 (m : Model) : Prop := 0 < v1927 m
def b1928 (m : Model) : Prop := 0 < v1928 m
def b1929 (m : Model) : Prop := 0 < v1929 m
def b1936 (m : Model) : Prop := 0 < v1936 m
def b1937 (m : Model) : Prop := 0 < v1937 m
def b1939 (m : Model) : Prop := 0 < v1939 m
def b1942 (m : Model) : Prop := 0 < v1942 m
def b1943 (m : Model) : Prop := 0 < v1943 m
def b1944 (m : Model) : Prop := 0 < v1944 m
def b1946 (m : Model) : Prop := 0 < v1946 m
def b1947 (m : Model) : Prop := 0 < v1947 m
def b1948 (m : Model) : Prop := 0 < v1948 m
def b1949 (m : Model) : Prop := 0 < v1949 m
def b1954 (m : Model) : Prop := 0 < v1954 m
def b1956 (m : Model) : Prop := 0 < v1956 m
def b1957 (m : Model) : Prop := 0 < v1957 m
def b1966 (m : Model) : Prop := 0 < v1966 m
def b1968 (m : Model) : Prop := 0 < v1968 m
def b1987 (m : Model) : Prop := 0 < v1987 m
def b1989 (m : Model) : Prop := 0 < v1989 m
def b1999 (m : Model) : Prop := 0 < v1999 m
def b2004 (m : Model) : Prop := 0 < v2004 m
def b2007 (m : Model) : Prop := 0 < v2007 m
def b2008 (m : Model) : Prop := 0 < v2008 m
def b2010 (m : Model) : Prop := 0 < v2010 m
def b2011 (m : Model) : Prop := 0 < v2011 m
def b2029 (m : Model) : Prop := 0 < v2029 m
def b2031 (m : Model) : Prop := 0 < v2031 m
def b2034 (m : Model) : Prop := 0 < v2034 m
def b2035 (m : Model) : Prop := 0 < v2035 m
def b2036 (m : Model) : Prop := 0 < v2036 m
def b2042 (m : Model) : Prop := 0 < v2042 m
def b2047 (m : Model) : Prop := 0 < v2047 m
def b2048 (m : Model) : Prop := 0 < v2048 m
def b2049 (m : Model) : Prop := 0 < v2049 m
def b2050 (m : Model) : Prop := 0 < v2050 m
def b2051 (m : Model) : Prop := 0 < v2051 m
def b2059 (m : Model) : Prop := 0 < v2059 m
def b2068 (m : Model) : Prop := 0 < v2068 m
def b2070 (m : Model) : Prop := 0 < v2070 m
def b2074 (m : Model) : Prop := 0 < v2074 m
def b2076 (m : Model) : Prop := 0 < v2076 m
def b2078 (m : Model) : Prop := 0 < v2078 m
def b2079 (m : Model) : Prop := 0 < v2079 m
def b2082 (m : Model) : Prop := 0 < v2082 m
def b2084 (m : Model) : Prop := 0 < v2084 m
def b2086 (m : Model) : Prop := 0 < v2086 m
def b2087 (m : Model) : Prop := 0 < v2087 m
def b2088 (m : Model) : Prop := 0 < v2088 m
def b2089 (m : Model) : Prop := 0 < v2089 m
def b2093 (m : Model) : Prop := 0 < v2093 m
def b2095 (m : Model) : Prop := 0 < v2095 m
def b2096 (m : Model) : Prop := 0 < v2096 m
def b2097 (m : Model) : Prop := 0 < v2097 m
def b2102 (m : Model) : Prop := 0 < v2102 m
def b2103 (m : Model) : Prop := 0 < v2103 m
def b2106 (m : Model) : Prop := 0 < v2106 m
def b2107 (m : Model) : Prop := 0 < v2107 m
def b2108 (m : Model) : Prop := 0 < v2108 m
def b2114 (m : Model) : Prop := 0 < v2114 m
def b2115 (m : Model) : Prop := 0 < v2115 m
def b2116 (m : Model) : Prop := 0 < v2116 m
def b2118 (m : Model) : Prop := 0 < v2118 m
def b2119 (m : Model) : Prop := 0 < v2119 m
def b2122 (m : Model) : Prop := 0 < v2122 m
def b2124 (m : Model) : Prop := 0 < v2124 m
def b2129 (m : Model) : Prop := 0 < v2129 m
def b2136 (m : Model) : Prop := 0 < v2136 m
def b2137 (m : Model) : Prop := 0 < v2137 m
def b2139 (m : Model) : Prop := 0 < v2139 m
def b2140 (m : Model) : Prop := 0 < v2140 m
def b2141 (m : Model) : Prop := 0 < v2141 m
def b2144 (m : Model) : Prop := 0 < v2144 m
def b2146 (m : Model) : Prop := 0 < v2146 m
def b2147 (m : Model) : Prop := 0 < v2147 m
def b2148 (m : Model) : Prop := 0 < v2148 m
def b2150 (m : Model) : Prop := 0 < v2150 m
def b2153 (m : Model) : Prop := 0 < v2153 m
def b2154 (m : Model) : Prop := 0 < v2154 m
def b2158 (m : Model) : Prop := 0 < v2158 m
def b2159 (m : Model) : Prop := 0 < v2159 m
def b2162 (m : Model) : Prop := 0 < v2162 m
def b2163 (m : Model) : Prop := 0 < v2163 m
def b2164 (m : Model) : Prop := 0 < v2164 m
def b2165 (m : Model) : Prop := 0 < v2165 m
def b2173 (m : Model) : Prop := 0 < v2173 m
def b2175 (m : Model) : Prop := 0 < v2175 m
def b2176 (m : Model) : Prop := 0 < v2176 m
def b2177 (m : Model) : Prop := 0 < v2177 m
def b2180 (m : Model) : Prop := 0 < v2180 m
def b2182 (m : Model) : Prop := 0 < v2182 m
def b2186 (m : Model) : Prop := 0 < v2186 m
def b2187 (m : Model) : Prop := 0 < v2187 m
def b2188 (m : Model) : Prop := 0 < v2188 m
def b2194 (m : Model) : Prop := 0 < v2194 m
def b2196 (m : Model) : Prop := 0 < v2196 m
def b2198 (m : Model) : Prop := 0 < v2198 m
def b2204 (m : Model) : Prop := 0 < v2204 m
def b2206 (m : Model) : Prop := 0 < v2206 m
def b2208 (m : Model) : Prop := 0 < v2208 m
def b2213 (m : Model) : Prop := 0 < v2213 m
def b2215 (m : Model) : Prop := 0 < v2215 m
def b2216 (m : Model) : Prop := 0 < v2216 m
def b2220 (m : Model) : Prop := 0 < v2220 m
def b2222 (m : Model) : Prop := 0 < v2222 m
def b2224 (m : Model) : Prop := 0 < v2224 m
def b2226 (m : Model) : Prop := 0 < v2226 m
def b2228 (m : Model) : Prop := 0 < v2228 m
def b2230 (m : Model) : Prop := 0 < v2230 m
def b2233 (m : Model) : Prop := 0 < v2233 m
def b2234 (m : Model) : Prop := 0 < v2234 m
def b2236 (m : Model) : Prop := 0 < v2236 m
def b2244 (m : Model) : Prop := 0 < v2244 m
def b2246 (m : Model) : Prop := 0 < v2246 m
def b2248 (m : Model) : Prop := 0 < v2248 m
def b2253 (m : Model) : Prop := 0 < v2253 m
def b2255 (m : Model) : Prop := 0 < v2255 m
def b2262 (m : Model) : Prop := 0 < v2262 m
def b2264 (m : Model) : Prop := 0 < v2264 m
def b2266 (m : Model) : Prop := 0 < v2266 m
def b2273 (m : Model) : Prop := 0 < v2273 m
def b2274 (m : Model) : Prop := 0 < v2274 m
def b2276 (m : Model) : Prop := 0 < v2276 m
def b2295 (m : Model) : Prop := 0 < v2295 m
def b2306 (m : Model) : Prop := 0 < v2306 m
def b2312 (m : Model) : Prop := 0 < v2312 m
def b2313 (m : Model) : Prop := 0 < v2313 m
def b2321 (m : Model) : Prop := 0 < v2321 m
def b2326 (m : Model) : Prop := 0 < v2326 m
def b2332 (m : Model) : Prop := 0 < v2332 m
def b2334 (m : Model) : Prop := 0 < v2334 m
def b2335 (m : Model) : Prop := 0 < v2335 m
def b2342 (m : Model) : Prop := 0 < v2342 m
def b2348 (m : Model) : Prop := 0 < v2348 m
def b2349 (m : Model) : Prop := 0 < v2349 m
def b2359 (m : Model) : Prop := 0 < v2359 m
def b2363 (m : Model) : Prop := 0 < v2363 m
def b2364 (m : Model) : Prop := 0 < v2364 m
def b2366 (m : Model) : Prop := 0 < v2366 m
def b2368 (m : Model) : Prop := 0 < v2368 m
def b2369 (m : Model) : Prop := 0 < v2369 m
def b2370 (m : Model) : Prop := 0 < v2370 m
def b2371 (m : Model) : Prop := 0 < v2371 m
def b2383 (m : Model) : Prop := 0 < v2383 m
def b2387 (m : Model) : Prop := 0 < v2387 m
def b2388 (m : Model) : Prop := 0 < v2388 m
def b2389 (m : Model) : Prop := 0 < v2389 m
def b2394 (m : Model) : Prop := 0 < v2394 m
def b2396 (m : Model) : Prop := 0 < v2396 m
def b2402 (m : Model) : Prop := 0 < v2402 m
def b2404 (m : Model) : Prop := 0 < v2404 m
def b2406 (m : Model) : Prop := 0 < v2406 m
def b2407 (m : Model) : Prop := 0 < v2407 m
def b2408 (m : Model) : Prop := 0 < v2408 m
def b2410 (m : Model) : Prop := 0 < v2410 m
def b2411 (m : Model) : Prop := 0 < v2411 m
def b2423 (m : Model) : Prop := 0 < v2423 m
def b2425 (m : Model) : Prop := 0 < v2425 m
def b2429 (m : Model) : Prop := 0 < v2429 m
def b2434 (m : Model) : Prop := 0 < v2434 m
def b2436 (m : Model) : Prop := 0 < v2436 m
def b2439 (m : Model) : Prop := 0 < v2439 m
def b2442 (m : Model) : Prop := 0 < v2442 m
def b2448 (m : Model) : Prop := 0 < v2448 m
def b2449 (m : Model) : Prop := 0 < v2449 m
def b2450 (m : Model) : Prop := 0 < v2450 m
def b2451 (m : Model) : Prop := 0 < v2451 m
def b2457 (m : Model) : Prop := 0 < v2457 m
def b2459 (m : Model) : Prop := 0 < v2459 m
def b2461 (m : Model) : Prop := 0 < v2461 m
def b2463 (m : Model) : Prop := 0 < v2463 m
def b2467 (m : Model) : Prop := 0 < v2467 m
def b2469 (m : Model) : Prop := 0 < v2469 m
def b2481 (m : Model) : Prop := 0 < v2481 m
def b2482 (m : Model) : Prop := 0 < v2482 m
def b2483 (m : Model) : Prop := 0 < v2483 m
def b2484 (m : Model) : Prop := 0 < v2484 m
def b2486 (m : Model) : Prop := 0 < v2486 m
def b2487 (m : Model) : Prop := 0 < v2487 m
def b2489 (m : Model) : Prop := 0 < v2489 m
def b2490 (m : Model) : Prop := 0 < v2490 m
def b2491 (m : Model) : Prop := 0 < v2491 m
def b2493 (m : Model) : Prop := 0 < v2493 m
def b2495 (m : Model) : Prop := 0 < v2495 m
def b2496 (m : Model) : Prop := 0 < v2496 m
def b2497 (m : Model) : Prop := 0 < v2497 m
def b2502 (m : Model) : Prop := 0 < v2502 m
def b2503 (m : Model) : Prop := 0 < v2503 m
def b2506 (m : Model) : Prop := 0 < v2506 m
def b2509 (m : Model) : Prop := 0 < v2509 m
def b2511 (m : Model) : Prop := 0 < v2511 m
def b2514 (m : Model) : Prop := 0 < v2514 m
def b2516 (m : Model) : Prop := 0 < v2516 m
def b2518 (m : Model) : Prop := 0 < v2518 m
def b2519 (m : Model) : Prop := 0 < v2519 m
def b2522 (m : Model) : Prop := 0 < v2522 m
def b2524 (m : Model) : Prop := 0 < v2524 m
def b2526 (m : Model) : Prop := 0 < v2526 m
def b2527 (m : Model) : Prop := 0 < v2527 m
def b2528 (m : Model) : Prop := 0 < v2528 m
def b2529 (m : Model) : Prop := 0 < v2529 m
def b2530 (m : Model) : Prop := 0 < v2530 m
def b2531 (m : Model) : Prop := 0 < v2531 m
def b2536 (m : Model) : Prop := 0 < v2536 m
def b2537 (m : Model) : Prop := 0 < v2537 m
def b2542 (m : Model) : Prop := 0 < v2542 m
def b2543 (m : Model) : Prop := 0 < v2543 m
def b2546 (m : Model) : Prop := 0 < v2546 m
def b2547 (m : Model) : Prop := 0 < v2547 m
def b2548 (m : Model) : Prop := 0 < v2548 m
def b2549 (m : Model) : Prop := 0 < v2549 m
def b2550 (m : Model) : Prop := 0 < v2550 m
def b2553 (m : Model) : Prop := 0 < v2553 m
def b2558 (m : Model) : Prop := 0 < v2558 m
def b2561 (m : Model) : Prop := 0 < v2561 m
def b2562 (m : Model) : Prop := 0 < v2562 m
def b2563 (m : Model) : Prop := 0 < v2563 m
def b2564 (m : Model) : Prop := 0 < v2564 m
def b2571 (m : Model) : Prop := 0 < v2571 m
def b2573 (m : Model) : Prop := 0 < v2573 m
def b2575 (m : Model) : Prop := 0 < v2575 m
def b2576 (m : Model) : Prop := 0 < v2576 m
def b2577 (m : Model) : Prop := 0 < v2577 m
def b2578 (m : Model) : Prop := 0 < v2578 m
def b2582 (m : Model) : Prop := 0 < v2582 m
def b2586 (m : Model) : Prop := 0 < v2586 m
def b2588 (m : Model) : Prop := 0 < v2588 m
def b2589 (m : Model) : Prop := 0 < v2589 m
def b2594 (m : Model) : Prop := 0 < v2594 m
def b2596 (m : Model) : Prop := 0 < v2596 m
def b2602 (m : Model) : Prop := 0 < v2602 m
def b2604 (m : Model) : Prop := 0 < v2604 m
def b2606 (m : Model) : Prop := 0 < v2606 m
def b2608 (m : Model) : Prop := 0 < v2608 m
def b2609 (m : Model) : Prop := 0 < v2609 m
def b2613 (m : Model) : Prop := 0 < v2613 m
def b2615 (m : Model) : Prop := 0 < v2615 m
def b2618 (m : Model) : Prop := 0 < v2618 m
def b2622 (m : Model) : Prop := 0 < v2622 m
def b2628 (m : Model) : Prop := 0 < v2628 m
def b2638 (m : Model) : Prop := 0 < v2638 m
def b2642 (m : Model) : Prop := 0 < v2642 m
def b2648 (m : Model) : Prop := 0 < v2648 m
def b2653 (m : Model) : Prop := 0 < v2653 m
def b2655 (m : Model) : Prop := 0 < v2655 m
def b2664 (m : Model) : Prop := 0 < v2664 m
def b2673 (m : Model) : Prop := 0 < v2673 m
def b2674 (m : Model) : Prop := 0 < v2674 m
def b2676 (m : Model) : Prop := 0 < v2676 m
def b2682 (m : Model) : Prop := 0 < v2682 m
def b2684 (m : Model) : Prop := 0 < v2684 m
def b2695 (m : Model) : Prop := 0 < v2695 m
def b2702 (m : Model) : Prop := 0 < v2702 m
def b2706 (m : Model) : Prop := 0 < v2706 m
def b2712 (m : Model) : Prop := 0 < v2712 m
def b2713 (m : Model) : Prop := 0 < v2713 m
def b2722 (m : Model) : Prop := 0 < v2722 m
def b2724 (m : Model) : Prop := 0 < v2724 m
def b2744 (m : Model) : Prop := 0 < v2744 m
def b2746 (m : Model) : Prop := 0 < v2746 m
def b2748 (m : Model) : Prop := 0 < v2748 m
def b2749 (m : Model) : Prop := 0 < v2749 m
def b2758 (m : Model) : Prop := 0 < v2758 m
def b2761 (m : Model) : Prop := 0 < v2761 m
def b2762 (m : Model) : Prop := 0 < v2762 m
def b2766 (m : Model) : Prop := 0 < v2766 m
def b2768 (m : Model) : Prop := 0 < v2768 m
def b2769 (m : Model) : Prop := 0 < v2769 m
def b2773 (m : Model) : Prop := 0 < v2773 m
def b2775 (m : Model) : Prop := 0 < v2775 m
def b2776 (m : Model) : Prop := 0 < v2776 m
def b2782 (m : Model) : Prop := 0 < v2782 m
def b2788 (m : Model) : Prop := 0 < v2788 m
def b2789 (m : Model) : Prop := 0 < v2789 m
def b2792 (m : Model) : Prop := 0 < v2792 m
def b2794 (m : Model) : Prop := 0 < v2794 m
def b2796 (m : Model) : Prop := 0 < v2796 m
def b2808 (m : Model) : Prop := 0 < v2808 m
def b2809 (m : Model) : Prop := 0 < v2809 m
def b2816 (m : Model) : Prop := 0 < v2816 m
def b2832 (m : Model) : Prop := 0 < v2832 m
def b2833 (m : Model) : Prop := 0 < v2833 m
def b2834 (m : Model) : Prop := 0 < v2834 m
def b2836 (m : Model) : Prop := 0 < v2836 m
def b2840 (m : Model) : Prop := 0 < v2840 m
def b2841 (m : Model) : Prop := 0 < v2841 m
def b2842 (m : Model) : Prop := 0 < v2842 m
def b2844 (m : Model) : Prop := 0 < v2844 m
def b2846 (m : Model) : Prop := 0 < v2846 m
def b2853 (m : Model) : Prop := 0 < v2853 m
def b2855 (m : Model) : Prop := 0 < v2855 m
def b2872 (m : Model) : Prop := 0 < v2872 m
def b2873 (m : Model) : Prop := 0 < v2873 m
def b2874 (m : Model) : Prop := 0 < v2874 m
def b2876 (m : Model) : Prop := 0 < v2876 m
def b2880 (m : Model) : Prop := 0 < v2880 m
def b2881 (m : Model) : Prop := 0 < v2881 m
def b2882 (m : Model) : Prop := 0 < v2882 m
def b2886 (m : Model) : Prop := 0 < v2886 m
def b2891 (m : Model) : Prop := 0 < v2891 m
def b2892 (m : Model) : Prop := 0 < v2892 m
def b2894 (m : Model) : Prop := 0 < v2894 m
def b2908 (m : Model) : Prop := 0 < v2908 m
def b2926 (m : Model) : Prop := 0 < v2926 m
def b2927 (m : Model) : Prop := 0 < v2927 m
def b2928 (m : Model) : Prop := 0 < v2928 m
def b2929 (m : Model) : Prop := 0 < v2929 m
def b2930 (m : Model) : Prop := 0 < v2930 m
def b2931 (m : Model) : Prop := 0 < v2931 m
def b2932 (m : Model) : Prop := 0 < v2932 m
def b2933 (m : Model) : Prop := 0 < v2933 m
def b2934 (m : Model) : Prop := 0 < v2934 m
def b2935 (m : Model) : Prop := 0 < v2935 m
def b2948 (m : Model) : Prop := 0 < v2948 m
def b2953 (m : Model) : Prop := 0 < v2953 m
def b2954 (m : Model) : Prop := 0 < v2954 m
def b2955 (m : Model) : Prop := 0 < v2955 m
def b2956 (m : Model) : Prop := 0 < v2956 m
def b2957 (m : Model) : Prop := 0 < v2957 m
def b2958 (m : Model) : Prop := 0 < v2958 m
def b2959 (m : Model) : Prop := 0 < v2959 m
def b2960 (m : Model) : Prop := 0 < v2960 m
def b2963 (m : Model) : Prop := 0 < v2963 m
def b2975 (m : Model) : Prop := 0 < v2975 m
def b2976 (m : Model) : Prop := 0 < v2976 m
def b2977 (m : Model) : Prop := 0 < v2977 m
def b2978 (m : Model) : Prop := 0 < v2978 m
def b2979 (m : Model) : Prop := 0 < v2979 m
def b2980 (m : Model) : Prop := 0 < v2980 m
def b3034 (m : Model) : Prop := 0 < v3034 m
def b3035 (m : Model) : Prop := 0 < v3035 m
def b3036 (m : Model) : Prop := 0 < v3036 m
def b3037 (m : Model) : Prop := 0 < v3037 m
def b3038 (m : Model) : Prop := 0 < v3038 m
def b3039 (m : Model) : Prop := 0 < v3039 m
def b3094 (m : Model) : Prop := 0 < v3094 m
def b3095 (m : Model) : Prop := 0 < v3095 m
def b3096 (m : Model) : Prop := 0 < v3096 m
def b3097 (m : Model) : Prop := 0 < v3097 m
def b3098 (m : Model) : Prop := 0 < v3098 m
def b3099 (m : Model) : Prop := 0 < v3099 m
def b3145 (m : Model) : Prop := 0 < v3145 m
def b3155 (m : Model) : Prop := 0 < v3155 m
def b3160 (m : Model) : Prop := 0 < v3160 m
def b3161 (m : Model) : Prop := 0 < v3161 m
def b3162 (m : Model) : Prop := 0 < v3162 m
def b3221 (m : Model) : Prop := 0 < v3221 m
def b3223 (m : Model) : Prop := 0 < v3223 m
def b3225 (m : Model) : Prop := 0 < v3225 m
def b3226 (m : Model) : Prop := 0 < v3226 m
def b3233 (m : Model) : Prop := 0 < v3233 m
def b3234 (m : Model) : Prop := 0 < v3234 m
def b3235 (m : Model) : Prop := 0 < v3235 m
def b3236 (m : Model) : Prop := 0 < v3236 m
def b3237 (m : Model) : Prop := 0 < v3237 m
def b3238 (m : Model) : Prop := 0 < v3238 m
def b3497 (m : Model) : Prop := 0 < v3497 m
def b3499 (m : Model) : Prop := 0 < v3499 m
def b3500 (m : Model) : Prop := 0 < v3500 m
def b3559 (m : Model) : Prop := 0 < v3559 m
def b3562 (m : Model) : Prop := 0 < v3562 m
def b3618 (m : Model) : Prop := 0 < v3618 m
def b3619 (m : Model) : Prop := 0 < v3619 m
def b3620 (m : Model) : Prop := 0 < v3620 m
def b3621 (m : Model) : Prop := 0 < v3621 m
def b3782 (m : Model) : Prop := 0 < v3782 m
def b3783 (m : Model) : Prop := 0 < v3783 m
def b3784 (m : Model) : Prop := 0 < v3784 m
def b3785 (m : Model) : Prop := 0 < v3785 m
def b3786 (m : Model) : Prop := 0 < v3786 m
def b3787 (m : Model) : Prop := 0 < v3787 m
def b3924 (m : Model) : Prop := 0 < v3924 m
def b3925 (m : Model) : Prop := 0 < v3925 m
def b3926 (m : Model) : Prop := 0 < v3926 m
def b3927 (m : Model) : Prop := 0 < v3927 m
def b3928 (m : Model) : Prop := 0 < v3928 m
def b3929 (m : Model) : Prop := 0 < v3929 m
def b3968 (m : Model) : Prop := 0 < v3968 m
def b3969 (m : Model) : Prop := 0 < v3969 m
def b4074 (m : Model) : Prop := 0 < v4074 m
def b4075 (m : Model) : Prop := 0 < v4075 m
def b4076 (m : Model) : Prop := 0 < v4076 m
def b4202 (m : Model) : Prop := 0 < v4202 m
def b4204 (m : Model) : Prop := 0 < v4204 m
def b5077 (m : Model) : Prop := 0 < v5077 m
def b5078 (m : Model) : Prop := 0 < v5078 m
def b5079 (m : Model) : Prop := 0 < v5079 m
def b5080 (m : Model) : Prop := 0 < v5080 m
def b5085 (m : Model) : Prop := 0 < v5085 m
def b5086 (m : Model) : Prop := 0 < v5086 m
def b5087 (m : Model) : Prop := 0 < v5087 m
def b5094 (m : Model) : Prop := 0 < v5094 m
def b5095 (m : Model) : Prop := 0 < v5095 m
def b5150 (m : Model) : Prop := 0 < v5150 m
def b5151 (m : Model) : Prop := 0 < v5151 m
def b5152 (m : Model) : Prop := 0 < v5152 m
def b5153 (m : Model) : Prop := 0 < v5153 m
def b5154 (m : Model) : Prop := 0 < v5154 m
def b5155 (m : Model) : Prop := 0 < v5155 m

end RectangularCircumradii.Signed.SevenMix
