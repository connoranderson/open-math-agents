import SevenMixedTable27M24
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_1_0_24 : Floor4 α 0 1 0 24 3102 :=
  floor4_step 0 1 0 24 3102 0 2481 0 2481 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_0_24) (fun _ => floor_zero _) (fun _ => v0_1_0_23) (fun _ => floor_zero _) (by decide)
theorem v0_1_1_23 : Floor4 α 0 1 1 23 2481 :=
  floor4_step 0 1 1 23 2481 0 1964 2481 1964 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_1_23) (fun _ => v0_1_0_23) (fun _ => v0_1_1_22) (fun _ => floor_zero _) (by decide)
theorem v0_1_2_22 : Floor4 α 0 1 2 22 2083 :=
  floor4_step 0 1 2 22 2083 0 1640 1964 1640 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_2_22) (fun _ => v0_1_1_22) (fun _ => v0_1_2_21) (fun _ => floor_zero _) (by decide)
theorem v0_1_3_21 : Floor4 α 0 1 3 21 1824 :=
  floor4_step 0 1 3 21 1824 0 1434 1640 1434 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_3_21) (fun _ => v0_1_2_21) (fun _ => v0_1_3_20) (fun _ => floor_zero _) (by decide)
theorem v0_1_4_20 : Floor4 α 0 1 4 20 1655 :=
  floor4_step 0 1 4 20 1655 0 1303 1434 1303 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_4_20) (fun _ => v0_1_3_20) (fun _ => v0_1_4_19) (fun _ => floor_zero _) (by decide)
theorem v0_1_5_19 : Floor4 α 0 1 5 19 1543 :=
  floor4_step 0 1 5 19 1543 0 1217 1303 1217 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_5_19) (fun _ => v0_1_4_19) (fun _ => v0_1_5_18) (fun _ => floor_zero _) (by decide)
theorem v0_1_6_18 : Floor4 α 0 1 6 18 1469 :=
  floor4_step 0 1 6 18 1469 0 1161 1217 1161 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_6_18) (fun _ => v0_1_5_18) (fun _ => v0_1_6_17) (fun _ => floor_zero _) (by decide)
theorem v0_1_7_17 : Floor4 α 0 1 7 17 1418 :=
  floor4_step 0 1 7 17 1418 0 1123 1161 1123 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_7_17) (fun _ => v0_1_6_17) (fun _ => v0_1_7_16) (fun _ => floor_zero _) (by decide)
theorem v0_1_8_16 : Floor4 α 0 1 8 16 1383 :=
  floor4_step 0 1 8 16 1383 0 1098 1123 1098 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_8_16) (fun _ => v0_1_7_16) (fun _ => v0_1_8_15) (fun _ => floor_zero _) (by decide)
theorem v0_1_9_15 : Floor4 α 0 1 9 15 1360 :=
  floor4_step 0 1 9 15 1360 0 1082 1098 1082 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_9_15) (fun _ => v0_1_8_15) (fun _ => v0_1_9_14) (fun _ => floor_zero _) (by decide)
theorem v0_1_10_14 : Floor4 α 0 1 10 14 1345 :=
  floor4_step 0 1 10 14 1345 0 1072 1082 1072 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_10_14) (fun _ => v0_1_9_14) (fun _ => v0_1_10_13) (fun _ => floor_zero _) (by decide)
theorem v0_1_11_13 : Floor4 α 0 1 11 13 1336 :=
  floor4_step 0 1 11 13 1336 0 1066 1072 1066 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_11_13) (fun _ => v0_1_10_13) (fun _ => v0_1_11_12) (fun _ => floor_zero _) (by decide)
theorem v0_1_12_12 : Floor4 α 0 1 12 12 1333 :=
  floor4_step 0 1 12 12 1333 0 1064 1066 1066 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_12_12) (fun _ => v0_1_11_12) (fun _ => v0_1_12_11) (fun _ => floor_zero _) (by decide)
theorem v0_1_13_11 : Floor4 α 0 1 13 11 1336 :=
  floor4_step 0 1 13 11 1336 0 1066 1066 1072 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_13_11) (fun _ => v0_1_12_11) (fun _ => v0_1_13_10) (fun _ => floor_zero _) (by decide)
theorem v0_1_14_10 : Floor4 α 0 1 14 10 1345 :=
  floor4_step 0 1 14 10 1345 0 1072 1072 1082 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_14_10) (fun _ => v0_1_13_10) (fun _ => v0_1_14_9) (fun _ => floor_zero _) (by decide)
theorem v0_1_15_9 : Floor4 α 0 1 15 9 1360 :=
  floor4_step 0 1 15 9 1360 0 1082 1082 1098 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_15_9) (fun _ => v0_1_14_9) (fun _ => v0_1_15_8) (fun _ => floor_zero _) (by decide)
theorem v0_1_16_8 : Floor4 α 0 1 16 8 1383 :=
  floor4_step 0 1 16 8 1383 0 1098 1098 1123 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_16_8) (fun _ => v0_1_15_8) (fun _ => v0_1_16_7) (fun _ => floor_zero _) (by decide)
theorem v0_1_17_7 : Floor4 α 0 1 17 7 1418 :=
  floor4_step 0 1 17 7 1418 0 1123 1123 1161 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_17_7) (fun _ => v0_1_16_7) (fun _ => v0_1_17_6) (fun _ => floor_zero _) (by decide)
theorem v0_1_18_6 : Floor4 α 0 1 18 6 1469 :=
  floor4_step 0 1 18 6 1469 0 1161 1161 1217 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_18_6) (fun _ => v0_1_17_6) (fun _ => v0_1_18_5) (fun _ => floor_zero _) (by decide)
theorem v0_1_19_5 : Floor4 α 0 1 19 5 1543 :=
  floor4_step 0 1 19 5 1543 0 1217 1217 1303 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_19_5) (fun _ => v0_1_18_5) (fun _ => v0_1_19_4) (fun _ => floor_zero _) (by decide)
theorem v0_1_20_4 : Floor4 α 0 1 20 4 1655 :=
  floor4_step 0 1 20 4 1655 0 1303 1303 1434 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_20_4) (fun _ => v0_1_19_4) (fun _ => v0_1_20_3) (fun _ => floor_zero _) (by decide)
theorem v0_1_21_3 : Floor4 α 0 1 21 3 1824 :=
  floor4_step 0 1 21 3 1824 0 1434 1434 1640 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_21_3) (fun _ => v0_1_20_3) (fun _ => v0_1_21_2) (fun _ => floor_zero _) (by decide)
theorem v0_1_22_2 : Floor4 α 0 1 22 2 2083 :=
  floor4_step 0 1 22 2 2083 0 1640 1640 1964 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_22_2) (fun _ => v0_1_21_2) (fun _ => v0_1_22_1) (fun _ => floor_zero _) (by decide)
theorem v0_1_23_1 : Floor4 α 0 1 23 1 2481 :=
  floor4_step 0 1 23 1 2481 0 1964 1964 2481 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_23_1) (fun _ => v0_1_22_1) (fun _ => v0_1_23_0) (fun _ => floor_zero _) (by decide)
theorem v0_1_24_0 : Floor4 α 0 1 24 0 3102 :=
  floor4_step 0 1 24 0 3102 0 2481 2481 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_24_0) (fun _ => v0_1_23_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_2_0_23 : Floor4 α 0 2 0 23 3102 :=
  floor4_step 0 2 0 23 3102 0 2481 0 2481 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_0_23) (fun _ => floor_zero _) (fun _ => v0_2_0_22) (fun _ => floor_zero _) (by decide)
theorem v0_2_1_22 : Floor4 α 0 2 1 22 2481 :=
  floor4_step 0 2 1 22 2481 0 1964 2481 1964 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_1_22) (fun _ => v0_2_0_22) (fun _ => v0_2_1_21) (fun _ => floor_zero _) (by decide)
theorem v0_2_2_21 : Floor4 α 0 2 2 21 2083 :=
  floor4_step 0 2 2 21 2083 0 1640 1964 1640 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_2_21) (fun _ => v0_2_1_21) (fun _ => v0_2_2_20) (fun _ => floor_zero _) (by decide)
theorem v0_2_3_20 : Floor4 α 0 2 3 20 1824 :=
  floor4_step 0 2 3 20 1824 0 1434 1640 1434 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_3_20) (fun _ => v0_2_2_20) (fun _ => v0_2_3_19) (fun _ => floor_zero _) (by decide)
theorem v0_2_4_19 : Floor4 α 0 2 4 19 1655 :=
  floor4_step 0 2 4 19 1655 0 1303 1434 1303 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_4_19) (fun _ => v0_2_3_19) (fun _ => v0_2_4_18) (fun _ => floor_zero _) (by decide)
theorem v0_2_5_18 : Floor4 α 0 2 5 18 1543 :=
  floor4_step 0 2 5 18 1543 0 1217 1303 1217 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_5_18) (fun _ => v0_2_4_18) (fun _ => v0_2_5_17) (fun _ => floor_zero _) (by decide)
theorem v0_2_6_17 : Floor4 α 0 2 6 17 1469 :=
  floor4_step 0 2 6 17 1469 0 1161 1217 1161 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_6_17) (fun _ => v0_2_5_17) (fun _ => v0_2_6_16) (fun _ => floor_zero _) (by decide)
theorem v0_2_7_16 : Floor4 α 0 2 7 16 1418 :=
  floor4_step 0 2 7 16 1418 0 1123 1161 1123 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_7_16) (fun _ => v0_2_6_16) (fun _ => v0_2_7_15) (fun _ => floor_zero _) (by decide)
theorem v0_2_8_15 : Floor4 α 0 2 8 15 1383 :=
  floor4_step 0 2 8 15 1383 0 1098 1123 1098 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_8_15) (fun _ => v0_2_7_15) (fun _ => v0_2_8_14) (fun _ => floor_zero _) (by decide)
theorem v0_2_9_14 : Floor4 α 0 2 9 14 1360 :=
  floor4_step 0 2 9 14 1360 0 1082 1098 1082 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_9_14) (fun _ => v0_2_8_14) (fun _ => v0_2_9_13) (fun _ => floor_zero _) (by decide)
theorem v0_2_10_13 : Floor4 α 0 2 10 13 1346 :=
  floor4_step 0 2 10 13 1346 0 1072 1082 1073 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_10_13) (fun _ => v0_2_9_13) (fun _ => v0_2_10_12) (fun _ => floor_zero _) (by decide)
theorem v0_2_11_12 : Floor4 α 0 2 11 12 1339 :=
  floor4_step 0 2 11 12 1339 0 1066 1073 1070 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_11_12) (fun _ => v0_2_10_12) (fun _ => v0_2_11_11) (fun _ => floor_zero _) (by decide)
theorem v0_2_12_11 : Floor4 α 0 2 12 11 1339 :=
  floor4_step 0 2 12 11 1339 0 1066 1070 1073 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_12_11) (fun _ => v0_2_11_11) (fun _ => v0_2_12_10) (fun _ => floor_zero _) (by decide)
theorem v0_2_13_10 : Floor4 α 0 2 13 10 1346 :=
  floor4_step 0 2 13 10 1346 0 1072 1073 1082 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_13_10) (fun _ => v0_2_12_10) (fun _ => v0_2_13_9) (fun _ => floor_zero _) (by decide)
theorem v0_2_14_9 : Floor4 α 0 2 14 9 1360 :=
  floor4_step 0 2 14 9 1360 0 1082 1082 1098 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_14_9) (fun _ => v0_2_13_9) (fun _ => v0_2_14_8) (fun _ => floor_zero _) (by decide)
theorem v0_2_15_8 : Floor4 α 0 2 15 8 1383 :=
  floor4_step 0 2 15 8 1383 0 1098 1098 1123 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_15_8) (fun _ => v0_2_14_8) (fun _ => v0_2_15_7) (fun _ => floor_zero _) (by decide)
theorem v0_2_16_7 : Floor4 α 0 2 16 7 1418 :=
  floor4_step 0 2 16 7 1418 0 1123 1123 1161 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_16_7) (fun _ => v0_2_15_7) (fun _ => v0_2_16_6) (fun _ => floor_zero _) (by decide)
theorem v0_2_17_6 : Floor4 α 0 2 17 6 1469 :=
  floor4_step 0 2 17 6 1469 0 1161 1161 1217 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_17_6) (fun _ => v0_2_16_6) (fun _ => v0_2_17_5) (fun _ => floor_zero _) (by decide)
theorem v0_2_18_5 : Floor4 α 0 2 18 5 1543 :=
  floor4_step 0 2 18 5 1543 0 1217 1217 1303 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_18_5) (fun _ => v0_2_17_5) (fun _ => v0_2_18_4) (fun _ => floor_zero _) (by decide)
theorem v0_2_19_4 : Floor4 α 0 2 19 4 1655 :=
  floor4_step 0 2 19 4 1655 0 1303 1303 1434 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_19_4) (fun _ => v0_2_18_4) (fun _ => v0_2_19_3) (fun _ => floor_zero _) (by decide)
theorem v0_2_20_3 : Floor4 α 0 2 20 3 1824 :=
  floor4_step 0 2 20 3 1824 0 1434 1434 1640 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_20_3) (fun _ => v0_2_19_3) (fun _ => v0_2_20_2) (fun _ => floor_zero _) (by decide)
theorem v0_2_21_2 : Floor4 α 0 2 21 2 2083 :=
  floor4_step 0 2 21 2 2083 0 1640 1640 1964 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_21_2) (fun _ => v0_2_20_2) (fun _ => v0_2_21_1) (fun _ => floor_zero _) (by decide)
theorem v0_2_22_1 : Floor4 α 0 2 22 1 2481 :=
  floor4_step 0 2 22 1 2481 0 1964 1964 2481 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_22_1) (fun _ => v0_2_21_1) (fun _ => v0_2_22_0) (fun _ => floor_zero _) (by decide)
theorem v0_2_23_0 : Floor4 α 0 2 23 0 3102 :=
  floor4_step 0 2 23 0 3102 0 2481 2481 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_23_0) (fun _ => v0_2_22_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_1_0_22 : Floor4 α 1 1 0 22 2956 :=
  floor4_step 1 1 0 22 2956 0 2354 0 2354 2481 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_0_22) (fun _ => floor_zero _) (fun _ => v1_1_0_21) (fun _ => v0_2_0_22) (by decide)
theorem v1_1_1_21 : Floor4 α 1 1 1 21 2354 :=
  floor4_step 1 1 1 21 2354 0 1854 2354 1854 1964 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_1_21) (fun _ => v1_1_0_21) (fun _ => v1_1_1_20) (fun _ => v0_2_1_21) (by decide)
theorem v1_1_2_20 : Floor4 α 1 1 2 20 1968 :=
  floor4_step 1 1 2 20 1968 0 1541 1854 1541 1640 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_2_20) (fun _ => v1_1_1_20) (fun _ => v1_1_2_19) (fun _ => v0_2_2_20) (by decide)
theorem v1_1_3_19 : Floor4 α 1 1 3 19 1718 :=
  floor4_step 1 1 3 19 1718 0 1343 1541 1343 1434 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_3_19) (fun _ => v1_1_2_19) (fun _ => v1_1_3_18) (fun _ => v0_2_3_19) (by decide)
theorem v1_1_4_18 : Floor4 α 1 1 4 18 1556 :=
  floor4_step 1 1 4 18 1556 0 1217 1343 1217 1303 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_4_18) (fun _ => v1_1_3_18) (fun _ => v1_1_4_17) (fun _ => v0_2_4_18) (by decide)
theorem v1_1_5_17 : Floor4 α 1 1 5 17 1448 :=
  floor4_step 1 1 5 17 1448 0 1135 1217 1135 1217 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_5_17) (fun _ => v1_1_4_17) (fun _ => v1_1_5_16) (fun _ => v0_2_5_17) (by decide)
theorem v1_1_6_16 : Floor4 α 1 1 6 16 1375 :=
  floor4_step 1 1 6 16 1375 0 1080 1135 1080 1161 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_6_16) (fun _ => v1_1_5_16) (fun _ => v1_1_6_15) (fun _ => v0_2_6_16) (by decide)
theorem v1_1_7_15 : Floor4 α 1 1 7 15 1327 :=
  floor4_step 1 1 7 15 1327 0 1045 1080 1045 1123 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_7_15) (fun _ => v1_1_6_15) (fun _ => v1_1_7_14) (fun _ => v0_2_7_15) (by decide)
theorem v1_1_8_14 : Floor4 α 1 1 8 14 1294 :=
  floor4_step 1 1 8 14 1294 0 1021 1045 1021 1098 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_8_14) (fun _ => v1_1_7_14) (fun _ => v1_1_8_13) (fun _ => v0_2_8_14) (by decide)
theorem v1_1_9_13 : Floor4 α 1 1 9 13 1273 :=
  floor4_step 1 1 9 13 1273 0 1007 1021 1007 1082 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_9_13) (fun _ => v1_1_8_13) (fun _ => v1_1_9_12) (fun _ => v0_2_9_13) (by decide)
theorem v1_1_10_12 : Floor4 α 1 1 10 12 1261 :=
  floor4_step 1 1 10 12 1261 0 999 1007 1000 1073 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_10_12) (fun _ => v1_1_9_12) (fun _ => v1_1_10_11) (fun _ => v0_2_10_12) (by decide)
theorem v1_1_11_11 : Floor4 α 1 1 11 11 1257 :=
  floor4_step 1 1 11 11 1257 0 996 1000 1000 1070 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_11_11) (fun _ => v1_1_10_11) (fun _ => v1_1_11_10) (fun _ => v0_2_11_11) (by decide)
theorem v1_1_12_10 : Floor4 α 1 1 12 10 1261 :=
  floor4_step 1 1 12 10 1261 0 999 1000 1007 1073 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_12_10) (fun _ => v1_1_11_10) (fun _ => v1_1_12_9) (fun _ => v0_2_12_10) (by decide)
theorem v1_1_13_9 : Floor4 α 1 1 13 9 1273 :=
  floor4_step 1 1 13 9 1273 0 1007 1007 1021 1082 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_13_9) (fun _ => v1_1_12_9) (fun _ => v1_1_13_8) (fun _ => v0_2_13_9) (by decide)
theorem v1_1_14_8 : Floor4 α 1 1 14 8 1294 :=
  floor4_step 1 1 14 8 1294 0 1021 1021 1045 1098 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_14_8) (fun _ => v1_1_13_8) (fun _ => v1_1_14_7) (fun _ => v0_2_14_8) (by decide)
theorem v1_1_15_7 : Floor4 α 1 1 15 7 1327 :=
  floor4_step 1 1 15 7 1327 0 1045 1045 1080 1123 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_15_7) (fun _ => v1_1_14_7) (fun _ => v1_1_15_6) (fun _ => v0_2_15_7) (by decide)
theorem v1_1_16_6 : Floor4 α 1 1 16 6 1375 :=
  floor4_step 1 1 16 6 1375 0 1080 1080 1135 1161 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_16_6) (fun _ => v1_1_15_6) (fun _ => v1_1_16_5) (fun _ => v0_2_16_6) (by decide)
theorem v1_1_17_5 : Floor4 α 1 1 17 5 1448 :=
  floor4_step 1 1 17 5 1448 0 1135 1135 1217 1217 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_17_5) (fun _ => v1_1_16_5) (fun _ => v1_1_17_4) (fun _ => v0_2_17_5) (by decide)
theorem v1_1_18_4 : Floor4 α 1 1 18 4 1556 :=
  floor4_step 1 1 18 4 1556 0 1217 1217 1343 1303 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_18_4) (fun _ => v1_1_17_4) (fun _ => v1_1_18_3) (fun _ => v0_2_18_4) (by decide)
theorem v1_1_19_3 : Floor4 α 1 1 19 3 1718 :=
  floor4_step 1 1 19 3 1718 0 1343 1343 1541 1434 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_19_3) (fun _ => v1_1_18_3) (fun _ => v1_1_19_2) (fun _ => v0_2_19_3) (by decide)
theorem v1_1_20_2 : Floor4 α 1 1 20 2 1968 :=
  floor4_step 1 1 20 2 1968 0 1541 1541 1854 1640 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_20_2) (fun _ => v1_1_19_2) (fun _ => v1_1_20_1) (fun _ => v0_2_20_2) (by decide)
theorem v1_1_21_1 : Floor4 α 1 1 21 1 2354 :=
  floor4_step 1 1 21 1 2354 0 1854 1854 2354 1964 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_21_1) (fun _ => v1_1_20_1) (fun _ => v1_1_21_0) (fun _ => v0_2_21_1) (by decide)
theorem v1_1_22_0 : Floor4 α 1 1 22 0 2956 :=
  floor4_step 1 1 22 0 2956 0 2354 2354 0 2481 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_22_0) (fun _ => v1_1_21_0) (fun _ => floor_zero _) (fun _ => v0_2_22_0) (by decide)
theorem v1_2_0_21 : Floor4 α 1 2 0 21 2956 :=
  floor4_step 1 2 0 21 2956 0 2354 0 2354 2481 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_0_21) (fun _ => floor_zero _) (fun _ => v1_2_0_20) (fun _ => v0_3_0_21) (by decide)
theorem v1_2_1_20 : Floor4 α 1 2 1 20 2354 :=
  floor4_step 1 2 1 20 2354 0 1854 2354 1854 1964 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_1_20) (fun _ => v1_2_0_20) (fun _ => v1_2_1_19) (fun _ => v0_3_1_20) (by decide)
theorem v1_2_2_19 : Floor4 α 1 2 2 19 1969 :=
  floor4_step 1 2 2 19 1969 0 1541 1854 1542 1640 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_2_19) (fun _ => v1_2_1_19) (fun _ => v1_2_2_18) (fun _ => v0_3_2_19) (by decide)
theorem v1_2_3_18 : Floor4 α 1 2 3 18 1719 :=
  floor4_step 1 2 3 18 1719 0 1343 1542 1344 1434 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_3_18) (fun _ => v1_2_2_18) (fun _ => v1_2_3_17) (fun _ => v0_3_3_18) (by decide)
theorem v1_2_4_17 : Floor4 α 1 2 4 17 1557 :=
  floor4_step 1 2 4 17 1557 0 1217 1344 1218 1303 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_4_17) (fun _ => v1_2_3_17) (fun _ => v1_2_4_16) (fun _ => v0_3_4_17) (by decide)
theorem v1_2_5_16 : Floor4 α 1 2 5 16 1450 :=
  floor4_step 1 2 5 16 1450 0 1135 1218 1137 1217 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_5_16) (fun _ => v1_2_4_16) (fun _ => v1_2_5_15) (fun _ => v0_3_5_16) (by decide)
theorem v1_2_6_15 : Floor4 α 1 2 6 15 1377 :=
  floor4_step 1 2 6 15 1377 0 1080 1137 1082 1161 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_6_15) (fun _ => v1_2_5_15) (fun _ => v1_2_6_14) (fun _ => v0_3_6_15) (by decide)
theorem v1_2_7_14 : Floor4 α 1 2 7 14 1329 :=
  floor4_step 1 2 7 14 1329 0 1045 1082 1047 1123 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_7_14) (fun _ => v1_2_6_14) (fun _ => v1_2_7_13) (fun _ => v0_3_7_14) (by decide)
theorem v1_2_8_13 : Floor4 α 1 2 8 13 1297 :=
  floor4_step 1 2 8 13 1297 0 1021 1047 1025 1098 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_8_13) (fun _ => v1_2_7_13) (fun _ => v1_2_8_12) (fun _ => v0_3_8_13) (by decide)
theorem v1_2_9_12 : Floor4 α 1 2 9 12 1279 :=
  floor4_step 1 2 9 12 1279 0 1007 1025 1013 1083 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_9_12) (fun _ => v1_2_8_12) (fun _ => v1_2_9_11) (fun _ => v0_3_9_12) (by decide)
theorem v1_2_10_11 : Floor4 α 1 2 10 11 1269 :=
  floor4_step 1 2 10 11 1269 0 1000 1013 1009 1075 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_10_11) (fun _ => v1_2_9_11) (fun _ => v1_2_10_10) (fun _ => v0_3_10_11) (by decide)
theorem v1_2_11_10 : Floor4 α 1 2 11 10 1269 :=
  floor4_step 1 2 11 10 1269 0 1000 1009 1013 1075 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_11_10) (fun _ => v1_2_10_10) (fun _ => v1_2_11_9) (fun _ => v0_3_11_10) (by decide)
theorem v1_2_12_9 : Floor4 α 1 2 12 9 1279 :=
  floor4_step 1 2 12 9 1279 0 1007 1013 1025 1083 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_12_9) (fun _ => v1_2_11_9) (fun _ => v1_2_12_8) (fun _ => v0_3_12_9) (by decide)
theorem v1_2_13_8 : Floor4 α 1 2 13 8 1297 :=
  floor4_step 1 2 13 8 1297 0 1021 1025 1047 1098 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_13_8) (fun _ => v1_2_12_8) (fun _ => v1_2_13_7) (fun _ => v0_3_13_8) (by decide)
theorem v1_2_14_7 : Floor4 α 1 2 14 7 1329 :=
  floor4_step 1 2 14 7 1329 0 1045 1047 1082 1123 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_14_7) (fun _ => v1_2_13_7) (fun _ => v1_2_14_6) (fun _ => v0_3_14_7) (by decide)
theorem v1_2_15_6 : Floor4 α 1 2 15 6 1377 :=
  floor4_step 1 2 15 6 1377 0 1080 1082 1137 1161 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_15_6) (fun _ => v1_2_14_6) (fun _ => v1_2_15_5) (fun _ => v0_3_15_6) (by decide)
theorem v1_2_16_5 : Floor4 α 1 2 16 5 1450 :=
  floor4_step 1 2 16 5 1450 0 1135 1137 1218 1217 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_16_5) (fun _ => v1_2_15_5) (fun _ => v1_2_16_4) (fun _ => v0_3_16_5) (by decide)
theorem v1_2_17_4 : Floor4 α 1 2 17 4 1557 :=
  floor4_step 1 2 17 4 1557 0 1217 1218 1344 1303 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_17_4) (fun _ => v1_2_16_4) (fun _ => v1_2_17_3) (fun _ => v0_3_17_4) (by decide)
theorem v1_2_18_3 : Floor4 α 1 2 18 3 1719 :=
  floor4_step 1 2 18 3 1719 0 1343 1344 1542 1434 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_18_3) (fun _ => v1_2_17_3) (fun _ => v1_2_18_2) (fun _ => v0_3_18_3) (by decide)
theorem v1_2_19_2 : Floor4 α 1 2 19 2 1969 :=
  floor4_step 1 2 19 2 1969 0 1541 1542 1854 1640 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_19_2) (fun _ => v1_2_18_2) (fun _ => v1_2_19_1) (fun _ => v0_3_19_2) (by decide)
theorem v1_2_20_1 : Floor4 α 1 2 20 1 2354 :=
  floor4_step 1 2 20 1 2354 0 1854 1854 2354 1964 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_20_1) (fun _ => v1_2_19_1) (fun _ => v1_2_20_0) (fun _ => v0_3_20_1) (by decide)
theorem v1_2_21_0 : Floor4 α 1 2 21 0 2956 :=
  floor4_step 1 2 21 0 2956 0 2354 2354 0 2481 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_21_0) (fun _ => v1_2_20_0) (fun _ => floor_zero _) (fun _ => v0_3_21_0) (by decide)
theorem v2_1_0_20 : Floor4 α 2 1 0 20 2816 :=
  floor4_step 2 1 0 20 2816 0 2233 0 2233 2354 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_0_20) (fun _ => floor_zero _) (fun _ => v2_1_0_19) (fun _ => v1_2_0_20) (by decide)
theorem v2_1_1_19 : Floor4 α 2 1 1 19 2233 :=
  floor4_step 2 1 1 19 2233 0 1750 2233 1750 1854 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_1_19) (fun _ => v2_1_0_19) (fun _ => v2_1_1_18) (fun _ => v1_2_1_19) (by decide)
theorem v2_1_2_18 : Floor4 α 2 1 2 18 1859 :=
  floor4_step 2 1 2 18 1859 0 1446 1750 1448 1542 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_2_18) (fun _ => v2_1_1_18) (fun _ => v2_1_2_17) (fun _ => v1_2_2_18) (by decide)
theorem v2_1_3_17 : Floor4 α 2 1 3 17 1619 :=
  floor4_step 2 1 3 17 1619 0 1255 1448 1258 1344 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_3_17) (fun _ => v2_1_2_17) (fun _ => v2_1_3_16) (fun _ => v1_2_3_17) (by decide)
theorem v2_1_4_16 : Floor4 α 2 1 4 16 1462 :=
  floor4_step 2 1 4 16 1462 0 1133 1258 1137 1218 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_4_16) (fun _ => v2_1_3_16) (fun _ => v2_1_4_15) (fun _ => v1_2_4_16) (by decide)
theorem v2_1_5_15 : Floor4 α 2 1 5 15 1359 :=
  floor4_step 2 1 5 15 1359 0 1054 1137 1059 1137 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_5_15) (fun _ => v2_1_4_15) (fun _ => v2_1_5_14) (fun _ => v1_2_5_15) (by decide)
theorem v2_1_6_14 : Floor4 α 2 1 6 14 1291 :=
  floor4_step 2 1 6 14 1291 0 1002 1059 1009 1082 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_6_14) (fun _ => v2_1_5_14) (fun _ => v2_1_6_13) (fun _ => v1_2_6_14) (by decide)
theorem v2_1_7_13 : Floor4 α 2 1 7 13 1247 :=
  floor4_step 2 1 7 13 1247 0 969 1009 977 1047 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_7_13) (fun _ => v2_1_6_13) (fun _ => v2_1_7_12) (fun _ => v1_2_7_13) (by decide)
theorem v2_1_8_12 : Floor4 α 2 1 8 12 1220 :=
  floor4_step 2 1 8 12 1220 0 948 977 960 1025 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_8_12) (fun _ => v2_1_7_12) (fun _ => v2_1_8_11) (fun _ => v1_2_8_12) (by decide)
theorem v2_1_9_11 : Floor4 α 2 1 9 11 1205 :=
  floor4_step 2 1 9 11 1205 0 937 960 951 1013 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_9_11) (fun _ => v2_1_8_11) (fun _ => v2_1_9_10) (fun _ => v1_2_9_11) (by decide)
theorem v2_1_10_10 : Floor4 α 2 1 10 10 1200 :=
  floor4_step 2 1 10 10 1200 0 933 951 951 1009 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_10_10) (fun _ => v2_1_9_10) (fun _ => v2_1_10_9) (fun _ => v1_2_10_10) (by decide)
theorem v2_1_11_9 : Floor4 α 2 1 11 9 1205 :=
  floor4_step 2 1 11 9 1205 0 937 951 960 1013 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_11_9) (fun _ => v2_1_10_9) (fun _ => v2_1_11_8) (fun _ => v1_2_11_9) (by decide)
theorem v2_1_12_8 : Floor4 α 2 1 12 8 1220 :=
  floor4_step 2 1 12 8 1220 0 948 960 977 1025 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_12_8) (fun _ => v2_1_11_8) (fun _ => v2_1_12_7) (fun _ => v1_2_12_8) (by decide)
theorem v2_1_13_7 : Floor4 α 2 1 13 7 1247 :=
  floor4_step 2 1 13 7 1247 0 969 977 1009 1047 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_13_7) (fun _ => v2_1_12_7) (fun _ => v2_1_13_6) (fun _ => v1_2_13_7) (by decide)
theorem v2_1_14_6 : Floor4 α 2 1 14 6 1291 :=
  floor4_step 2 1 14 6 1291 0 1002 1009 1059 1082 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_14_6) (fun _ => v2_1_13_6) (fun _ => v2_1_14_5) (fun _ => v1_2_14_6) (by decide)
theorem v2_1_15_5 : Floor4 α 2 1 15 5 1359 :=
  floor4_step 2 1 15 5 1359 0 1054 1059 1137 1137 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_15_5) (fun _ => v2_1_14_5) (fun _ => v2_1_15_4) (fun _ => v1_2_15_5) (by decide)
theorem v2_1_16_4 : Floor4 α 2 1 16 4 1462 :=
  floor4_step 2 1 16 4 1462 0 1133 1137 1258 1218 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_16_4) (fun _ => v2_1_15_4) (fun _ => v2_1_16_3) (fun _ => v1_2_16_4) (by decide)
theorem v2_1_17_3 : Floor4 α 2 1 17 3 1619 :=
  floor4_step 2 1 17 3 1619 0 1255 1258 1448 1344 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_17_3) (fun _ => v2_1_16_3) (fun _ => v2_1_17_2) (fun _ => v1_2_17_3) (by decide)
theorem v2_1_18_2 : Floor4 α 2 1 18 2 1859 :=
  floor4_step 2 1 18 2 1859 0 1446 1448 1750 1542 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_18_2) (fun _ => v2_1_17_2) (fun _ => v2_1_18_1) (fun _ => v1_2_18_2) (by decide)
theorem v2_1_19_1 : Floor4 α 2 1 19 1 2233 :=
  floor4_step 2 1 19 1 2233 0 1750 1750 2233 1854 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_19_1) (fun _ => v2_1_18_1) (fun _ => v2_1_19_0) (fun _ => v1_2_19_1) (by decide)
theorem v2_1_20_0 : Floor4 α 2 1 20 0 2816 :=
  floor4_step 2 1 20 0 2816 0 2233 2233 0 2354 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_20_0) (fun _ => v2_1_19_0) (fun _ => floor_zero _) (fun _ => v1_2_20_0) (by decide)
theorem v2_2_0_19 : Floor4 α 2 2 0 19 2816 :=
  floor4_step 2 2 0 19 2816 0 2233 0 2233 2354 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_0_19) (fun _ => floor_zero _) (fun _ => v2_2_0_18) (fun _ => v1_3_0_19) (by decide)
theorem v2_2_1_18 : Floor4 α 2 2 1 18 2236 :=
  floor4_step 2 2 1 18 2236 0 1750 2233 1753 1856 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_1_18) (fun _ => v2_2_0_18) (fun _ => v2_2_1_17) (fun _ => v1_3_1_18) (by decide)
theorem v2_2_2_17 : Floor4 α 2 2 2 17 1867 :=
  floor4_step 2 2 2 17 1867 0 1448 1753 1456 1546 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_2_17) (fun _ => v2_2_1_17) (fun _ => v2_2_2_16) (fun _ => v1_3_2_17) (by decide)
theorem v2_2_3_16 : Floor4 α 2 2 3 16 1632 :=
  floor4_step 2 2 3 16 1632 0 1258 1456 1271 1351 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_3_16) (fun _ => v2_2_2_16) (fun _ => v2_2_3_15) (fun _ => v1_3_3_16) (by decide)
theorem v2_2_4_15 : Floor4 α 2 2 4 15 1479 :=
  floor4_step 2 2 4 15 1479 0 1137 1271 1154 1227 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_4_15) (fun _ => v2_2_3_15) (fun _ => v2_2_4_14) (fun _ => v1_3_4_15) (by decide)
theorem v2_2_5_14 : Floor4 α 2 2 5 14 1380 :=
  floor4_step 2 2 5 14 1380 0 1059 1154 1080 1148 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_5_14) (fun _ => v2_2_4_14) (fun _ => v2_2_5_13) (fun _ => v1_3_5_14) (by decide)
theorem v2_2_6_13 : Floor4 α 2 2 6 13 1317 :=
  floor4_step 2 2 6 13 1317 0 1009 1080 1035 1095 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_6_13) (fun _ => v2_2_5_13) (fun _ => v2_2_6_12) (fun _ => v1_3_6_13) (by decide)
theorem v2_2_7_12 : Floor4 α 2 2 7 12 1278 :=
  floor4_step 2 2 7 12 1278 0 977 1035 1008 1063 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_7_12) (fun _ => v2_2_6_12) (fun _ => v2_2_7_11) (fun _ => v1_3_7_12) (by decide)
theorem v2_2_8_11 : Floor4 α 2 2 8 11 1254 :=
  floor4_step 2 2 8 11 1254 0 960 1008 992 1043 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_8_11) (fun _ => v2_2_7_11) (fun _ => v2_2_8_10) (fun _ => v1_3_8_11) (by decide)
theorem v2_2_9_10 : Floor4 α 2 2 9 10 1243 :=
  floor4_step 2 2 9 10 1243 0 951 992 988 1034 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_9_10) (fun _ => v2_2_8_10) (fun _ => v2_2_9_9) (fun _ => v1_3_9_10) (by decide)
theorem v2_2_10_9 : Floor4 α 2 2 10 9 1243 :=
  floor4_step 2 2 10 9 1243 0 951 988 992 1034 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_10_9) (fun _ => v2_2_9_9) (fun _ => v2_2_10_8) (fun _ => v1_3_10_9) (by decide)
theorem v2_2_11_8 : Floor4 α 2 2 11 8 1254 :=
  floor4_step 2 2 11 8 1254 0 960 992 1008 1043 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_11_8) (fun _ => v2_2_10_8) (fun _ => v2_2_11_7) (fun _ => v1_3_11_8) (by decide)
theorem v2_2_12_7 : Floor4 α 2 2 12 7 1278 :=
  floor4_step 2 2 12 7 1278 0 977 1008 1035 1063 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_12_7) (fun _ => v2_2_11_7) (fun _ => v2_2_12_6) (fun _ => v1_3_12_7) (by decide)
theorem v2_2_13_6 : Floor4 α 2 2 13 6 1317 :=
  floor4_step 2 2 13 6 1317 0 1009 1035 1080 1095 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_13_6) (fun _ => v2_2_12_6) (fun _ => v2_2_13_5) (fun _ => v1_3_13_6) (by decide)
theorem v2_2_14_5 : Floor4 α 2 2 14 5 1380 :=
  floor4_step 2 2 14 5 1380 0 1059 1080 1154 1148 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_14_5) (fun _ => v2_2_13_5) (fun _ => v2_2_14_4) (fun _ => v1_3_14_5) (by decide)
theorem v2_2_15_4 : Floor4 α 2 2 15 4 1479 :=
  floor4_step 2 2 15 4 1479 0 1137 1154 1271 1227 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_15_4) (fun _ => v2_2_14_4) (fun _ => v2_2_15_3) (fun _ => v1_3_15_4) (by decide)
theorem v2_2_16_3 : Floor4 α 2 2 16 3 1632 :=
  floor4_step 2 2 16 3 1632 0 1258 1271 1456 1351 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_16_3) (fun _ => v2_2_15_3) (fun _ => v2_2_16_2) (fun _ => v1_3_16_3) (by decide)
theorem v2_2_17_2 : Floor4 α 2 2 17 2 1867 :=
  floor4_step 2 2 17 2 1867 0 1448 1456 1753 1546 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_17_2) (fun _ => v2_2_16_2) (fun _ => v2_2_17_1) (fun _ => v1_3_17_2) (by decide)
theorem v2_2_18_1 : Floor4 α 2 2 18 1 2236 :=
  floor4_step 2 2 18 1 2236 0 1750 1753 2233 1856 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_18_1) (fun _ => v2_2_17_1) (fun _ => v2_2_18_0) (fun _ => v1_3_18_1) (by decide)
theorem v2_2_19_0 : Floor4 α 2 2 19 0 2816 :=
  floor4_step 2 2 19 0 2816 0 2233 2233 0 2354 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_19_0) (fun _ => v2_2_18_0) (fun _ => floor_zero _) (fun _ => v1_3_19_0) (by decide)
theorem v3_1_0_18 : Floor4 α 3 1 0 18 2679 :=
  floor4_step 3 1 0 18 2679 0 2114 0 2114 2233 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_0_18) (fun _ => floor_zero _) (fun _ => v3_1_0_17) (fun _ => v2_2_0_18) (by decide)
theorem v3_1_1_17 : Floor4 α 3 1 1 17 2120 :=
  floor4_step 3 1 1 17 2120 0 1648 2114 1654 1753 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_1_17) (fun _ => v3_1_0_17) (fun _ => v3_1_1_16) (fun _ => v2_2_1_17) (by decide)
theorem v3_1_2_16 : Floor4 α 3 1 2 16 1767 :=
  floor4_step 3 1 2 16 1767 0 1359 1654 1371 1456 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_2_16) (fun _ => v3_1_1_16) (fun _ => v3_1_2_15) (fun _ => v2_2_2_16) (by decide)
theorem v3_1_3_15 : Floor4 α 3 1 3 15 1545 :=
  floor4_step 3 1 3 15 1545 0 1176 1371 1198 1271 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_3_15) (fun _ => v3_1_2_15) (fun _ => v3_1_3_14) (fun _ => v2_2_3_15) (by decide)
theorem v3_1_4_14 : Floor4 α 3 1 4 14 1403 :=
  floor4_step 3 1 4 14 1403 0 1062 1198 1091 1154 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_4_14) (fun _ => v3_1_3_14) (fun _ => v3_1_4_13) (fun _ => v2_2_4_14) (by decide)
theorem v3_1_5_13 : Floor4 α 3 1 5 13 1314 :=
  floor4_step 3 1 5 13 1314 0 989 1091 1026 1080 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_5_13) (fun _ => v3_1_4_13) (fun _ => v3_1_5_12) (fun _ => v2_2_5_13) (by decide)
theorem v3_1_6_12 : Floor4 α 3 1 6 12 1259 :=
  floor4_step 3 1 6 12 1259 0 944 1026 988 1035 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_6_12) (fun _ => v3_1_5_12) (fun _ => v3_1_6_11) (fun _ => v2_2_6_12) (by decide)
theorem v3_1_7_11 : Floor4 α 3 1 7 11 1226 :=
  floor4_step 3 1 7 11 1226 0 918 988 967 1008 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_7_11) (fun _ => v3_1_6_11) (fun _ => v3_1_7_10) (fun _ => v2_2_7_11) (by decide)
theorem v3_1_8_10 : Floor4 α 3 1 8 10 1209 :=
  floor4_step 3 1 8 10 1209 0 905 967 958 992 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_8_10) (fun _ => v3_1_7_10) (fun _ => v3_1_8_9) (fun _ => v2_2_8_10) (by decide)
theorem v3_1_9_9 : Floor4 α 3 1 9 9 1204 :=
  floor4_step 3 1 9 9 1204 0 900 958 958 988 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_9_9) (fun _ => v3_1_8_9) (fun _ => v3_1_9_8) (fun _ => v2_2_9_9) (by decide)
theorem v3_1_10_8 : Floor4 α 3 1 10 8 1209 :=
  floor4_step 3 1 10 8 1209 0 905 958 967 992 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_10_8) (fun _ => v3_1_9_8) (fun _ => v3_1_10_7) (fun _ => v2_2_10_8) (by decide)
theorem v3_1_11_7 : Floor4 α 3 1 11 7 1226 :=
  floor4_step 3 1 11 7 1226 0 918 967 988 1008 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_11_7) (fun _ => v3_1_10_7) (fun _ => v3_1_11_6) (fun _ => v2_2_11_7) (by decide)
theorem v3_1_12_6 : Floor4 α 3 1 12 6 1259 :=
  floor4_step 3 1 12 6 1259 0 944 988 1026 1035 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_12_6) (fun _ => v3_1_11_6) (fun _ => v3_1_12_5) (fun _ => v2_2_12_6) (by decide)
theorem v3_1_13_5 : Floor4 α 3 1 13 5 1314 :=
  floor4_step 3 1 13 5 1314 0 989 1026 1091 1080 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_13_5) (fun _ => v3_1_12_5) (fun _ => v3_1_13_4) (fun _ => v2_2_13_5) (by decide)
theorem v3_1_14_4 : Floor4 α 3 1 14 4 1403 :=
  floor4_step 3 1 14 4 1403 0 1062 1091 1198 1154 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_14_4) (fun _ => v3_1_13_4) (fun _ => v3_1_14_3) (fun _ => v2_2_14_4) (by decide)
theorem v3_1_15_3 : Floor4 α 3 1 15 3 1545 :=
  floor4_step 3 1 15 3 1545 0 1176 1198 1371 1271 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_15_3) (fun _ => v3_1_14_3) (fun _ => v3_1_15_2) (fun _ => v2_2_15_3) (by decide)
theorem v3_1_16_2 : Floor4 α 3 1 16 2 1767 :=
  floor4_step 3 1 16 2 1767 0 1359 1371 1654 1456 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_16_2) (fun _ => v3_1_15_2) (fun _ => v3_1_16_1) (fun _ => v2_2_16_2) (by decide)
theorem v3_1_17_1 : Floor4 α 3 1 17 1 2120 :=
  floor4_step 3 1 17 1 2120 0 1648 1654 2114 1753 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_17_1) (fun _ => v3_1_16_1) (fun _ => v3_1_17_0) (fun _ => v2_2_17_1) (by decide)
theorem v3_1_18_0 : Floor4 α 3 1 18 0 2679 :=
  floor4_step 3 1 18 0 2679 0 2114 2114 0 2233 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_18_0) (fun _ => v3_1_17_0) (fun _ => floor_zero _) (fun _ => v2_2_18_0) (by decide)
theorem v3_2_0_17 : Floor4 α 3 2 0 17 2679 :=
  floor4_step 3 2 0 17 2679 0 2114 0 2114 2233 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_0_17) (fun _ => floor_zero _) (fun _ => v3_2_0_16) (fun _ => v2_3_0_17) (by decide)
theorem v3_2_1_16 : Floor4 α 3 2 1 16 2137 :=
  floor4_step 3 2 1 16 2137 0 1654 2114 1670 1764 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_1_16) (fun _ => v3_2_0_16) (fun _ => v3_2_1_15) (fun _ => v2_3_1_16) (by decide)
theorem v3_2_2_15 : Floor4 α 3 2 2 15 1798 :=
  floor4_step 3 2 2 15 1798 0 1371 1670 1401 1477 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_2_15) (fun _ => v3_2_1_15) (fun _ => v3_2_2_14) (fun _ => v2_3_2_15) (by decide)
theorem v3_2_3_14 : Floor4 α 3 2 3 14 1588 :=
  floor4_step 3 2 3 14 1588 0 1198 1401 1240 1300 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_3_14) (fun _ => v3_2_2_14) (fun _ => v3_2_3_13) (fun _ => v2_3_3_14) (by decide)
theorem v3_2_4_13 : Floor4 α 3 2 4 13 1458 :=
  floor4_step 3 2 4 13 1458 0 1091 1240 1144 1191 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_4_13) (fun _ => v3_2_3_13) (fun _ => v3_2_4_12) (fun _ => v2_3_4_13) (by decide)
theorem v3_2_5_12 : Floor4 α 3 2 5 12 1380 :=
  floor4_step 3 2 5 12 1380 0 1026 1144 1089 1125 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_5_12) (fun _ => v3_2_4_12) (fun _ => v3_2_5_11) (fun _ => v2_3_5_12) (by decide)
theorem v3_2_6_11 : Floor4 α 3 2 6 11 1335 :=
  floor4_step 3 2 6 11 1335 0 988 1089 1060 1086 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_6_11) (fun _ => v3_2_5_11) (fun _ => v3_2_6_10) (fun _ => v2_3_6_11) (by decide)
theorem v3_2_7_10 : Floor4 α 3 2 7 10 1310 :=
  floor4_step 3 2 7 10 1310 0 967 1060 1045 1064 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_7_10) (fun _ => v3_2_6_10) (fun _ => v3_2_7_9) (fun _ => v2_3_7_10) (by decide)
theorem v3_2_8_9 : Floor4 α 3 2 8 9 1299 :=
  floor4_step 3 2 8 9 1299 0 958 1045 1041 1054 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_8_9) (fun _ => v3_2_7_9) (fun _ => v3_2_8_8) (fun _ => v2_3_8_9) (by decide)
theorem v3_2_9_8 : Floor4 α 3 2 9 8 1299 :=
  floor4_step 3 2 9 8 1299 0 958 1041 1045 1054 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_9_8) (fun _ => v3_2_8_8) (fun _ => v3_2_9_7) (fun _ => v2_3_9_8) (by decide)
theorem v3_2_10_7 : Floor4 α 3 2 10 7 1310 :=
  floor4_step 3 2 10 7 1310 0 967 1045 1060 1064 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_10_7) (fun _ => v3_2_9_7) (fun _ => v3_2_10_6) (fun _ => v2_3_10_7) (by decide)
theorem v3_2_11_6 : Floor4 α 3 2 11 6 1335 :=
  floor4_step 3 2 11 6 1335 0 988 1060 1089 1086 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_11_6) (fun _ => v3_2_10_6) (fun _ => v3_2_11_5) (fun _ => v2_3_11_6) (by decide)
theorem v3_2_12_5 : Floor4 α 3 2 12 5 1380 :=
  floor4_step 3 2 12 5 1380 0 1026 1089 1144 1125 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_12_5) (fun _ => v3_2_11_5) (fun _ => v3_2_12_4) (fun _ => v2_3_12_5) (by decide)
theorem v3_2_13_4 : Floor4 α 3 2 13 4 1458 :=
  floor4_step 3 2 13 4 1458 0 1091 1144 1240 1191 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_13_4) (fun _ => v3_2_12_4) (fun _ => v3_2_13_3) (fun _ => v2_3_13_4) (by decide)
theorem v3_2_14_3 : Floor4 α 3 2 14 3 1588 :=
  floor4_step 3 2 14 3 1588 0 1198 1240 1401 1300 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_14_3) (fun _ => v3_2_13_3) (fun _ => v3_2_14_2) (fun _ => v2_3_14_3) (by decide)
theorem v3_2_15_2 : Floor4 α 3 2 15 2 1798 :=
  floor4_step 3 2 15 2 1798 0 1371 1401 1670 1477 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_15_2) (fun _ => v3_2_14_2) (fun _ => v3_2_15_1) (fun _ => v2_3_15_2) (by decide)
theorem v3_2_16_1 : Floor4 α 3 2 16 1 2137 :=
  floor4_step 3 2 16 1 2137 0 1654 1670 2114 1764 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_16_1) (fun _ => v3_2_15_1) (fun _ => v3_2_16_0) (fun _ => v2_3_16_1) (by decide)
theorem v3_2_17_0 : Floor4 α 3 2 17 0 2679 :=
  floor4_step 3 2 17 0 2679 0 2114 2114 0 2233 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_17_0) (fun _ => v3_2_16_0) (fun _ => floor_zero _) (fun _ => v2_3_17_0) (by decide)
theorem v4_1_0_16 : Floor4 α 4 1 0 16 2545 :=
  floor4_step 4 1 0 16 2545 0 1999 0 1999 2114 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_0_16) (fun _ => floor_zero _) (fun _ => v4_1_0_15) (fun _ => v3_2_0_16) (by decide)
theorem v4_1_1_15 : Floor4 α 4 1 1 15 2032 :=
  floor4_step 4 1 1 15 2032 0 1558 1999 1581 1670 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_1_15) (fun _ => v4_1_0_15) (fun _ => v4_1_1_14) (fun _ => v3_2_1_15) (by decide)
theorem v4_1_2_14 : Floor4 α 4 1 2 14 1717 :=
  floor4_step 4 1 2 14 1717 0 1291 1581 1333 1401 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_2_14) (fun _ => v4_1_1_14) (fun _ => v4_1_2_13) (fun _ => v3_2_2_14) (by decide)
theorem v4_1_3_13 : Floor4 α 4 1 3 13 1527 :=
  floor4_step 4 1 3 13 1527 0 1132 1333 1190 1240 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_3_13) (fun _ => v4_1_2_13) (fun _ => v4_1_3_12) (fun _ => v3_2_3_13) (by decide)
theorem v4_1_4_12 : Floor4 α 4 1 4 12 1414 :=
  floor4_step 4 1 4 12 1414 0 1038 1190 1110 1144 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_4_12) (fun _ => v4_1_3_12) (fun _ => v4_1_4_11) (fun _ => v3_2_4_12) (by decide)
theorem v4_1_5_11 : Floor4 α 4 1 5 11 1351 :=
  floor4_step 4 1 5 11 1351 0 984 1110 1069 1089 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_5_11) (fun _ => v4_1_4_11) (fun _ => v4_1_5_10) (fun _ => v3_2_5_11) (by decide)
theorem v4_1_6_10 : Floor4 α 4 1 6 10 1318 :=
  floor4_step 4 1 6 10 1318 0 956 1069 1050 1060 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_6_10) (fun _ => v4_1_5_10) (fun _ => v4_1_6_9) (fun _ => v3_2_6_10) (by decide)
theorem v4_1_7_9 : Floor4 α 4 1 7 9 1302 :=
  floor4_step 4 1 7 9 1302 0 943 1050 1043 1045 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_7_9) (fun _ => v4_1_6_9) (fun _ => v4_1_7_8) (fun _ => v3_2_7_9) (by decide)
theorem v4_1_8_8 : Floor4 α 4 1 8 8 1298 :=
  floor4_step 4 1 8 8 1298 0 939 1043 1043 1041 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_8_8) (fun _ => v4_1_7_8) (fun _ => v4_1_8_7) (fun _ => v3_2_8_8) (by decide)
theorem v4_1_9_7 : Floor4 α 4 1 9 7 1302 :=
  floor4_step 4 1 9 7 1302 0 943 1043 1050 1045 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_9_7) (fun _ => v4_1_8_7) (fun _ => v4_1_9_6) (fun _ => v3_2_9_7) (by decide)
theorem v4_1_10_6 : Floor4 α 4 1 10 6 1318 :=
  floor4_step 4 1 10 6 1318 0 956 1050 1069 1060 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_10_6) (fun _ => v4_1_9_6) (fun _ => v4_1_10_5) (fun _ => v3_2_10_6) (by decide)
theorem v4_1_11_5 : Floor4 α 4 1 11 5 1351 :=
  floor4_step 4 1 11 5 1351 0 984 1069 1110 1089 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_11_5) (fun _ => v4_1_10_5) (fun _ => v4_1_11_4) (fun _ => v3_2_11_5) (by decide)
theorem v4_1_12_4 : Floor4 α 4 1 12 4 1414 :=
  floor4_step 4 1 12 4 1414 0 1038 1110 1190 1144 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_12_4) (fun _ => v4_1_11_4) (fun _ => v4_1_12_3) (fun _ => v3_2_12_4) (by decide)
theorem v4_1_13_3 : Floor4 α 4 1 13 3 1527 :=
  floor4_step 4 1 13 3 1527 0 1132 1190 1333 1240 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_13_3) (fun _ => v4_1_12_3) (fun _ => v4_1_13_2) (fun _ => v3_2_13_3) (by decide)
theorem v4_1_14_2 : Floor4 α 4 1 14 2 1717 :=
  floor4_step 4 1 14 2 1717 0 1291 1333 1581 1401 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_14_2) (fun _ => v4_1_13_2) (fun _ => v4_1_14_1) (fun _ => v3_2_14_2) (by decide)
theorem v4_1_15_1 : Floor4 α 4 1 15 1 2032 :=
  floor4_step 4 1 15 1 2032 0 1558 1581 1999 1670 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_15_1) (fun _ => v4_1_14_1) (fun _ => v4_1_15_0) (fun _ => v3_2_15_1) (by decide)
theorem v4_1_16_0 : Floor4 α 4 1 16 0 2545 :=
  floor4_step 4 1 16 0 2545 0 1999 1999 0 2114 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_16_0) (fun _ => v4_1_15_0) (fun _ => floor_zero _) (fun _ => v3_2_16_0) (by decide)
theorem v4_2_0_15 : Floor4 α 4 2 0 15 2545 :=
  floor4_step 4 2 0 15 2545 0 1999 0 1999 2114 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_0_15) (fun _ => floor_zero _) (fun _ => v4_2_0_14) (fun _ => v3_3_0_15) (by decide)
theorem v4_2_1_14 : Floor4 α 4 2 1 14 2065 :=
  floor4_step 4 2 1 14 2065 0 1581 1999 1612 1696 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_1_14) (fun _ => v4_2_0_14) (fun _ => v4_2_1_13) (fun _ => v3_3_1_14) (by decide)
theorem v4_2_2_13 : Floor4 α 4 2 2 13 1777 :=
  floor4_step 4 2 2 13 1777 0 1333 1612 1390 1447 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_2_13) (fun _ => v4_2_1_13) (fun _ => v4_2_2_12) (fun _ => v3_3_2_13) (by decide)
theorem v4_2_3_12 : Floor4 α 4 2 3 12 1611 :=
  floor4_step 4 2 3 12 1611 0 1190 1390 1269 1303 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_3_12) (fun _ => v4_2_2_12) (fun _ => v4_2_3_11) (fun _ => v3_3_3_12) (by decide)
theorem v4_2_4_11 : Floor4 α 4 2 4 11 1520 :=
  floor4_step 4 2 4 11 1520 0 1110 1269 1209 1224 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_4_11) (fun _ => v4_2_3_11) (fun _ => v4_2_4_10) (fun _ => v3_3_4_11) (by decide)
theorem v4_2_5_10 : Floor4 α 4 2 5 10 1474 :=
  floor4_step 4 2 5 10 1474 0 1069 1209 1183 1183 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_5_10) (fun _ => v4_2_4_10) (fun _ => v4_2_5_9) (fun _ => v3_3_5_10) (by decide)
theorem v4_2_6_9 : Floor4 α 4 2 6 9 1453 :=
  floor4_step 4 2 6 9 1453 0 1050 1183 1173 1163 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_6_9) (fun _ => v4_2_5_9) (fun _ => v4_2_6_8) (fun _ => v3_3_6_9) (by decide)
theorem v4_2_7_8 : Floor4 α 4 2 7 8 1446 :=
  floor4_step 4 2 7 8 1446 0 1043 1173 1171 1156 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_7_8) (fun _ => v4_2_6_8) (fun _ => v4_2_7_7) (fun _ => v3_3_7_8) (by decide)
theorem v4_2_8_7 : Floor4 α 4 2 8 7 1446 :=
  floor4_step 4 2 8 7 1446 0 1043 1171 1173 1156 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_8_7) (fun _ => v4_2_7_7) (fun _ => v4_2_8_6) (fun _ => v3_3_8_7) (by decide)
theorem v4_2_9_6 : Floor4 α 4 2 9 6 1453 :=
  floor4_step 4 2 9 6 1453 0 1050 1173 1183 1163 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_9_6) (fun _ => v4_2_8_6) (fun _ => v4_2_9_5) (fun _ => v3_3_9_6) (by decide)
theorem v4_2_10_5 : Floor4 α 4 2 10 5 1474 :=
  floor4_step 4 2 10 5 1474 0 1069 1183 1209 1183 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_10_5) (fun _ => v4_2_9_5) (fun _ => v4_2_10_4) (fun _ => v3_3_10_5) (by decide)
theorem v4_2_11_4 : Floor4 α 4 2 11 4 1520 :=
  floor4_step 4 2 11 4 1520 0 1110 1209 1269 1224 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_11_4) (fun _ => v4_2_10_4) (fun _ => v4_2_11_3) (fun _ => v3_3_11_4) (by decide)
theorem v4_2_12_3 : Floor4 α 4 2 12 3 1611 :=
  floor4_step 4 2 12 3 1611 0 1190 1269 1390 1303 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_12_3) (fun _ => v4_2_11_3) (fun _ => v4_2_12_2) (fun _ => v3_3_12_3) (by decide)
theorem v4_2_13_2 : Floor4 α 4 2 13 2 1777 :=
  floor4_step 4 2 13 2 1777 0 1333 1390 1612 1447 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_13_2) (fun _ => v4_2_12_2) (fun _ => v4_2_13_1) (fun _ => v3_3_13_2) (by decide)
theorem v4_2_14_1 : Floor4 α 4 2 14 1 2065 :=
  floor4_step 4 2 14 1 2065 0 1581 1612 1999 1696 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_14_1) (fun _ => v4_2_13_1) (fun _ => v4_2_14_0) (fun _ => v3_3_14_1) (by decide)
theorem v4_2_15_0 : Floor4 α 4 2 15 0 2545 :=
  floor4_step 4 2 15 0 2545 0 1999 1999 0 2114 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_15_0) (fun _ => v4_2_14_0) (fun _ => floor_zero _) (fun _ => v3_3_15_0) (by decide)
theorem v5_1_0_14 : Floor4 α 5 1 0 14 2412 :=
  floor4_step 5 1 0 14 2412 0 1883 0 1883 1999 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_0_14) (fun _ => floor_zero _) (fun _ => v5_1_0_13) (fun _ => v4_2_0_14) (by decide)
theorem v5_1_1_13 : Floor4 α 5 1 1 13 1972 :=
  floor4_step 5 1 1 13 1972 0 1497 1883 1533 1612 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_1_13) (fun _ => v5_1_0_13) (fun _ => v5_1_1_12) (fun _ => v4_2_1_13) (by decide)
theorem v5_1_2_12 : Floor4 α 5 1 2 12 1717 :=
  floor4_step 5 1 2 12 1717 0 1274 1533 1341 1390 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_2_12) (fun _ => v5_1_1_12) (fun _ => v5_1_2_11) (fun _ => v4_2_2_12) (by decide)
theorem v5_1_3_11 : Floor4 α 5 1 3 11 1580 :=
  floor4_step 5 1 3 11 1580 0 1153 1341 1247 1269 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_3_11) (fun _ => v5_1_2_11) (fun _ => v5_1_3_10) (fun _ => v4_2_3_11) (by decide)
theorem v5_1_4_10 : Floor4 α 5 1 4 10 1513 :=
  floor4_step 5 1 4 10 1513 0 1092 1247 1208 1209 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_4_10) (fun _ => v5_1_3_10) (fun _ => v5_1_4_9) (fun _ => v4_2_4_10) (by decide)
theorem v5_1_5_9 : Floor4 α 5 1 5 9 1485 :=
  floor4_step 5 1 5 9 1485 0 1065 1208 1196 1183 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_5_9) (fun _ => v5_1_4_9) (fun _ => v5_1_5_8) (fun _ => v4_2_5_9) (by decide)
theorem v5_1_6_8 : Floor4 α 5 1 6 8 1476 :=
  floor4_step 5 1 6 8 1476 0 1056 1196 1193 1173 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_6_8) (fun _ => v5_1_5_8) (fun _ => v5_1_6_7) (fun _ => v4_2_6_8) (by decide)
theorem v5_1_7_7 : Floor4 α 5 1 7 7 1474 :=
  floor4_step 5 1 7 7 1474 0 1054 1193 1193 1171 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_7_7) (fun _ => v5_1_6_7) (fun _ => v5_1_7_6) (fun _ => v4_2_7_7) (by decide)
theorem v5_1_8_6 : Floor4 α 5 1 8 6 1476 :=
  floor4_step 5 1 8 6 1476 0 1056 1193 1196 1173 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_8_6) (fun _ => v5_1_7_6) (fun _ => v5_1_8_5) (fun _ => v4_2_8_6) (by decide)
theorem v5_1_9_5 : Floor4 α 5 1 9 5 1485 :=
  floor4_step 5 1 9 5 1485 0 1065 1196 1208 1183 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_9_5) (fun _ => v5_1_8_5) (fun _ => v5_1_9_4) (fun _ => v4_2_9_5) (by decide)
theorem v5_1_10_4 : Floor4 α 5 1 10 4 1513 :=
  floor4_step 5 1 10 4 1513 0 1092 1208 1247 1209 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_10_4) (fun _ => v5_1_9_4) (fun _ => v5_1_10_3) (fun _ => v4_2_10_4) (by decide)
theorem v5_1_11_3 : Floor4 α 5 1 11 3 1580 :=
  floor4_step 5 1 11 3 1580 0 1153 1247 1341 1269 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_11_3) (fun _ => v5_1_10_3) (fun _ => v5_1_11_2) (fun _ => v4_2_11_3) (by decide)
theorem v5_1_12_2 : Floor4 α 5 1 12 2 1717 :=
  floor4_step 5 1 12 2 1717 0 1274 1341 1533 1390 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_12_2) (fun _ => v5_1_11_2) (fun _ => v5_1_12_1) (fun _ => v4_2_12_2) (by decide)
theorem v5_1_13_1 : Floor4 α 5 1 13 1 1972 :=
  floor4_step 5 1 13 1 1972 0 1497 1533 1883 1612 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_13_1) (fun _ => v5_1_12_1) (fun _ => v5_1_13_0) (fun _ => v4_2_13_1) (by decide)
theorem v5_1_14_0 : Floor4 α 5 1 14 0 2412 :=
  floor4_step 5 1 14 0 2412 0 1883 1883 0 1999 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_14_0) (fun _ => v5_1_13_0) (fun _ => floor_zero _) (fun _ => v4_2_14_0) (by decide)
theorem v5_2_0_13 : Floor4 α 5 2 0 13 2412 :=
  floor4_step 5 2 0 13 2412 0 1883 0 1883 1999 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_0_13) (fun _ => floor_zero _) (fun _ => v5_2_0_12) (fun _ => v4_3_0_13) (by decide)
theorem v5_2_1_12 : Floor4 α 5 2 1 12 2017 :=
  floor4_step 5 2 1 12 2017 0 1533 1883 1574 1649 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_1_12) (fun _ => v5_2_0_12) (fun _ => v5_2_1_11) (fun _ => v4_3_1_12) (by decide)
theorem v5_2_2_11 : Floor4 α 5 2 2 11 1804 :=
  floor4_step 5 2 2 11 1804 0 1341 1574 1421 1461 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_2_11) (fun _ => v5_2_1_11) (fun _ => v5_2_2_10) (fun _ => v4_3_2_11) (by decide)
theorem v5_2_3_10 : Floor4 α 5 2 3 10 1701 :=
  floor4_step 5 2 3 10 1701 0 1247 1421 1357 1369 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_3_10) (fun _ => v5_2_2_10) (fun _ => v5_2_3_9) (fun _ => v4_3_3_10) (by decide)
theorem v5_2_4_9 : Floor4 α 5 2 4 9 1660 :=
  floor4_step 5 2 4 9 1660 0 1208 1357 1338 1330 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_4_9) (fun _ => v5_2_3_9) (fun _ => v5_2_4_8) (fun _ => v4_3_4_9) (by decide)
theorem v5_2_5_8 : Floor4 α 5 2 5 8 1648 :=
  floor4_step 5 2 5 8 1648 0 1196 1338 1337 1318 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_5_8) (fun _ => v5_2_4_8) (fun _ => v5_2_5_7) (fun _ => v4_3_5_8) (by decide)
theorem v5_2_6_7 : Floor4 α 5 2 6 7 1647 :=
  floor4_step 5 2 6 7 1647 0 1193 1337 1338 1316 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_6_7) (fun _ => v5_2_5_7) (fun _ => v5_2_6_6) (fun _ => v4_3_6_7) (by decide)
theorem v5_2_7_6 : Floor4 α 5 2 7 6 1647 :=
  floor4_step 5 2 7 6 1647 0 1193 1338 1337 1316 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_7_6) (fun _ => v5_2_6_6) (fun _ => v5_2_7_5) (fun _ => v4_3_7_6) (by decide)
theorem v5_2_8_5 : Floor4 α 5 2 8 5 1648 :=
  floor4_step 5 2 8 5 1648 0 1196 1337 1338 1318 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_8_5) (fun _ => v5_2_7_5) (fun _ => v5_2_8_4) (fun _ => v4_3_8_5) (by decide)
theorem v5_2_9_4 : Floor4 α 5 2 9 4 1660 :=
  floor4_step 5 2 9 4 1660 0 1208 1338 1357 1330 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_9_4) (fun _ => v5_2_8_4) (fun _ => v5_2_9_3) (fun _ => v4_3_9_4) (by decide)
theorem v5_2_10_3 : Floor4 α 5 2 10 3 1701 :=
  floor4_step 5 2 10 3 1701 0 1247 1357 1421 1369 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_10_3) (fun _ => v5_2_9_3) (fun _ => v5_2_10_2) (fun _ => v4_3_10_3) (by decide)
theorem v5_2_11_2 : Floor4 α 5 2 11 2 1804 :=
  floor4_step 5 2 11 2 1804 0 1341 1421 1574 1461 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_11_2) (fun _ => v5_2_10_2) (fun _ => v5_2_11_1) (fun _ => v4_3_11_2) (by decide)
theorem v5_2_12_1 : Floor4 α 5 2 12 1 2017 :=
  floor4_step 5 2 12 1 2017 0 1533 1574 1883 1649 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_12_1) (fun _ => v5_2_11_1) (fun _ => v5_2_12_0) (fun _ => v4_3_12_1) (by decide)
theorem v5_2_13_0 : Floor4 α 5 2 13 0 2412 :=
  floor4_step 5 2 13 0 2412 0 1883 1883 0 1999 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_13_0) (fun _ => v5_2_12_0) (fun _ => floor_zero _) (fun _ => v4_3_13_0) (by decide)
theorem v6_1_0_12 : Floor4 α 6 1 0 12 2279 :=
  floor4_step 6 1 0 12 2279 0 1768 0 1768 1883 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_0_12) (fun _ => floor_zero _) (fun _ => v6_1_0_11) (fun _ => v5_2_0_12) (by decide)
theorem v6_1_1_11 : Floor4 α 6 1 1 11 1932 :=
  floor4_step 6 1 1 11 1932 0 1457 1768 1502 1574 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_1_11) (fun _ => v6_1_0_11) (fun _ => v6_1_1_10) (fun _ => v5_2_1_11) (by decide)
theorem v6_1_2_10 : Floor4 α 6 1 2 10 1762 :=
  floor4_step 6 1 2 10 1762 0 1300 1502 1387 1421 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_2_10) (fun _ => v6_1_1_10) (fun _ => v6_1_2_9) (fun _ => v5_2_2_10) (by decide)
theorem v6_1_3_9 : Floor4 α 6 1 3 9 1691 :=
  floor4_step 6 1 3 9 1691 0 1234 1387 1349 1357 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_3_9) (fun _ => v6_1_2_9) (fun _ => v6_1_3_8) (fun _ => v5_2_3_9) (by decide)
theorem v6_1_4_8 : Floor4 α 6 1 4 8 1673 :=
  floor4_step 6 1 4 8 1673 0 1215 1349 1347 1338 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_4_8) (fun _ => v6_1_3_8) (fun _ => v6_1_4_7) (fun _ => v5_2_4_8) (by decide)
theorem v6_1_5_7 : Floor4 α 6 1 5 7 1673 :=
  floor4_step 6 1 5 7 1673 0 1214 1347 1352 1337 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_5_7) (fun _ => v6_1_4_7) (fun _ => v6_1_5_6) (fun _ => v5_2_5_7) (by decide)
theorem v6_1_6_6 : Floor4 α 6 1 6 6 1675 :=
  floor4_step 6 1 6 6 1675 0 1216 1352 1352 1338 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_6_6) (fun _ => v6_1_5_6) (fun _ => v6_1_6_5) (fun _ => v5_2_6_6) (by decide)
theorem v6_1_7_5 : Floor4 α 6 1 7 5 1673 :=
  floor4_step 6 1 7 5 1673 0 1214 1352 1347 1337 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_7_5) (fun _ => v6_1_6_5) (fun _ => v6_1_7_4) (fun _ => v5_2_7_5) (by decide)
theorem v6_1_8_4 : Floor4 α 6 1 8 4 1673 :=
  floor4_step 6 1 8 4 1673 0 1215 1347 1349 1338 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_8_4) (fun _ => v6_1_7_4) (fun _ => v6_1_8_3) (fun _ => v5_2_8_4) (by decide)
theorem v6_1_9_3 : Floor4 α 6 1 9 3 1691 :=
  floor4_step 6 1 9 3 1691 0 1234 1349 1387 1357 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_9_3) (fun _ => v6_1_8_3) (fun _ => v6_1_9_2) (fun _ => v5_2_9_3) (by decide)
theorem v6_1_10_2 : Floor4 α 6 1 10 2 1762 :=
  floor4_step 6 1 10 2 1762 0 1300 1387 1502 1421 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_10_2) (fun _ => v6_1_9_2) (fun _ => v6_1_10_1) (fun _ => v5_2_10_2) (by decide)
theorem v6_1_11_1 : Floor4 α 6 1 11 1 1932 :=
  floor4_step 6 1 11 1 1932 0 1457 1502 1768 1574 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_11_1) (fun _ => v6_1_10_1) (fun _ => v6_1_11_0) (fun _ => v5_2_11_1) (by decide)
theorem v6_1_12_0 : Floor4 α 6 1 12 0 2279 :=
  floor4_step 6 1 12 0 2279 0 1768 1768 0 1883 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_12_0) (fun _ => v6_1_11_0) (fun _ => floor_zero _) (fun _ => v5_2_12_0) (by decide)
theorem v6_2_0_11 : Floor4 α 6 2 0 11 2279 :=
  floor4_step 6 2 0 11 2279 0 1768 0 1768 1883 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_0_11) (fun _ => floor_zero _) (fun _ => v6_2_0_10) (fun _ => v5_3_0_11) (by decide)
theorem v6_2_1_10 : Floor4 α 6 2 1 10 1989 :=
  floor4_step 6 2 1 10 1989 0 1502 1768 1553 1622 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_1_10) (fun _ => v6_2_0_10) (fun _ => v6_2_1_9) (fun _ => v5_3_1_10) (by decide)
theorem v6_2_2_9 : Floor4 α 6 2 2 9 1864 :=
  floor4_step 6 2 2 9 1864 0 1387 1553 1475 1509 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_2_9) (fun _ => v6_2_1_9) (fun _ => v6_2_2_8) (fun _ => v5_3_2_9) (by decide)
theorem v6_2_3_8 : Floor4 α 6 2 3 8 1825 :=
  floor4_step 6 2 3 8 1825 0 1349 1475 1462 1472 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_3_8) (fun _ => v6_2_2_8) (fun _ => v6_2_3_7) (fun _ => v5_3_3_8) (by decide)
theorem v6_2_4_7 : Floor4 α 6 2 4 7 1824 :=
  floor4_step 6 2 4 7 1824 0 1347 1462 1470 1470 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_4_7) (fun _ => v6_2_3_7) (fun _ => v6_2_4_6) (fun _ => v5_3_4_7) (by decide)
theorem v6_2_5_6 : Floor4 α 6 2 5 6 1830 :=
  floor4_step 6 2 5 6 1830 0 1352 1470 1475 1474 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_5_6) (fun _ => v6_2_4_6) (fun _ => v6_2_5_5) (fun _ => v5_3_5_6) (by decide)
theorem v6_2_6_5 : Floor4 α 6 2 6 5 1830 :=
  floor4_step 6 2 6 5 1830 0 1352 1475 1470 1474 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_6_5) (fun _ => v6_2_5_5) (fun _ => v6_2_6_4) (fun _ => v5_3_6_5) (by decide)
theorem v6_2_7_4 : Floor4 α 6 2 7 4 1824 :=
  floor4_step 6 2 7 4 1824 0 1347 1470 1462 1470 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_7_4) (fun _ => v6_2_6_4) (fun _ => v6_2_7_3) (fun _ => v5_3_7_4) (by decide)
theorem v6_2_8_3 : Floor4 α 6 2 8 3 1825 :=
  floor4_step 6 2 8 3 1825 0 1349 1462 1475 1472 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_8_3) (fun _ => v6_2_7_3) (fun _ => v6_2_8_2) (fun _ => v5_3_8_3) (by decide)
theorem v6_2_9_2 : Floor4 α 6 2 9 2 1864 :=
  floor4_step 6 2 9 2 1864 0 1387 1475 1553 1509 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_9_2) (fun _ => v6_2_8_2) (fun _ => v6_2_9_1) (fun _ => v5_3_9_2) (by decide)
theorem v6_2_10_1 : Floor4 α 6 2 10 1 1989 :=
  floor4_step 6 2 10 1 1989 0 1502 1553 1768 1622 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_10_1) (fun _ => v6_2_9_1) (fun _ => v6_2_10_0) (fun _ => v5_3_10_1) (by decide)
theorem v6_2_11_0 : Floor4 α 6 2 11 0 2279 :=
  floor4_step 6 2 11 0 2279 0 1768 1768 0 1883 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_11_0) (fun _ => v6_2_10_0) (fun _ => floor_zero _) (fun _ => v5_3_11_0) (by decide)
theorem v7_1_0_10 : Floor4 α 7 1 0 10 2147 :=
  floor4_step 7 1 0 10 2147 0 1653 0 1653 1768 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_0_10) (fun _ => floor_zero _) (fun _ => v7_1_0_9) (fun _ => v6_2_0_10) (by decide)
theorem v7_1_1_9 : Floor4 α 7 1 1 9 1910 :=
  floor4_step 7 1 1 9 1910 0 1434 1653 1485 1553 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_1_9) (fun _ => v7_1_0_9) (fun _ => v7_1_1_8) (fun _ => v6_2_1_9) (by decide)
theorem v7_1_2_8 : Floor4 α 7 1 2 8 1825 :=
  floor4_step 7 1 2 8 1825 0 1354 1485 1440 1475 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_2_8) (fun _ => v7_1_1_8) (fun _ => v7_1_2_7) (fun _ => v6_2_2_8) (by decide)
theorem v7_1_3_7 : Floor4 α 7 1 3 7 1813 :=
  floor4_step 7 1 3 7 1813 0 1340 1440 1445 1462 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_3_7) (fun _ => v7_1_2_7) (fun _ => v7_1_3_6) (fun _ => v6_2_3_7) (by decide)
theorem v7_1_4_6 : Floor4 α 7 1 4 6 1823 :=
  floor4_step 7 1 4 6 1823 0 1349 1445 1456 1470 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_4_6) (fun _ => v7_1_3_6) (fun _ => v7_1_4_5) (fun _ => v6_2_4_6) (by decide)
theorem v7_1_5_5 : Floor4 α 7 1 5 5 1829 :=
  floor4_step 7 1 5 5 1829 0 1354 1456 1456 1475 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_5_5) (fun _ => v7_1_4_5) (fun _ => v7_1_5_4) (fun _ => v6_2_5_5) (by decide)
theorem v7_1_6_4 : Floor4 α 7 1 6 4 1823 :=
  floor4_step 7 1 6 4 1823 0 1349 1456 1445 1470 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_6_4) (fun _ => v7_1_5_4) (fun _ => v7_1_6_3) (fun _ => v6_2_6_4) (by decide)
theorem v7_1_7_3 : Floor4 α 7 1 7 3 1813 :=
  floor4_step 7 1 7 3 1813 0 1340 1445 1440 1462 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_7_3) (fun _ => v7_1_6_3) (fun _ => v7_1_7_2) (fun _ => v6_2_7_3) (by decide)
theorem v7_1_8_2 : Floor4 α 7 1 8 2 1825 :=
  floor4_step 7 1 8 2 1825 0 1354 1440 1485 1475 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_8_2) (fun _ => v7_1_7_2) (fun _ => v7_1_8_1) (fun _ => v6_2_8_2) (by decide)
theorem v7_1_9_1 : Floor4 α 7 1 9 1 1910 :=
  floor4_step 7 1 9 1 1910 0 1434 1485 1653 1553 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_9_1) (fun _ => v7_1_8_1) (fun _ => v7_1_9_0) (fun _ => v6_2_9_1) (by decide)
theorem v7_1_10_0 : Floor4 α 7 1 10 0 2147 :=
  floor4_step 7 1 10 0 2147 0 1653 1653 0 1768 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_10_0) (fun _ => v7_1_9_0) (fun _ => floor_zero _) (fun _ => v6_2_10_0) (by decide)
theorem v7_2_0_9 : Floor4 α 7 2 0 9 2147 :=
  floor4_step 7 2 0 9 2147 0 1653 0 1653 1768 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_0_9) (fun _ => floor_zero _) (fun _ => v7_2_0_8) (fun _ => v6_3_0_9) (by decide)
theorem v7_2_1_8 : Floor4 α 7 2 1 8 1968 :=
  floor4_step 7 2 1 8 1968 0 1485 1653 1533 1604 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_1_8) (fun _ => v7_2_0_8) (fun _ => v7_2_1_7) (fun _ => v6_3_1_8) (by decide)
theorem v7_2_2_7 : Floor4 α 7 2 2 7 1920 :=
  floor4_step 7 2 2 7 1920 0 1440 1533 1516 1560 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_2_7) (fun _ => v7_2_1_7) (fun _ => v7_2_2_6) (fun _ => v6_3_2_7) (by decide)
theorem v7_2_3_6 : Floor4 α 7 2 3 6 1927 :=
  floor4_step 7 2 3 6 1927 0 1445 1516 1530 1565 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_3_6) (fun _ => v7_2_2_6) (fun _ => v7_2_3_5) (fun _ => v6_3_3_6) (by decide)
theorem v7_2_4_5 : Floor4 α 7 2 4 5 1940 :=
  floor4_step 7 2 4 5 1940 0 1456 1530 1538 1577 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_4_5) (fun _ => v7_2_3_5) (fun _ => v7_2_4_4) (fun _ => v6_3_4_5) (by decide)
theorem v7_2_5_4 : Floor4 α 7 2 5 4 1940 :=
  floor4_step 7 2 5 4 1940 0 1456 1538 1530 1577 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_5_4) (fun _ => v7_2_4_4) (fun _ => v7_2_5_3) (fun _ => v6_3_5_4) (by decide)
theorem v7_2_6_3 : Floor4 α 7 2 6 3 1927 :=
  floor4_step 7 2 6 3 1927 0 1445 1530 1516 1565 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_6_3) (fun _ => v7_2_5_3) (fun _ => v7_2_6_2) (fun _ => v6_3_6_3) (by decide)
theorem v7_2_7_2 : Floor4 α 7 2 7 2 1920 :=
  floor4_step 7 2 7 2 1920 0 1440 1516 1533 1560 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_7_2) (fun _ => v7_2_6_2) (fun _ => v7_2_7_1) (fun _ => v6_3_7_2) (by decide)
theorem v7_2_8_1 : Floor4 α 7 2 8 1 1968 :=
  floor4_step 7 2 8 1 1968 0 1485 1533 1653 1604 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_8_1) (fun _ => v7_2_7_1) (fun _ => v7_2_8_0) (fun _ => v6_3_8_1) (by decide)
theorem v7_2_9_0 : Floor4 α 7 2 9 0 2147 :=
  floor4_step 7 2 9 0 2147 0 1653 1653 0 1768 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_9_0) (fun _ => v7_2_8_0) (fun _ => floor_zero _) (fun _ => v6_3_9_0) (by decide)
theorem v8_1_0_8 : Floor4 α 8 1 0 8 2015 :=
  floor4_step 8 1 0 8 2015 0 1538 0 1538 1653 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_0_8) (fun _ => floor_zero _) (fun _ => v8_1_0_7) (fun _ => v7_2_0_8) (by decide)
theorem v8_1_1_7 : Floor4 α 8 1 1 7 1885 :=
  floor4_step 8 1 1 7 1885 0 1417 1538 1459 1533 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_1_7) (fun _ => v8_1_0_7) (fun _ => v8_1_1_6) (fun _ => v7_2_1_7) (by decide)
theorem v8_1_2_6 : Floor4 α 8 1 2 6 1867 :=
  floor4_step 8 1 2 6 1867 0 1398 1459 1459 1516 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_2_6) (fun _ => v8_1_1_6) (fun _ => v8_1_2_5) (fun _ => v7_2_2_6) (by decide)
theorem v8_1_3_5 : Floor4 α 8 1 3 5 1882 :=
  floor4_step 8 1 3 5 1882 0 1411 1459 1474 1530 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_3_5) (fun _ => v8_1_2_5) (fun _ => v8_1_3_4) (fun _ => v7_2_3_5) (by decide)
theorem v8_1_4_4 : Floor4 α 8 1 4 4 1891 :=
  floor4_step 8 1 4 4 1891 0 1419 1474 1474 1538 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_4_4) (fun _ => v8_1_3_4) (fun _ => v8_1_4_3) (fun _ => v7_2_4_4) (by decide)
theorem v8_1_5_3 : Floor4 α 8 1 5 3 1882 :=
  floor4_step 8 1 5 3 1882 0 1411 1474 1459 1530 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_5_3) (fun _ => v8_1_4_3) (fun _ => v8_1_5_2) (fun _ => v7_2_5_3) (by decide)
theorem v8_1_6_2 : Floor4 α 8 1 6 2 1867 :=
  floor4_step 8 1 6 2 1867 0 1398 1459 1459 1516 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_6_2) (fun _ => v8_1_5_2) (fun _ => v8_1_6_1) (fun _ => v7_2_6_2) (by decide)
theorem v8_1_7_1 : Floor4 α 8 1 7 1 1885 :=
  floor4_step 8 1 7 1 1885 0 1417 1459 1538 1533 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_7_1) (fun _ => v8_1_6_1) (fun _ => v8_1_7_0) (fun _ => v7_2_7_1) (by decide)
theorem v8_1_8_0 : Floor4 α 8 1 8 0 2015 :=
  floor4_step 8 1 8 0 2015 0 1538 1538 0 1653 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_8_0) (fun _ => v8_1_7_0) (fun _ => floor_zero _) (fun _ => v7_2_8_0) (by decide)
theorem v8_2_0_7 : Floor4 α 8 2 0 7 2015 :=
  floor4_step 8 2 0 7 2015 0 1538 0 1538 1653 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_0_7) (fun _ => floor_zero _) (fun _ => v8_2_0_6) (fun _ => v7_3_0_7) (by decide)
theorem v8_2_1_6 : Floor4 α 8 2 1 6 1931 :=
  floor4_step 8 2 1 6 1931 0 1459 1538 1492 1575 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_1_6) (fun _ => v8_2_0_6) (fun _ => v8_2_1_5) (fun _ => v7_3_1_6) (by decide)
theorem v8_2_2_5 : Floor4 α 8 2 2 5 1932 :=
  floor4_step 8 2 2 5 1932 0 1459 1492 1502 1576 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_2_5) (fun _ => v8_2_1_5) (fun _ => v8_2_2_4) (fun _ => v7_3_2_5) (by decide)
theorem v8_2_3_4 : Floor4 α 8 2 3 4 1949 :=
  floor4_step 8 2 3 4 1949 0 1474 1502 1512 1592 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_3_4) (fun _ => v8_2_2_4) (fun _ => v8_2_3_3) (fun _ => v7_3_3_4) (by decide)
theorem v8_2_4_3 : Floor4 α 8 2 4 3 1949 :=
  floor4_step 8 2 4 3 1949 0 1474 1512 1502 1592 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_4_3) (fun _ => v8_2_3_3) (fun _ => v8_2_4_2) (fun _ => v7_3_4_3) (by decide)
theorem v8_2_5_2 : Floor4 α 8 2 5 2 1932 :=
  floor4_step 8 2 5 2 1932 0 1459 1502 1492 1576 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_5_2) (fun _ => v8_2_4_2) (fun _ => v8_2_5_1) (fun _ => v7_3_5_2) (by decide)
theorem v8_2_6_1 : Floor4 α 8 2 6 1 1931 :=
  floor4_step 8 2 6 1 1931 0 1459 1492 1538 1575 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_6_1) (fun _ => v8_2_5_1) (fun _ => v8_2_6_0) (fun _ => v7_3_6_1) (by decide)
theorem v8_2_7_0 : Floor4 α 8 2 7 0 2015 :=
  floor4_step 8 2 7 0 2015 0 1538 1538 0 1653 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_7_0) (fun _ => v8_2_6_0) (fun _ => floor_zero _) (fun _ => v7_3_7_0) (by decide)
theorem v9_1_0_6 : Floor4 α 9 1 0 6 1883 :=
  floor4_step 9 1 0 6 1883 0 1423 0 1423 1538 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_0_0_6) (fun _ => floor_zero _) (fun _ => v9_1_0_5) (fun _ => v8_2_0_6) (by decide)
theorem v9_1_1_5 : Floor4 α 9 1 1 5 1834 :=
  floor4_step 9 1 1 5 1834 0 1378 1423 1401 1492 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_0_1_5) (fun _ => v9_1_0_5) (fun _ => v9_1_1_4) (fun _ => v8_2_1_5) (by decide)
theorem v9_1_2_4 : Floor4 α 9 1 2 4 1844 :=
  floor4_step 9 1 2 4 1844 0 1388 1401 1413 1502 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_0_2_4) (fun _ => v9_1_1_4) (fun _ => v9_1_2_3) (fun _ => v8_2_2_4) (by decide)
theorem v9_1_3_3 : Floor4 α 9 1 3 3 1855 :=
  floor4_step 9 1 3 3 1855 0 1397 1413 1413 1512 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_0_3_3) (fun _ => v9_1_2_3) (fun _ => v9_1_3_2) (fun _ => v8_2_3_3) (by decide)
theorem v9_1_4_2 : Floor4 α 9 1 4 2 1844 :=
  floor4_step 9 1 4 2 1844 0 1388 1413 1401 1502 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_0_4_2) (fun _ => v9_1_3_2) (fun _ => v9_1_4_1) (fun _ => v8_2_4_2) (by decide)
theorem v9_1_5_1 : Floor4 α 9 1 5 1 1834 :=
  floor4_step 9 1 5 1 1834 0 1378 1401 1423 1492 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_0_5_1) (fun _ => v9_1_4_1) (fun _ => v9_1_5_0) (fun _ => v8_2_5_1) (by decide)
theorem v9_1_6_0 : Floor4 α 9 1 6 0 1883 :=
  floor4_step 9 1 6 0 1883 0 1423 1423 0 1538 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_0_6_0) (fun _ => v9_1_5_0) (fun _ => floor_zero _) (fun _ => v8_2_6_0) (by decide)
theorem v9_2_0_5 : Floor4 α 9 2 0 5 1883 :=
  floor4_step 9 2 0 5 1883 0 1423 0 1423 1538 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_1_0_5) (fun _ => floor_zero _) (fun _ => v9_2_0_4) (fun _ => v8_3_0_5) (by decide)
theorem v9_2_1_4 : Floor4 α 9 2 1 4 1858 :=
  floor4_step 9 2 1 4 1858 0 1401 1423 1415 1515 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_1_1_4) (fun _ => v9_2_0_4) (fun _ => v9_2_1_3) (fun _ => v8_3_1_4) (by decide)
theorem v9_2_2_3 : Floor4 α 9 2 2 3 1872 :=
  floor4_step 9 2 2 3 1872 0 1413 1415 1423 1528 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_1_2_3) (fun _ => v9_2_1_3) (fun _ => v9_2_2_2) (fun _ => v8_3_2_3) (by decide)
theorem v9_2_3_2 : Floor4 α 9 2 3 2 1872 :=
  floor4_step 9 2 3 2 1872 0 1413 1423 1415 1528 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_1_3_2) (fun _ => v9_2_2_2) (fun _ => v9_2_3_1) (fun _ => v8_3_3_2) (by decide)
theorem v9_2_4_1 : Floor4 α 9 2 4 1 1858 :=
  floor4_step 9 2 4 1 1858 0 1401 1415 1423 1515 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_1_4_1) (fun _ => v9_2_3_1) (fun _ => v9_2_4_0) (fun _ => v8_3_4_1) (by decide)
theorem v9_2_5_0 : Floor4 α 9 2 5 0 1883 :=
  floor4_step 9 2 5 0 1883 0 1423 1423 0 1538 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_1_5_0) (fun _ => v9_2_4_0) (fun _ => floor_zero _) (fun _ => v8_3_5_0) (by decide)
theorem v10_1_0_4 : Floor4 α 10 1 0 4 1751 :=
  floor4_step 10 1 0 4 1751 0 1310 0 1310 1423 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_0_0_4) (fun _ => floor_zero _) (fun _ => v10_1_0_3) (fun _ => v9_2_0_4) (by decide)
theorem v10_1_1_3 : Floor4 α 10 1 1 3 1743 :=
  floor4_step 10 1 1 3 1743 0 1303 1310 1310 1415 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_0_1_3) (fun _ => v10_1_0_3) (fun _ => v10_1_1_2) (fun _ => v9_2_1_3) (by decide)
theorem v10_1_2_2 : Floor4 α 10 1 2 2 1751 :=
  floor4_step 10 1 2 2 1751 0 1310 1310 1310 1423 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_0_2_2) (fun _ => v10_1_1_2) (fun _ => v10_1_2_1) (fun _ => v9_2_2_2) (by decide)
theorem v10_1_3_1 : Floor4 α 10 1 3 1 1743 :=
  floor4_step 10 1 3 1 1743 0 1303 1310 1310 1415 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_0_3_1) (fun _ => v10_1_2_1) (fun _ => v10_1_3_0) (fun _ => v9_2_3_1) (by decide)
theorem v10_1_4_0 : Floor4 α 10 1 4 0 1751 :=
  floor4_step 10 1 4 0 1751 0 1310 1310 0 1423 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_0_4_0) (fun _ => v10_1_3_0) (fun _ => floor_zero _) (fun _ => v9_2_4_0) (by decide)
theorem v10_2_0_3 : Floor4 α 10 2 0 3 1751 :=
  floor4_step 10 2 0 3 1751 0 1310 0 1310 1423 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_1_0_3) (fun _ => floor_zero _) (fun _ => v10_2_0_2) (fun _ => v9_3_0_3) (by decide)
theorem v10_2_1_2 : Floor4 α 10 2 1 2 1751 :=
  floor4_step 10 2 1 2 1751 0 1310 1310 1310 1423 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_1_1_2) (fun _ => v10_2_0_2) (fun _ => v10_2_1_1) (fun _ => v9_3_1_2) (by decide)
theorem v10_2_2_1 : Floor4 α 10 2 2 1 1751 :=
  floor4_step 10 2 2 1 1751 0 1310 1310 1310 1423 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_1_2_1) (fun _ => v10_2_1_1) (fun _ => v10_2_2_0) (fun _ => v9_3_2_1) (by decide)
theorem v10_2_3_0 : Floor4 α 10 2 3 0 1751 :=
  floor4_step 10 2 3 0 1751 0 1310 1310 0 1423 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_1_3_0) (fun _ => v10_2_2_0) (fun _ => floor_zero _) (fun _ => v9_3_3_0) (by decide)
theorem v11_1_0_2 : Floor4 α 11 1 0 2 1622 :=
  floor4_step 11 1 0 2 1622 0 1202 0 1202 1310 (by decide)
    (fun _ => floor_zero _) (fun _ => v11_0_0_2) (fun _ => floor_zero _) (fun _ => v11_1_0_1) (fun _ => v10_2_0_2) (by decide)
theorem v11_1_1_1 : Floor4 α 11 1 1 1 1622 :=
  floor4_step 11 1 1 1 1622 0 1202 1202 1202 1310 (by decide)
    (fun _ => floor_zero _) (fun _ => v11_0_1_1) (fun _ => v11_1_0_1) (fun _ => v11_1_1_0) (fun _ => v10_2_1_1) (by decide)
theorem v11_1_2_0 : Floor4 α 11 1 2 0 1622 :=
  floor4_step 11 1 2 0 1622 0 1202 1202 0 1310 (by decide)
    (fun _ => floor_zero _) (fun _ => v11_0_2_0) (fun _ => v11_1_1_0) (fun _ => floor_zero _) (fun _ => v10_2_2_0) (by decide)
theorem v11_2_0_1 : Floor4 α 11 2 0 1 1622 :=
  floor4_step 11 2 0 1 1622 0 1202 0 1202 1310 (by decide)
    (fun _ => floor_zero _) (fun _ => v11_1_0_1) (fun _ => floor_zero _) (fun _ => v11_2_0_0) (fun _ => v10_3_0_1) (by decide)
theorem v11_2_1_0 : Floor4 α 11 2 1 0 1622 :=
  floor4_step 11 2 1 0 1622 0 1202 1202 0 1310 (by decide)
    (fun _ => floor_zero _) (fun _ => v11_1_1_0) (fun _ => v11_2_0_0) (fun _ => floor_zero _) (fun _ => v10_3_1_0) (by decide)
theorem v12_1_0_0 : Floor4 α 12 1 0 0 1504 :=
  floor4_step 12 1 0 0 1504 0 1221 0 0 1202 (by decide)
    (fun _ => floor_zero _) (fun _ => v12_0_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v11_2_0_0) (by decide)
end SharpHyperbola.Mixed
