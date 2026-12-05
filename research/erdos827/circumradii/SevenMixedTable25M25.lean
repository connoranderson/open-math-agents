import SevenMixedTable25M24
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_0_0_25 : Floor4 α 0 0 0 25 3102 :=
  floor4_step 0 0 0 25 3102 0 0 0 2481 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_24) (fun _ => floor_zero _) (by decide)
theorem v0_0_1_24 : Floor4 α 0 0 1 24 2481 :=
  floor4_step 0 0 1 24 2481 0 0 2481 1964 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_24) (fun _ => v0_0_1_23) (fun _ => floor_zero _) (by decide)
theorem v0_0_2_23 : Floor4 α 0 0 2 23 2083 :=
  floor4_step 0 0 2 23 2083 0 0 1964 1640 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_1_23) (fun _ => v0_0_2_22) (fun _ => floor_zero _) (by decide)
theorem v0_0_3_22 : Floor4 α 0 0 3 22 1824 :=
  floor4_step 0 0 3 22 1824 0 0 1640 1434 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_2_22) (fun _ => v0_0_3_21) (fun _ => floor_zero _) (by decide)
theorem v0_0_4_21 : Floor4 α 0 0 4 21 1655 :=
  floor4_step 0 0 4 21 1655 0 0 1434 1303 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_3_21) (fun _ => v0_0_4_20) (fun _ => floor_zero _) (by decide)
theorem v0_0_5_20 : Floor4 α 0 0 5 20 1543 :=
  floor4_step 0 0 5 20 1543 0 0 1303 1217 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_4_20) (fun _ => v0_0_5_19) (fun _ => floor_zero _) (by decide)
theorem v0_0_6_19 : Floor4 α 0 0 6 19 1469 :=
  floor4_step 0 0 6 19 1469 0 0 1217 1161 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_5_19) (fun _ => v0_0_6_18) (fun _ => floor_zero _) (by decide)
theorem v0_0_7_18 : Floor4 α 0 0 7 18 1418 :=
  floor4_step 0 0 7 18 1418 0 0 1161 1123 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_6_18) (fun _ => v0_0_7_17) (fun _ => floor_zero _) (by decide)
theorem v0_0_8_17 : Floor4 α 0 0 8 17 1383 :=
  floor4_step 0 0 8 17 1383 0 0 1123 1098 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_7_17) (fun _ => v0_0_8_16) (fun _ => floor_zero _) (by decide)
theorem v0_0_9_16 : Floor4 α 0 0 9 16 1360 :=
  floor4_step 0 0 9 16 1360 0 0 1098 1082 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_8_16) (fun _ => v0_0_9_15) (fun _ => floor_zero _) (by decide)
theorem v0_0_10_15 : Floor4 α 0 0 10 15 1345 :=
  floor4_step 0 0 10 15 1345 0 0 1082 1072 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_9_15) (fun _ => v0_0_10_14) (fun _ => floor_zero _) (by decide)
theorem v0_0_11_14 : Floor4 α 0 0 11 14 1336 :=
  floor4_step 0 0 11 14 1336 0 0 1072 1066 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_10_14) (fun _ => v0_0_11_13) (fun _ => floor_zero _) (by decide)
theorem v0_0_12_13 : Floor4 α 0 0 12 13 1332 :=
  floor4_step 0 0 12 13 1332 0 0 1066 1064 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_11_13) (fun _ => v0_0_12_12) (fun _ => floor_zero _) (by decide)
theorem v0_0_13_12 : Floor4 α 0 0 13 12 1332 :=
  floor4_step 0 0 13 12 1332 0 0 1064 1066 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_12_12) (fun _ => v0_0_13_11) (fun _ => floor_zero _) (by decide)
theorem v0_0_14_11 : Floor4 α 0 0 14 11 1336 :=
  floor4_step 0 0 14 11 1336 0 0 1066 1072 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_13_11) (fun _ => v0_0_14_10) (fun _ => floor_zero _) (by decide)
theorem v0_0_15_10 : Floor4 α 0 0 15 10 1345 :=
  floor4_step 0 0 15 10 1345 0 0 1072 1082 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_14_10) (fun _ => v0_0_15_9) (fun _ => floor_zero _) (by decide)
theorem v0_0_16_9 : Floor4 α 0 0 16 9 1360 :=
  floor4_step 0 0 16 9 1360 0 0 1082 1098 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_15_9) (fun _ => v0_0_16_8) (fun _ => floor_zero _) (by decide)
theorem v0_0_17_8 : Floor4 α 0 0 17 8 1383 :=
  floor4_step 0 0 17 8 1383 0 0 1098 1123 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_16_8) (fun _ => v0_0_17_7) (fun _ => floor_zero _) (by decide)
theorem v0_0_18_7 : Floor4 α 0 0 18 7 1418 :=
  floor4_step 0 0 18 7 1418 0 0 1123 1161 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_17_7) (fun _ => v0_0_18_6) (fun _ => floor_zero _) (by decide)
theorem v0_0_19_6 : Floor4 α 0 0 19 6 1469 :=
  floor4_step 0 0 19 6 1469 0 0 1161 1217 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_18_6) (fun _ => v0_0_19_5) (fun _ => floor_zero _) (by decide)
theorem v0_0_20_5 : Floor4 α 0 0 20 5 1543 :=
  floor4_step 0 0 20 5 1543 0 0 1217 1303 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_19_5) (fun _ => v0_0_20_4) (fun _ => floor_zero _) (by decide)
theorem v0_0_21_4 : Floor4 α 0 0 21 4 1655 :=
  floor4_step 0 0 21 4 1655 0 0 1303 1434 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_20_4) (fun _ => v0_0_21_3) (fun _ => floor_zero _) (by decide)
theorem v0_0_22_3 : Floor4 α 0 0 22 3 1824 :=
  floor4_step 0 0 22 3 1824 0 0 1434 1640 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_21_3) (fun _ => v0_0_22_2) (fun _ => floor_zero _) (by decide)
theorem v0_0_23_2 : Floor4 α 0 0 23 2 2083 :=
  floor4_step 0 0 23 2 2083 0 0 1640 1964 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_22_2) (fun _ => v0_0_23_1) (fun _ => floor_zero _) (by decide)
theorem v0_0_24_1 : Floor4 α 0 0 24 1 2481 :=
  floor4_step 0 0 24 1 2481 0 0 1964 2481 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_23_1) (fun _ => v0_0_24_0) (fun _ => floor_zero _) (by decide)
theorem v0_0_25_0 : Floor4 α 0 0 25 0 3102 :=
  floor4_step 0 0 25 0 3102 0 0 2481 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_24_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_0_0_23 : Floor4 α 1 0 0 23 2956 :=
  floor4_step 1 0 0 23 2956 0 0 0 2354 2481 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_0_22) (fun _ => v0_1_0_23) (by decide)
theorem v1_0_1_22 : Floor4 α 1 0 1 22 2354 :=
  floor4_step 1 0 1 22 2354 0 0 2354 1854 1964 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_0_22) (fun _ => v1_0_1_21) (fun _ => v0_1_1_22) (by decide)
theorem v1_0_2_21 : Floor4 α 1 0 2 21 1968 :=
  floor4_step 1 0 2 21 1968 0 0 1854 1541 1640 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_1_21) (fun _ => v1_0_2_20) (fun _ => v0_1_2_21) (by decide)
theorem v1_0_3_20 : Floor4 α 1 0 3 20 1718 :=
  floor4_step 1 0 3 20 1718 0 0 1541 1343 1434 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_2_20) (fun _ => v1_0_3_19) (fun _ => v0_1_3_20) (by decide)
theorem v1_0_4_19 : Floor4 α 1 0 4 19 1556 :=
  floor4_step 1 0 4 19 1556 0 0 1343 1217 1303 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_3_19) (fun _ => v1_0_4_18) (fun _ => v0_1_4_19) (by decide)
theorem v1_0_5_18 : Floor4 α 1 0 5 18 1448 :=
  floor4_step 1 0 5 18 1448 0 0 1217 1135 1217 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_4_18) (fun _ => v1_0_5_17) (fun _ => v0_1_5_18) (by decide)
theorem v1_0_6_17 : Floor4 α 1 0 6 17 1375 :=
  floor4_step 1 0 6 17 1375 0 0 1135 1080 1161 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_5_17) (fun _ => v1_0_6_16) (fun _ => v0_1_6_17) (by decide)
theorem v1_0_7_16 : Floor4 α 1 0 7 16 1327 :=
  floor4_step 1 0 7 16 1327 0 0 1080 1045 1123 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_6_16) (fun _ => v1_0_7_15) (fun _ => v0_1_7_16) (by decide)
theorem v1_0_8_15 : Floor4 α 1 0 8 15 1294 :=
  floor4_step 1 0 8 15 1294 0 0 1045 1021 1098 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_7_15) (fun _ => v1_0_8_14) (fun _ => v0_1_8_15) (by decide)
theorem v1_0_9_14 : Floor4 α 1 0 9 14 1273 :=
  floor4_step 1 0 9 14 1273 0 0 1021 1007 1082 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_8_14) (fun _ => v1_0_9_13) (fun _ => v0_1_9_14) (by decide)
theorem v1_0_10_13 : Floor4 α 1 0 10 13 1261 :=
  floor4_step 1 0 10 13 1261 0 0 1007 999 1072 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_9_13) (fun _ => v1_0_10_12) (fun _ => v0_1_10_13) (by decide)
theorem v1_0_11_12 : Floor4 α 1 0 11 12 1254 :=
  floor4_step 1 0 11 12 1254 0 0 999 996 1066 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_10_12) (fun _ => v1_0_11_11) (fun _ => v0_1_11_12) (by decide)
theorem v1_0_12_11 : Floor4 α 1 0 12 11 1254 :=
  floor4_step 1 0 12 11 1254 0 0 996 999 1066 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_11_11) (fun _ => v1_0_12_10) (fun _ => v0_1_12_11) (by decide)
theorem v1_0_13_10 : Floor4 α 1 0 13 10 1261 :=
  floor4_step 1 0 13 10 1261 0 0 999 1007 1072 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_12_10) (fun _ => v1_0_13_9) (fun _ => v0_1_13_10) (by decide)
theorem v1_0_14_9 : Floor4 α 1 0 14 9 1273 :=
  floor4_step 1 0 14 9 1273 0 0 1007 1021 1082 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_13_9) (fun _ => v1_0_14_8) (fun _ => v0_1_14_9) (by decide)
theorem v1_0_15_8 : Floor4 α 1 0 15 8 1294 :=
  floor4_step 1 0 15 8 1294 0 0 1021 1045 1098 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_14_8) (fun _ => v1_0_15_7) (fun _ => v0_1_15_8) (by decide)
theorem v1_0_16_7 : Floor4 α 1 0 16 7 1327 :=
  floor4_step 1 0 16 7 1327 0 0 1045 1080 1123 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_15_7) (fun _ => v1_0_16_6) (fun _ => v0_1_16_7) (by decide)
theorem v1_0_17_6 : Floor4 α 1 0 17 6 1375 :=
  floor4_step 1 0 17 6 1375 0 0 1080 1135 1161 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_16_6) (fun _ => v1_0_17_5) (fun _ => v0_1_17_6) (by decide)
theorem v1_0_18_5 : Floor4 α 1 0 18 5 1448 :=
  floor4_step 1 0 18 5 1448 0 0 1135 1217 1217 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_17_5) (fun _ => v1_0_18_4) (fun _ => v0_1_18_5) (by decide)
theorem v1_0_19_4 : Floor4 α 1 0 19 4 1556 :=
  floor4_step 1 0 19 4 1556 0 0 1217 1343 1303 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_18_4) (fun _ => v1_0_19_3) (fun _ => v0_1_19_4) (by decide)
theorem v1_0_20_3 : Floor4 α 1 0 20 3 1718 :=
  floor4_step 1 0 20 3 1718 0 0 1343 1541 1434 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_19_3) (fun _ => v1_0_20_2) (fun _ => v0_1_20_3) (by decide)
theorem v1_0_21_2 : Floor4 α 1 0 21 2 1968 :=
  floor4_step 1 0 21 2 1968 0 0 1541 1854 1640 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_20_2) (fun _ => v1_0_21_1) (fun _ => v0_1_21_2) (by decide)
theorem v1_0_22_1 : Floor4 α 1 0 22 1 2354 :=
  floor4_step 1 0 22 1 2354 0 0 1854 2354 1964 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_21_1) (fun _ => v1_0_22_0) (fun _ => v0_1_22_1) (by decide)
theorem v1_0_23_0 : Floor4 α 1 0 23 0 2956 :=
  floor4_step 1 0 23 0 2956 0 0 2354 0 2481 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_22_0) (fun _ => floor_zero _) (fun _ => v0_1_23_0) (by decide)
theorem v2_0_0_21 : Floor4 α 2 0 0 21 2816 :=
  floor4_step 2 0 0 21 2816 0 0 0 2233 2354 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_20) (fun _ => v1_1_0_21) (by decide)
theorem v2_0_1_20 : Floor4 α 2 0 1 20 2233 :=
  floor4_step 2 0 1 20 2233 0 0 2233 1750 1854 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_20) (fun _ => v2_0_1_19) (fun _ => v1_1_1_20) (by decide)
theorem v2_0_2_19 : Floor4 α 2 0 2 19 1857 :=
  floor4_step 2 0 2 19 1857 0 0 1750 1446 1541 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_1_19) (fun _ => v2_0_2_18) (fun _ => v1_1_2_19) (by decide)
theorem v2_0_3_18 : Floor4 α 2 0 3 18 1615 :=
  floor4_step 2 0 3 18 1615 0 0 1446 1255 1343 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_2_18) (fun _ => v2_0_3_17) (fun _ => v1_1_3_18) (by decide)
theorem v2_0_4_17 : Floor4 α 2 0 4 17 1458 :=
  floor4_step 2 0 4 17 1458 0 0 1255 1133 1217 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_3_17) (fun _ => v2_0_4_16) (fun _ => v1_1_4_17) (by decide)
theorem v2_0_5_16 : Floor4 α 2 0 5 16 1354 :=
  floor4_step 2 0 5 16 1354 0 0 1133 1054 1135 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_4_16) (fun _ => v2_0_5_15) (fun _ => v1_1_5_16) (by decide)
theorem v2_0_6_15 : Floor4 α 2 0 6 15 1284 :=
  floor4_step 2 0 6 15 1284 0 0 1054 1002 1080 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_5_15) (fun _ => v2_0_6_14) (fun _ => v1_1_6_15) (by decide)
theorem v2_0_7_14 : Floor4 α 2 0 7 14 1238 :=
  floor4_step 2 0 7 14 1238 0 0 1002 969 1045 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_6_14) (fun _ => v2_0_7_13) (fun _ => v1_1_7_14) (by decide)
theorem v2_0_8_13 : Floor4 α 2 0 8 13 1208 :=
  floor4_step 2 0 8 13 1208 0 0 969 948 1021 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_7_13) (fun _ => v2_0_8_12) (fun _ => v1_1_8_13) (by decide)
theorem v2_0_9_12 : Floor4 α 2 0 9 12 1191 :=
  floor4_step 2 0 9 12 1191 0 0 948 937 1007 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_8_12) (fun _ => v2_0_9_11) (fun _ => v1_1_9_12) (by decide)
theorem v2_0_10_11 : Floor4 α 2 0 10 11 1182 :=
  floor4_step 2 0 10 11 1182 0 0 937 933 1000 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_9_11) (fun _ => v2_0_10_10) (fun _ => v1_1_10_11) (by decide)
theorem v2_0_11_10 : Floor4 α 2 0 11 10 1182 :=
  floor4_step 2 0 11 10 1182 0 0 933 937 1000 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_10_10) (fun _ => v2_0_11_9) (fun _ => v1_1_11_10) (by decide)
theorem v2_0_12_9 : Floor4 α 2 0 12 9 1191 :=
  floor4_step 2 0 12 9 1191 0 0 937 948 1007 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_11_9) (fun _ => v2_0_12_8) (fun _ => v1_1_12_9) (by decide)
theorem v2_0_13_8 : Floor4 α 2 0 13 8 1208 :=
  floor4_step 2 0 13 8 1208 0 0 948 969 1021 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_12_8) (fun _ => v2_0_13_7) (fun _ => v1_1_13_8) (by decide)
theorem v2_0_14_7 : Floor4 α 2 0 14 7 1238 :=
  floor4_step 2 0 14 7 1238 0 0 969 1002 1045 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_13_7) (fun _ => v2_0_14_6) (fun _ => v1_1_14_7) (by decide)
theorem v2_0_15_6 : Floor4 α 2 0 15 6 1284 :=
  floor4_step 2 0 15 6 1284 0 0 1002 1054 1080 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_14_6) (fun _ => v2_0_15_5) (fun _ => v1_1_15_6) (by decide)
theorem v2_0_16_5 : Floor4 α 2 0 16 5 1354 :=
  floor4_step 2 0 16 5 1354 0 0 1054 1133 1135 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_15_5) (fun _ => v2_0_16_4) (fun _ => v1_1_16_5) (by decide)
theorem v2_0_17_4 : Floor4 α 2 0 17 4 1458 :=
  floor4_step 2 0 17 4 1458 0 0 1133 1255 1217 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_16_4) (fun _ => v2_0_17_3) (fun _ => v1_1_17_4) (by decide)
theorem v2_0_18_3 : Floor4 α 2 0 18 3 1615 :=
  floor4_step 2 0 18 3 1615 0 0 1255 1446 1343 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_17_3) (fun _ => v2_0_18_2) (fun _ => v1_1_18_3) (by decide)
theorem v2_0_19_2 : Floor4 α 2 0 19 2 1857 :=
  floor4_step 2 0 19 2 1857 0 0 1446 1750 1541 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_18_2) (fun _ => v2_0_19_1) (fun _ => v1_1_19_2) (by decide)
theorem v2_0_20_1 : Floor4 α 2 0 20 1 2233 :=
  floor4_step 2 0 20 1 2233 0 0 1750 2233 1854 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_19_1) (fun _ => v2_0_20_0) (fun _ => v1_1_20_1) (by decide)
theorem v2_0_21_0 : Floor4 α 2 0 21 0 2816 :=
  floor4_step 2 0 21 0 2816 0 0 2233 0 2354 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_20_0) (fun _ => floor_zero _) (fun _ => v1_1_21_0) (by decide)
theorem v3_0_0_19 : Floor4 α 3 0 0 19 2679 :=
  floor4_step 3 0 0 19 2679 0 0 0 2114 2233 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_18) (fun _ => v2_1_0_19) (by decide)
theorem v3_0_1_18 : Floor4 α 3 0 1 18 2114 :=
  floor4_step 3 0 1 18 2114 0 0 2114 1648 1750 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_18) (fun _ => v3_0_1_17) (fun _ => v2_1_1_18) (by decide)
theorem v3_0_2_17 : Floor4 α 3 0 2 17 1755 :=
  floor4_step 3 0 2 17 1755 0 0 1648 1359 1448 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_1_17) (fun _ => v3_0_2_16) (fun _ => v2_1_2_17) (by decide)
theorem v3_0_3_16 : Floor4 α 3 0 3 16 1523 :=
  floor4_step 3 0 3 16 1523 0 0 1359 1176 1258 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_2_16) (fun _ => v3_0_3_15) (fun _ => v2_1_3_16) (by decide)
theorem v3_0_4_15 : Floor4 α 3 0 4 15 1373 :=
  floor4_step 3 0 4 15 1373 0 0 1176 1062 1137 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_3_15) (fun _ => v3_0_4_14) (fun _ => v2_1_4_15) (by decide)
theorem v3_0_5_14 : Floor4 α 3 0 5 14 1276 :=
  floor4_step 3 0 5 14 1276 0 0 1062 989 1059 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_4_14) (fun _ => v3_0_5_13) (fun _ => v2_1_5_14) (by decide)
theorem v3_0_6_13 : Floor4 α 3 0 6 13 1213 :=
  floor4_step 3 0 6 13 1213 0 0 989 944 1009 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_5_13) (fun _ => v3_0_6_12) (fun _ => v2_1_6_13) (by decide)
theorem v3_0_7_12 : Floor4 α 3 0 7 12 1175 :=
  floor4_step 3 0 7 12 1175 0 0 944 918 977 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_6_12) (fun _ => v3_0_7_11) (fun _ => v2_1_7_12) (by decide)
theorem v3_0_8_11 : Floor4 α 3 0 8 11 1153 :=
  floor4_step 3 0 8 11 1153 0 0 918 905 960 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_7_11) (fun _ => v3_0_8_10) (fun _ => v2_1_8_11) (by decide)
theorem v3_0_9_10 : Floor4 α 3 0 9 10 1143 :=
  floor4_step 3 0 9 10 1143 0 0 905 900 951 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_8_10) (fun _ => v3_0_9_9) (fun _ => v2_1_9_10) (by decide)
theorem v3_0_10_9 : Floor4 α 3 0 10 9 1143 :=
  floor4_step 3 0 10 9 1143 0 0 900 905 951 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_9_9) (fun _ => v3_0_10_8) (fun _ => v2_1_10_9) (by decide)
theorem v3_0_11_8 : Floor4 α 3 0 11 8 1153 :=
  floor4_step 3 0 11 8 1153 0 0 905 918 960 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_10_8) (fun _ => v3_0_11_7) (fun _ => v2_1_11_8) (by decide)
theorem v3_0_12_7 : Floor4 α 3 0 12 7 1175 :=
  floor4_step 3 0 12 7 1175 0 0 918 944 977 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_11_7) (fun _ => v3_0_12_6) (fun _ => v2_1_12_7) (by decide)
theorem v3_0_13_6 : Floor4 α 3 0 13 6 1213 :=
  floor4_step 3 0 13 6 1213 0 0 944 989 1009 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_12_6) (fun _ => v3_0_13_5) (fun _ => v2_1_13_6) (by decide)
theorem v3_0_14_5 : Floor4 α 3 0 14 5 1276 :=
  floor4_step 3 0 14 5 1276 0 0 989 1062 1059 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_13_5) (fun _ => v3_0_14_4) (fun _ => v2_1_14_5) (by decide)
theorem v3_0_15_4 : Floor4 α 3 0 15 4 1373 :=
  floor4_step 3 0 15 4 1373 0 0 1062 1176 1137 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_14_4) (fun _ => v3_0_15_3) (fun _ => v2_1_15_4) (by decide)
theorem v3_0_16_3 : Floor4 α 3 0 16 3 1523 :=
  floor4_step 3 0 16 3 1523 0 0 1176 1359 1258 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_15_3) (fun _ => v3_0_16_2) (fun _ => v2_1_16_3) (by decide)
theorem v3_0_17_2 : Floor4 α 3 0 17 2 1755 :=
  floor4_step 3 0 17 2 1755 0 0 1359 1648 1448 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_16_2) (fun _ => v3_0_17_1) (fun _ => v2_1_17_2) (by decide)
theorem v3_0_18_1 : Floor4 α 3 0 18 1 2114 :=
  floor4_step 3 0 18 1 2114 0 0 1648 2114 1750 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_17_1) (fun _ => v3_0_18_0) (fun _ => v2_1_18_1) (by decide)
theorem v3_0_19_0 : Floor4 α 3 0 19 0 2679 :=
  floor4_step 3 0 19 0 2679 0 0 2114 0 2233 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_18_0) (fun _ => floor_zero _) (fun _ => v2_1_19_0) (by decide)
theorem v4_0_0_17 : Floor4 α 4 0 0 17 2545 :=
  floor4_step 4 0 0 17 2545 0 0 0 1999 2114 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_16) (fun _ => v3_1_0_17) (by decide)
theorem v4_0_1_16 : Floor4 α 4 0 1 16 2008 :=
  floor4_step 4 0 1 16 2008 0 0 1999 1558 1654 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_16) (fun _ => v4_0_1_15) (fun _ => v3_1_1_16) (by decide)
theorem v4_0_2_15 : Floor4 α 4 0 2 15 1673 :=
  floor4_step 4 0 2 15 1673 0 0 1558 1291 1371 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_1_15) (fun _ => v4_0_2_14) (fun _ => v3_1_2_15) (by decide)
theorem v4_0_3_14 : Floor4 α 4 0 3 14 1466 :=
  floor4_step 4 0 3 14 1466 0 0 1291 1132 1198 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_2_14) (fun _ => v4_0_3_13) (fun _ => v3_1_3_14) (by decide)
theorem v4_0_4_13 : Floor4 α 4 0 4 13 1338 :=
  floor4_step 4 0 4 13 1338 0 0 1132 1038 1091 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_3_13) (fun _ => v4_0_4_12) (fun _ => v3_1_4_13) (by decide)
theorem v4_0_5_12 : Floor4 α 4 0 5 12 1261 :=
  floor4_step 4 0 5 12 1261 0 0 1038 984 1026 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_4_12) (fun _ => v4_0_5_11) (fun _ => v3_1_5_12) (by decide)
theorem v4_0_6_11 : Floor4 α 4 0 6 11 1217 :=
  floor4_step 4 0 6 11 1217 0 0 984 956 988 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_5_11) (fun _ => v4_0_6_10) (fun _ => v3_1_6_11) (by decide)
theorem v4_0_7_10 : Floor4 α 4 0 7 10 1193 :=
  floor4_step 4 0 7 10 1193 0 0 956 943 967 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_6_10) (fun _ => v4_0_7_9) (fun _ => v3_1_7_10) (by decide)
theorem v4_0_8_9 : Floor4 α 4 0 8 9 1183 :=
  floor4_step 4 0 8 9 1183 0 0 943 939 958 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_7_9) (fun _ => v4_0_8_8) (fun _ => v3_1_8_9) (by decide)
theorem v4_0_9_8 : Floor4 α 4 0 9 8 1183 :=
  floor4_step 4 0 9 8 1183 0 0 939 943 958 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_8_8) (fun _ => v4_0_9_7) (fun _ => v3_1_9_8) (by decide)
theorem v4_0_10_7 : Floor4 α 4 0 10 7 1193 :=
  floor4_step 4 0 10 7 1193 0 0 943 956 967 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_9_7) (fun _ => v4_0_10_6) (fun _ => v3_1_10_7) (by decide)
theorem v4_0_11_6 : Floor4 α 4 0 11 6 1217 :=
  floor4_step 4 0 11 6 1217 0 0 956 984 988 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_10_6) (fun _ => v4_0_11_5) (fun _ => v3_1_11_6) (by decide)
theorem v4_0_12_5 : Floor4 α 4 0 12 5 1261 :=
  floor4_step 4 0 12 5 1261 0 0 984 1038 1026 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_11_5) (fun _ => v4_0_12_4) (fun _ => v3_1_12_5) (by decide)
theorem v4_0_13_4 : Floor4 α 4 0 13 4 1338 :=
  floor4_step 4 0 13 4 1338 0 0 1038 1132 1091 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_12_4) (fun _ => v4_0_13_3) (fun _ => v3_1_13_4) (by decide)
theorem v4_0_14_3 : Floor4 α 4 0 14 3 1466 :=
  floor4_step 4 0 14 3 1466 0 0 1132 1291 1198 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_13_3) (fun _ => v4_0_14_2) (fun _ => v3_1_14_3) (by decide)
theorem v4_0_15_2 : Floor4 α 4 0 15 2 1673 :=
  floor4_step 4 0 15 2 1673 0 0 1291 1558 1371 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_14_2) (fun _ => v4_0_15_1) (fun _ => v3_1_15_2) (by decide)
theorem v4_0_16_1 : Floor4 α 4 0 16 1 2008 :=
  floor4_step 4 0 16 1 2008 0 0 1558 1999 1654 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_15_1) (fun _ => v4_0_16_0) (fun _ => v3_1_16_1) (by decide)
theorem v4_0_17_0 : Floor4 α 4 0 17 0 2545 :=
  floor4_step 4 0 17 0 2545 0 0 1999 0 2114 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_16_0) (fun _ => floor_zero _) (fun _ => v3_1_17_0) (by decide)
theorem v5_0_0_15 : Floor4 α 5 0 0 15 2412 :=
  floor4_step 5 0 0 15 2412 0 0 0 1883 1999 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_0_14) (fun _ => v4_1_0_15) (by decide)
theorem v5_0_1_14 : Floor4 α 5 0 1 14 1933 :=
  floor4_step 5 0 1 14 1933 0 0 1883 1497 1581 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_0_14) (fun _ => v5_0_1_13) (fun _ => v4_1_1_14) (by decide)
theorem v5_0_2_13 : Floor4 α 5 0 2 13 1645 :=
  floor4_step 5 0 2 13 1645 0 0 1497 1274 1333 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_1_13) (fun _ => v5_0_2_12) (fun _ => v4_1_2_13) (by decide)
theorem v5_0_3_12 : Floor4 α 5 0 3 12 1478 :=
  floor4_step 5 0 3 12 1478 0 0 1274 1153 1190 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_2_12) (fun _ => v5_0_3_11) (fun _ => v4_1_3_12) (by decide)
theorem v5_0_4_11 : Floor4 α 5 0 4 11 1387 :=
  floor4_step 5 0 4 11 1387 0 0 1153 1092 1110 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_3_11) (fun _ => v5_0_4_10) (fun _ => v4_1_4_11) (by decide)
theorem v5_0_5_10 : Floor4 α 5 0 5 10 1340 :=
  floor4_step 5 0 5 10 1340 0 0 1092 1065 1069 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_4_10) (fun _ => v5_0_5_9) (fun _ => v4_1_5_10) (by decide)
theorem v5_0_6_9 : Floor4 α 5 0 6 9 1320 :=
  floor4_step 5 0 6 9 1320 0 0 1065 1056 1050 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_5_9) (fun _ => v5_0_6_8) (fun _ => v4_1_6_9) (by decide)
theorem v5_0_7_8 : Floor4 α 5 0 7 8 1313 :=
  floor4_step 5 0 7 8 1313 0 0 1056 1054 1043 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_6_8) (fun _ => v5_0_7_7) (fun _ => v4_1_7_8) (by decide)
theorem v5_0_8_7 : Floor4 α 5 0 8 7 1313 :=
  floor4_step 5 0 8 7 1313 0 0 1054 1056 1043 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_7_7) (fun _ => v5_0_8_6) (fun _ => v4_1_8_7) (by decide)
theorem v5_0_9_6 : Floor4 α 5 0 9 6 1320 :=
  floor4_step 5 0 9 6 1320 0 0 1056 1065 1050 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_8_6) (fun _ => v5_0_9_5) (fun _ => v4_1_9_6) (by decide)
theorem v5_0_10_5 : Floor4 α 5 0 10 5 1340 :=
  floor4_step 5 0 10 5 1340 0 0 1065 1092 1069 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_9_5) (fun _ => v5_0_10_4) (fun _ => v4_1_10_5) (by decide)
theorem v5_0_11_4 : Floor4 α 5 0 11 4 1387 :=
  floor4_step 5 0 11 4 1387 0 0 1092 1153 1110 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_10_4) (fun _ => v5_0_11_3) (fun _ => v4_1_11_4) (by decide)
theorem v5_0_12_3 : Floor4 α 5 0 12 3 1478 :=
  floor4_step 5 0 12 3 1478 0 0 1153 1274 1190 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_11_3) (fun _ => v5_0_12_2) (fun _ => v4_1_12_3) (by decide)
theorem v5_0_13_2 : Floor4 α 5 0 13 2 1645 :=
  floor4_step 5 0 13 2 1645 0 0 1274 1497 1333 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_12_2) (fun _ => v5_0_13_1) (fun _ => v4_1_13_2) (by decide)
theorem v5_0_14_1 : Floor4 α 5 0 14 1 1933 :=
  floor4_step 5 0 14 1 1933 0 0 1497 1883 1581 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_13_1) (fun _ => v5_0_14_0) (fun _ => v4_1_14_1) (by decide)
theorem v5_0_15_0 : Floor4 α 5 0 15 0 2412 :=
  floor4_step 5 0 15 0 2412 0 0 1883 0 1999 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_14_0) (fun _ => floor_zero _) (fun _ => v4_1_15_0) (by decide)
theorem v6_0_0_13 : Floor4 α 6 0 0 13 2279 :=
  floor4_step 6 0 0 13 2279 0 0 0 1768 1883 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_0_12) (fun _ => v5_1_0_13) (by decide)
theorem v6_0_1_12 : Floor4 α 6 0 1 12 1883 :=
  floor4_step 6 0 1 12 1883 0 0 1768 1457 1533 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_0_12) (fun _ => v6_0_1_11) (fun _ => v5_1_1_12) (by decide)
theorem v6_0_2_11 : Floor4 α 6 0 2 11 1666 :=
  floor4_step 6 0 2 11 1666 0 0 1457 1300 1341 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_1_11) (fun _ => v6_0_2_10) (fun _ => v5_1_2_11) (by decide)
theorem v6_0_3_10 : Floor4 α 6 0 3 10 1561 :=
  floor4_step 6 0 3 10 1561 0 0 1300 1234 1247 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_2_10) (fun _ => v6_0_3_9) (fun _ => v5_1_3_10) (by decide)
theorem v6_0_4_9 : Floor4 α 6 0 4 9 1519 :=
  floor4_step 6 0 4 9 1519 0 0 1234 1215 1208 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_3_9) (fun _ => v6_0_4_8) (fun _ => v5_1_4_9) (by decide)
theorem v6_0_5_8 : Floor4 α 6 0 5 8 1507 :=
  floor4_step 6 0 5 8 1507 0 0 1215 1214 1196 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_4_8) (fun _ => v6_0_5_7) (fun _ => v5_1_5_8) (by decide)
theorem v6_0_6_7 : Floor4 α 6 0 6 7 1506 :=
  floor4_step 6 0 6 7 1506 0 0 1214 1216 1193 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_5_7) (fun _ => v6_0_6_6) (fun _ => v5_1_6_7) (by decide)
theorem v6_0_7_6 : Floor4 α 6 0 7 6 1506 :=
  floor4_step 6 0 7 6 1506 0 0 1216 1214 1193 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_6_6) (fun _ => v6_0_7_5) (fun _ => v5_1_7_6) (by decide)
theorem v6_0_8_5 : Floor4 α 6 0 8 5 1507 :=
  floor4_step 6 0 8 5 1507 0 0 1214 1215 1196 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_7_5) (fun _ => v6_0_8_4) (fun _ => v5_1_8_5) (by decide)
theorem v6_0_9_4 : Floor4 α 6 0 9 4 1519 :=
  floor4_step 6 0 9 4 1519 0 0 1215 1234 1208 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_8_4) (fun _ => v6_0_9_3) (fun _ => v5_1_9_4) (by decide)
theorem v6_0_10_3 : Floor4 α 6 0 10 3 1561 :=
  floor4_step 6 0 10 3 1561 0 0 1234 1300 1247 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_9_3) (fun _ => v6_0_10_2) (fun _ => v5_1_10_3) (by decide)
theorem v6_0_11_2 : Floor4 α 6 0 11 2 1666 :=
  floor4_step 6 0 11 2 1666 0 0 1300 1457 1341 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_10_2) (fun _ => v6_0_11_1) (fun _ => v5_1_11_2) (by decide)
theorem v6_0_12_1 : Floor4 α 6 0 12 1 1883 :=
  floor4_step 6 0 12 1 1883 0 0 1457 1768 1533 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_11_1) (fun _ => v6_0_12_0) (fun _ => v5_1_12_1) (by decide)
theorem v6_0_13_0 : Floor4 α 6 0 13 0 2279 :=
  floor4_step 6 0 13 0 2279 0 0 1768 0 1883 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_12_0) (fun _ => floor_zero _) (fun _ => v5_1_13_0) (by decide)
theorem v7_0_0_11 : Floor4 α 7 0 0 11 2147 :=
  floor4_step 7 0 0 11 2147 0 0 0 1653 1768 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_0_10) (fun _ => v6_1_0_11) (by decide)
theorem v7_0_1_10 : Floor4 α 7 0 1 10 1852 :=
  floor4_step 7 0 1 10 1852 0 0 1653 1434 1502 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_0_10) (fun _ => v7_0_1_9) (fun _ => v6_1_1_10) (by decide)
theorem v7_0_2_9 : Floor4 α 7 0 2 9 1724 :=
  floor4_step 7 0 2 9 1724 0 0 1434 1354 1387 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_1_9) (fun _ => v7_0_2_8) (fun _ => v6_1_2_9) (by decide)
theorem v7_0_3_8 : Floor4 α 7 0 3 8 1684 :=
  floor4_step 7 0 3 8 1684 0 0 1354 1340 1349 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_2_8) (fun _ => v7_0_3_7) (fun _ => v6_1_3_8) (by decide)
theorem v7_0_4_7 : Floor4 α 7 0 4 7 1684 :=
  floor4_step 7 0 4 7 1684 0 0 1340 1349 1347 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_3_7) (fun _ => v7_0_4_6) (fun _ => v6_1_4_7) (by decide)
theorem v7_0_5_6 : Floor4 α 7 0 5 6 1690 :=
  floor4_step 7 0 5 6 1690 0 0 1349 1354 1352 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_4_6) (fun _ => v7_0_5_5) (fun _ => v6_1_5_6) (by decide)
theorem v7_0_6_5 : Floor4 α 7 0 6 5 1690 :=
  floor4_step 7 0 6 5 1690 0 0 1354 1349 1352 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_5_5) (fun _ => v7_0_6_4) (fun _ => v6_1_6_5) (by decide)
theorem v7_0_7_4 : Floor4 α 7 0 7 4 1684 :=
  floor4_step 7 0 7 4 1684 0 0 1349 1340 1347 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_6_4) (fun _ => v7_0_7_3) (fun _ => v6_1_7_4) (by decide)
theorem v7_0_8_3 : Floor4 α 7 0 8 3 1684 :=
  floor4_step 7 0 8 3 1684 0 0 1340 1354 1349 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_7_3) (fun _ => v7_0_8_2) (fun _ => v6_1_8_3) (by decide)
theorem v7_0_9_2 : Floor4 α 7 0 9 2 1724 :=
  floor4_step 7 0 9 2 1724 0 0 1354 1434 1387 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_8_2) (fun _ => v7_0_9_1) (fun _ => v6_1_9_2) (by decide)
theorem v7_0_10_1 : Floor4 α 7 0 10 1 1852 :=
  floor4_step 7 0 10 1 1852 0 0 1434 1653 1502 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_9_1) (fun _ => v7_0_10_0) (fun _ => v6_1_10_1) (by decide)
theorem v7_0_11_0 : Floor4 α 7 0 11 0 2147 :=
  floor4_step 7 0 11 0 2147 0 0 1653 0 1768 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_10_0) (fun _ => floor_zero _) (fun _ => v6_1_11_0) (by decide)
theorem v8_0_0_9 : Floor4 α 8 0 0 9 2015 :=
  floor4_step 8 0 0 9 2015 0 0 0 1538 1653 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_0_8) (fun _ => v7_1_0_9) (by decide)
theorem v8_0_1_8 : Floor4 α 8 0 1 8 1832 :=
  floor4_step 8 0 1 8 1832 0 0 1538 1417 1485 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_0_8) (fun _ => v8_0_1_7) (fun _ => v7_1_1_8) (by decide)
theorem v8_0_2_7 : Floor4 α 8 0 2 7 1783 :=
  floor4_step 8 0 2 7 1783 0 0 1417 1398 1440 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_1_7) (fun _ => v8_0_2_6) (fun _ => v7_1_2_7) (by decide)
theorem v8_0_3_6 : Floor4 α 8 0 3 6 1789 :=
  floor4_step 8 0 3 6 1789 0 0 1398 1411 1445 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_2_6) (fun _ => v8_0_3_5) (fun _ => v7_1_3_6) (by decide)
theorem v8_0_4_5 : Floor4 α 8 0 4 5 1802 :=
  floor4_step 8 0 4 5 1802 0 0 1411 1419 1456 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_3_5) (fun _ => v8_0_4_4) (fun _ => v7_1_4_5) (by decide)
theorem v8_0_5_4 : Floor4 α 8 0 5 4 1802 :=
  floor4_step 8 0 5 4 1802 0 0 1419 1411 1456 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_4_4) (fun _ => v8_0_5_3) (fun _ => v7_1_5_4) (by decide)
theorem v8_0_6_3 : Floor4 α 8 0 6 3 1789 :=
  floor4_step 8 0 6 3 1789 0 0 1411 1398 1445 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_5_3) (fun _ => v8_0_6_2) (fun _ => v7_1_6_3) (by decide)
theorem v8_0_7_2 : Floor4 α 8 0 7 2 1783 :=
  floor4_step 8 0 7 2 1783 0 0 1398 1417 1440 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_6_2) (fun _ => v8_0_7_1) (fun _ => v7_1_7_2) (by decide)
theorem v8_0_8_1 : Floor4 α 8 0 8 1 1832 :=
  floor4_step 8 0 8 1 1832 0 0 1417 1538 1485 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_7_1) (fun _ => v8_0_8_0) (fun _ => v7_1_8_1) (by decide)
theorem v8_0_9_0 : Floor4 α 8 0 9 0 2015 :=
  floor4_step 8 0 9 0 2015 0 0 1538 0 1653 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_8_0) (fun _ => floor_zero _) (fun _ => v7_1_9_0) (by decide)
theorem v9_0_0_7 : Floor4 α 9 0 0 7 1883 :=
  floor4_step 9 0 0 7 1883 0 0 0 1423 1538 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_0_6) (fun _ => v8_1_0_7) (by decide)
theorem v9_0_1_6 : Floor4 α 9 0 1 6 1798 :=
  floor4_step 9 0 1 6 1798 0 0 1423 1378 1459 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_0_6) (fun _ => v9_0_1_5) (fun _ => v8_1_1_6) (by decide)
theorem v9_0_2_5 : Floor4 α 9 0 2 5 1798 :=
  floor4_step 9 0 2 5 1798 0 0 1378 1388 1459 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_1_5) (fun _ => v9_0_2_4) (fun _ => v8_1_2_5) (by decide)
theorem v9_0_3_4 : Floor4 α 9 0 3 4 1815 :=
  floor4_step 9 0 3 4 1815 0 0 1388 1397 1474 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_2_4) (fun _ => v9_0_3_3) (fun _ => v8_1_3_4) (by decide)
theorem v9_0_4_3 : Floor4 α 9 0 4 3 1815 :=
  floor4_step 9 0 4 3 1815 0 0 1397 1388 1474 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_3_3) (fun _ => v9_0_4_2) (fun _ => v8_1_4_3) (by decide)
theorem v9_0_5_2 : Floor4 α 9 0 5 2 1798 :=
  floor4_step 9 0 5 2 1798 0 0 1388 1378 1459 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_4_2) (fun _ => v9_0_5_1) (fun _ => v8_1_5_2) (by decide)
theorem v9_0_6_1 : Floor4 α 9 0 6 1 1798 :=
  floor4_step 9 0 6 1 1798 0 0 1378 1423 1459 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_5_1) (fun _ => v9_0_6_0) (fun _ => v8_1_6_1) (by decide)
theorem v9_0_7_0 : Floor4 α 9 0 7 0 1883 :=
  floor4_step 9 0 7 0 1883 0 0 1423 0 1538 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_6_0) (fun _ => floor_zero _) (fun _ => v8_1_7_0) (by decide)
theorem v10_0_0_5 : Floor4 α 10 0 0 5 1751 :=
  floor4_step 10 0 0 5 1751 0 0 0 1310 1423 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_0_0_4) (fun _ => v9_1_0_5) (by decide)
theorem v10_0_1_4 : Floor4 α 10 0 1 4 1728 :=
  floor4_step 10 0 1 4 1728 0 0 1310 1303 1401 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_0_0_4) (fun _ => v10_0_1_3) (fun _ => v9_1_1_4) (by decide)
theorem v10_0_2_3 : Floor4 α 10 0 2 3 1740 :=
  floor4_step 10 0 2 3 1740 0 0 1303 1310 1413 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_0_1_3) (fun _ => v10_0_2_2) (fun _ => v9_1_2_3) (by decide)
theorem v10_0_3_2 : Floor4 α 10 0 3 2 1740 :=
  floor4_step 10 0 3 2 1740 0 0 1310 1303 1413 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_0_2_2) (fun _ => v10_0_3_1) (fun _ => v9_1_3_2) (by decide)
theorem v10_0_4_1 : Floor4 α 10 0 4 1 1728 :=
  floor4_step 10 0 4 1 1728 0 0 1303 1310 1401 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_0_3_1) (fun _ => v10_0_4_0) (fun _ => v9_1_4_1) (by decide)
theorem v10_0_5_0 : Floor4 α 10 0 5 0 1751 :=
  floor4_step 10 0 5 0 1751 0 0 1310 0 1423 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_0_4_0) (fun _ => floor_zero _) (fun _ => v9_1_5_0) (by decide)
theorem v11_0_0_3 : Floor4 α 11 0 0 3 1622 :=
  floor4_step 11 0 0 3 1622 0 0 0 1202 1310 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v11_0_0_2) (fun _ => v10_1_0_3) (by decide)
theorem v11_0_1_2 : Floor4 α 11 0 1 2 1622 :=
  floor4_step 11 0 1 2 1622 0 0 1202 1202 1310 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v11_0_0_2) (fun _ => v11_0_1_1) (fun _ => v10_1_1_2) (by decide)
theorem v11_0_2_1 : Floor4 α 11 0 2 1 1622 :=
  floor4_step 11 0 2 1 1622 0 0 1202 1202 1310 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v11_0_1_1) (fun _ => v11_0_2_0) (fun _ => v10_1_2_1) (by decide)
theorem v11_0_3_0 : Floor4 α 11 0 3 0 1622 :=
  floor4_step 11 0 3 0 1622 0 0 1202 0 1310 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v11_0_2_0) (fun _ => floor_zero _) (fun _ => v10_1_3_0) (by decide)
theorem v12_0_0_1 : Floor4 α 12 0 0 1 1504 :=
  floor4_step 12 0 0 1 1504 0 0 0 1221 1202 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v12_0_0_0) (fun _ => v11_1_0_1) (by decide)
theorem v12_0_1_0 : Floor4 α 12 0 1 0 1504 :=
  floor4_step 12 0 1 0 1504 0 0 1221 0 1202 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v12_0_0_0) (fun _ => floor_zero _) (fun _ => v11_1_1_0) (by decide)
end SharpHyperbola.Mixed
