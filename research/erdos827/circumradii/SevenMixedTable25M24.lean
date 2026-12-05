import SevenMixedTable25M23
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_0_0_24 : Floor4 α 0 0 0 24 2481 :=
  floor4_step 0 0 0 24 2481 0 0 0 1964 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_23) (fun _ => floor_zero _) (by decide)
theorem v0_0_1_23 : Floor4 α 0 0 1 23 1964 :=
  floor4_step 0 0 1 23 1964 0 0 1964 1537 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_23) (fun _ => v0_0_1_22) (fun _ => floor_zero _) (by decide)
theorem v0_0_2_22 : Floor4 α 0 0 2 22 1640 :=
  floor4_step 0 0 2 22 1640 0 0 1537 1276 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_1_22) (fun _ => v0_0_2_21) (fun _ => floor_zero _) (by decide)
theorem v0_0_3_21 : Floor4 α 0 0 3 21 1434 :=
  floor4_step 0 0 3 21 1434 0 0 1276 1115 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_2_21) (fun _ => v0_0_3_20) (fun _ => floor_zero _) (by decide)
theorem v0_0_4_20 : Floor4 α 0 0 4 20 1303 :=
  floor4_step 0 0 4 20 1303 0 0 1115 1014 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_3_20) (fun _ => v0_0_4_19) (fun _ => floor_zero _) (by decide)
theorem v0_0_5_19 : Floor4 α 0 0 5 19 1217 :=
  floor4_step 0 0 5 19 1217 0 0 1014 950 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_4_19) (fun _ => v0_0_5_18) (fun _ => floor_zero _) (by decide)
theorem v0_0_6_18 : Floor4 α 0 0 6 18 1161 :=
  floor4_step 0 0 6 18 1161 0 0 950 908 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_5_18) (fun _ => v0_0_6_17) (fun _ => floor_zero _) (by decide)
theorem v0_0_7_17 : Floor4 α 0 0 7 17 1123 :=
  floor4_step 0 0 7 17 1123 0 0 908 881 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_6_17) (fun _ => v0_0_7_16) (fun _ => floor_zero _) (by decide)
theorem v0_0_8_16 : Floor4 α 0 0 8 16 1098 :=
  floor4_step 0 0 8 16 1098 0 0 881 863 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_7_16) (fun _ => v0_0_8_15) (fun _ => floor_zero _) (by decide)
theorem v0_0_9_15 : Floor4 α 0 0 9 15 1082 :=
  floor4_step 0 0 9 15 1082 0 0 863 852 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_8_15) (fun _ => v0_0_9_14) (fun _ => floor_zero _) (by decide)
theorem v0_0_10_14 : Floor4 α 0 0 10 14 1072 :=
  floor4_step 0 0 10 14 1072 0 0 852 845 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_9_14) (fun _ => v0_0_10_13) (fun _ => floor_zero _) (by decide)
theorem v0_0_11_13 : Floor4 α 0 0 11 13 1066 :=
  floor4_step 0 0 11 13 1066 0 0 845 842 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_10_13) (fun _ => v0_0_11_12) (fun _ => floor_zero _) (by decide)
theorem v0_0_12_12 : Floor4 α 0 0 12 12 1064 :=
  floor4_step 0 0 12 12 1064 0 0 842 842 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_11_12) (fun _ => v0_0_12_11) (fun _ => floor_zero _) (by decide)
theorem v0_0_13_11 : Floor4 α 0 0 13 11 1066 :=
  floor4_step 0 0 13 11 1066 0 0 842 845 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_12_11) (fun _ => v0_0_13_10) (fun _ => floor_zero _) (by decide)
theorem v0_0_14_10 : Floor4 α 0 0 14 10 1072 :=
  floor4_step 0 0 14 10 1072 0 0 845 852 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_13_10) (fun _ => v0_0_14_9) (fun _ => floor_zero _) (by decide)
theorem v0_0_15_9 : Floor4 α 0 0 15 9 1082 :=
  floor4_step 0 0 15 9 1082 0 0 852 863 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_14_9) (fun _ => v0_0_15_8) (fun _ => floor_zero _) (by decide)
theorem v0_0_16_8 : Floor4 α 0 0 16 8 1098 :=
  floor4_step 0 0 16 8 1098 0 0 863 881 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_15_8) (fun _ => v0_0_16_7) (fun _ => floor_zero _) (by decide)
theorem v0_0_17_7 : Floor4 α 0 0 17 7 1123 :=
  floor4_step 0 0 17 7 1123 0 0 881 908 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_16_7) (fun _ => v0_0_17_6) (fun _ => floor_zero _) (by decide)
theorem v0_0_18_6 : Floor4 α 0 0 18 6 1161 :=
  floor4_step 0 0 18 6 1161 0 0 908 950 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_17_6) (fun _ => v0_0_18_5) (fun _ => floor_zero _) (by decide)
theorem v0_0_19_5 : Floor4 α 0 0 19 5 1217 :=
  floor4_step 0 0 19 5 1217 0 0 950 1014 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_18_5) (fun _ => v0_0_19_4) (fun _ => floor_zero _) (by decide)
theorem v0_0_20_4 : Floor4 α 0 0 20 4 1303 :=
  floor4_step 0 0 20 4 1303 0 0 1014 1115 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_19_4) (fun _ => v0_0_20_3) (fun _ => floor_zero _) (by decide)
theorem v0_0_21_3 : Floor4 α 0 0 21 3 1434 :=
  floor4_step 0 0 21 3 1434 0 0 1115 1276 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_20_3) (fun _ => v0_0_21_2) (fun _ => floor_zero _) (by decide)
theorem v0_0_22_2 : Floor4 α 0 0 22 2 1640 :=
  floor4_step 0 0 22 2 1640 0 0 1276 1537 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_21_2) (fun _ => v0_0_22_1) (fun _ => floor_zero _) (by decide)
theorem v0_0_23_1 : Floor4 α 0 0 23 1 1964 :=
  floor4_step 0 0 23 1 1964 0 0 1537 1964 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_22_1) (fun _ => v0_0_23_0) (fun _ => floor_zero _) (by decide)
theorem v0_0_24_0 : Floor4 α 0 0 24 0 2481 :=
  floor4_step 0 0 24 0 2481 0 0 1964 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_23_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_1_0_23 : Floor4 α 0 1 0 23 2481 :=
  floor4_step 0 1 0 23 2481 0 1964 0 1964 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_0_23) (fun _ => floor_zero _) (fun _ => v0_1_0_22) (fun _ => floor_zero _) (by decide)
theorem v0_1_1_22 : Floor4 α 0 1 1 22 1964 :=
  floor4_step 0 1 1 22 1964 0 1537 1964 1537 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_1_22) (fun _ => v0_1_0_22) (fun _ => v0_1_1_21) (fun _ => floor_zero _) (by decide)
theorem v0_1_2_21 : Floor4 α 0 1 2 21 1640 :=
  floor4_step 0 1 2 21 1640 0 1276 1537 1276 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_2_21) (fun _ => v0_1_1_21) (fun _ => v0_1_2_20) (fun _ => floor_zero _) (by decide)
theorem v0_1_3_20 : Floor4 α 0 1 3 20 1434 :=
  floor4_step 0 1 3 20 1434 0 1115 1276 1115 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_3_20) (fun _ => v0_1_2_20) (fun _ => v0_1_3_19) (fun _ => floor_zero _) (by decide)
theorem v0_1_4_19 : Floor4 α 0 1 4 19 1303 :=
  floor4_step 0 1 4 19 1303 0 1014 1115 1014 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_4_19) (fun _ => v0_1_3_19) (fun _ => v0_1_4_18) (fun _ => floor_zero _) (by decide)
theorem v0_1_5_18 : Floor4 α 0 1 5 18 1217 :=
  floor4_step 0 1 5 18 1217 0 950 1014 950 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_5_18) (fun _ => v0_1_4_18) (fun _ => v0_1_5_17) (fun _ => floor_zero _) (by decide)
theorem v0_1_6_17 : Floor4 α 0 1 6 17 1161 :=
  floor4_step 0 1 6 17 1161 0 908 950 908 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_6_17) (fun _ => v0_1_5_17) (fun _ => v0_1_6_16) (fun _ => floor_zero _) (by decide)
theorem v0_1_7_16 : Floor4 α 0 1 7 16 1123 :=
  floor4_step 0 1 7 16 1123 0 881 908 881 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_7_16) (fun _ => v0_1_6_16) (fun _ => v0_1_7_15) (fun _ => floor_zero _) (by decide)
theorem v0_1_8_15 : Floor4 α 0 1 8 15 1098 :=
  floor4_step 0 1 8 15 1098 0 863 881 863 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_8_15) (fun _ => v0_1_7_15) (fun _ => v0_1_8_14) (fun _ => floor_zero _) (by decide)
theorem v0_1_9_14 : Floor4 α 0 1 9 14 1082 :=
  floor4_step 0 1 9 14 1082 0 852 863 852 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_9_14) (fun _ => v0_1_8_14) (fun _ => v0_1_9_13) (fun _ => floor_zero _) (by decide)
theorem v0_1_10_13 : Floor4 α 0 1 10 13 1072 :=
  floor4_step 0 1 10 13 1072 0 845 852 845 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_10_13) (fun _ => v0_1_9_13) (fun _ => v0_1_10_12) (fun _ => floor_zero _) (by decide)
theorem v0_1_11_12 : Floor4 α 0 1 11 12 1066 :=
  floor4_step 0 1 11 12 1066 0 842 845 842 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_11_12) (fun _ => v0_1_10_12) (fun _ => v0_1_11_11) (fun _ => floor_zero _) (by decide)
theorem v0_1_12_11 : Floor4 α 0 1 12 11 1066 :=
  floor4_step 0 1 12 11 1066 0 842 842 845 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_12_11) (fun _ => v0_1_11_11) (fun _ => v0_1_12_10) (fun _ => floor_zero _) (by decide)
theorem v0_1_13_10 : Floor4 α 0 1 13 10 1072 :=
  floor4_step 0 1 13 10 1072 0 845 845 852 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_13_10) (fun _ => v0_1_12_10) (fun _ => v0_1_13_9) (fun _ => floor_zero _) (by decide)
theorem v0_1_14_9 : Floor4 α 0 1 14 9 1082 :=
  floor4_step 0 1 14 9 1082 0 852 852 863 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_14_9) (fun _ => v0_1_13_9) (fun _ => v0_1_14_8) (fun _ => floor_zero _) (by decide)
theorem v0_1_15_8 : Floor4 α 0 1 15 8 1098 :=
  floor4_step 0 1 15 8 1098 0 863 863 881 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_15_8) (fun _ => v0_1_14_8) (fun _ => v0_1_15_7) (fun _ => floor_zero _) (by decide)
theorem v0_1_16_7 : Floor4 α 0 1 16 7 1123 :=
  floor4_step 0 1 16 7 1123 0 881 881 908 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_16_7) (fun _ => v0_1_15_7) (fun _ => v0_1_16_6) (fun _ => floor_zero _) (by decide)
theorem v0_1_17_6 : Floor4 α 0 1 17 6 1161 :=
  floor4_step 0 1 17 6 1161 0 908 908 950 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_17_6) (fun _ => v0_1_16_6) (fun _ => v0_1_17_5) (fun _ => floor_zero _) (by decide)
theorem v0_1_18_5 : Floor4 α 0 1 18 5 1217 :=
  floor4_step 0 1 18 5 1217 0 950 950 1014 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_18_5) (fun _ => v0_1_17_5) (fun _ => v0_1_18_4) (fun _ => floor_zero _) (by decide)
theorem v0_1_19_4 : Floor4 α 0 1 19 4 1303 :=
  floor4_step 0 1 19 4 1303 0 1014 1014 1115 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_19_4) (fun _ => v0_1_18_4) (fun _ => v0_1_19_3) (fun _ => floor_zero _) (by decide)
theorem v0_1_20_3 : Floor4 α 0 1 20 3 1434 :=
  floor4_step 0 1 20 3 1434 0 1115 1115 1276 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_20_3) (fun _ => v0_1_19_3) (fun _ => v0_1_20_2) (fun _ => floor_zero _) (by decide)
theorem v0_1_21_2 : Floor4 α 0 1 21 2 1640 :=
  floor4_step 0 1 21 2 1640 0 1276 1276 1537 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_21_2) (fun _ => v0_1_20_2) (fun _ => v0_1_21_1) (fun _ => floor_zero _) (by decide)
theorem v0_1_22_1 : Floor4 α 0 1 22 1 1964 :=
  floor4_step 0 1 22 1 1964 0 1537 1537 1964 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_22_1) (fun _ => v0_1_21_1) (fun _ => v0_1_22_0) (fun _ => floor_zero _) (by decide)
theorem v0_1_23_0 : Floor4 α 0 1 23 0 2481 :=
  floor4_step 0 1 23 0 2481 0 1964 1964 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_23_0) (fun _ => v0_1_22_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_0_0_22 : Floor4 α 1 0 0 22 2354 :=
  floor4_step 1 0 0 22 2354 0 0 0 1854 1964 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_0_21) (fun _ => v0_1_0_22) (by decide)
theorem v1_0_1_21 : Floor4 α 1 0 1 21 1854 :=
  floor4_step 1 0 1 21 1854 0 0 1854 1442 1537 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_0_21) (fun _ => v1_0_1_20) (fun _ => v0_1_1_21) (by decide)
theorem v1_0_2_20 : Floor4 α 1 0 2 20 1541 :=
  floor4_step 1 0 2 20 1541 0 0 1442 1192 1276 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_1_20) (fun _ => v1_0_2_19) (fun _ => v0_1_2_20) (by decide)
theorem v1_0_3_19 : Floor4 α 1 0 3 19 1343 :=
  floor4_step 1 0 3 19 1343 0 0 1192 1037 1115 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_2_19) (fun _ => v1_0_3_18) (fun _ => v0_1_3_19) (by decide)
theorem v1_0_4_18 : Floor4 α 1 0 4 18 1217 :=
  floor4_step 1 0 4 18 1217 0 0 1037 941 1014 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_3_18) (fun _ => v1_0_4_17) (fun _ => v0_1_4_18) (by decide)
theorem v1_0_5_17 : Floor4 α 1 0 5 17 1135 :=
  floor4_step 1 0 5 17 1135 0 0 941 880 950 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_4_17) (fun _ => v1_0_5_16) (fun _ => v0_1_5_17) (by decide)
theorem v1_0_6_16 : Floor4 α 1 0 6 16 1080 :=
  floor4_step 1 0 6 16 1080 0 0 880 839 908 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_5_16) (fun _ => v1_0_6_15) (fun _ => v0_1_6_16) (by decide)
theorem v1_0_7_15 : Floor4 α 1 0 7 15 1045 :=
  floor4_step 1 0 7 15 1045 0 0 839 814 881 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_6_15) (fun _ => v1_0_7_14) (fun _ => v0_1_7_15) (by decide)
theorem v1_0_8_14 : Floor4 α 1 0 8 14 1021 :=
  floor4_step 1 0 8 14 1021 0 0 814 797 863 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_7_14) (fun _ => v1_0_8_13) (fun _ => v0_1_8_14) (by decide)
theorem v1_0_9_13 : Floor4 α 1 0 9 13 1007 :=
  floor4_step 1 0 9 13 1007 0 0 797 788 852 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_8_13) (fun _ => v1_0_9_12) (fun _ => v0_1_9_13) (by decide)
theorem v1_0_10_12 : Floor4 α 1 0 10 12 999 :=
  floor4_step 1 0 10 12 999 0 0 788 783 845 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_9_12) (fun _ => v1_0_10_11) (fun _ => v0_1_10_12) (by decide)
theorem v1_0_11_11 : Floor4 α 1 0 11 11 996 :=
  floor4_step 1 0 11 11 996 0 0 783 783 842 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_10_11) (fun _ => v1_0_11_10) (fun _ => v0_1_11_11) (by decide)
theorem v1_0_12_10 : Floor4 α 1 0 12 10 999 :=
  floor4_step 1 0 12 10 999 0 0 783 788 845 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_11_10) (fun _ => v1_0_12_9) (fun _ => v0_1_12_10) (by decide)
theorem v1_0_13_9 : Floor4 α 1 0 13 9 1007 :=
  floor4_step 1 0 13 9 1007 0 0 788 797 852 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_12_9) (fun _ => v1_0_13_8) (fun _ => v0_1_13_9) (by decide)
theorem v1_0_14_8 : Floor4 α 1 0 14 8 1021 :=
  floor4_step 1 0 14 8 1021 0 0 797 814 863 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_13_8) (fun _ => v1_0_14_7) (fun _ => v0_1_14_8) (by decide)
theorem v1_0_15_7 : Floor4 α 1 0 15 7 1045 :=
  floor4_step 1 0 15 7 1045 0 0 814 839 881 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_14_7) (fun _ => v1_0_15_6) (fun _ => v0_1_15_7) (by decide)
theorem v1_0_16_6 : Floor4 α 1 0 16 6 1080 :=
  floor4_step 1 0 16 6 1080 0 0 839 880 908 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_15_6) (fun _ => v1_0_16_5) (fun _ => v0_1_16_6) (by decide)
theorem v1_0_17_5 : Floor4 α 1 0 17 5 1135 :=
  floor4_step 1 0 17 5 1135 0 0 880 941 950 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_16_5) (fun _ => v1_0_17_4) (fun _ => v0_1_17_5) (by decide)
theorem v1_0_18_4 : Floor4 α 1 0 18 4 1217 :=
  floor4_step 1 0 18 4 1217 0 0 941 1037 1014 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_17_4) (fun _ => v1_0_18_3) (fun _ => v0_1_18_4) (by decide)
theorem v1_0_19_3 : Floor4 α 1 0 19 3 1343 :=
  floor4_step 1 0 19 3 1343 0 0 1037 1192 1115 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_18_3) (fun _ => v1_0_19_2) (fun _ => v0_1_19_3) (by decide)
theorem v1_0_20_2 : Floor4 α 1 0 20 2 1541 :=
  floor4_step 1 0 20 2 1541 0 0 1192 1442 1276 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_19_2) (fun _ => v1_0_20_1) (fun _ => v0_1_20_2) (by decide)
theorem v1_0_21_1 : Floor4 α 1 0 21 1 1854 :=
  floor4_step 1 0 21 1 1854 0 0 1442 1854 1537 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_20_1) (fun _ => v1_0_21_0) (fun _ => v0_1_21_1) (by decide)
theorem v1_0_22_0 : Floor4 α 1 0 22 0 2354 :=
  floor4_step 1 0 22 0 2354 0 0 1854 0 1964 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_21_0) (fun _ => floor_zero _) (fun _ => v0_1_22_0) (by decide)
theorem v1_1_0_21 : Floor4 α 1 1 0 21 2354 :=
  floor4_step 1 1 0 21 2354 0 1854 0 1854 1964 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_0_21) (fun _ => floor_zero _) (fun _ => v1_1_0_20) (fun _ => v0_2_0_21) (by decide)
theorem v1_1_1_20 : Floor4 α 1 1 1 20 1854 :=
  floor4_step 1 1 1 20 1854 0 1442 1854 1442 1537 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_1_20) (fun _ => v1_1_0_20) (fun _ => v1_1_1_19) (fun _ => v0_2_1_20) (by decide)
theorem v1_1_2_19 : Floor4 α 1 1 2 19 1541 :=
  floor4_step 1 1 2 19 1541 0 1192 1442 1192 1276 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_2_19) (fun _ => v1_1_1_19) (fun _ => v1_1_2_18) (fun _ => v0_2_2_19) (by decide)
theorem v1_1_3_18 : Floor4 α 1 1 3 18 1343 :=
  floor4_step 1 1 3 18 1343 0 1037 1192 1037 1115 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_3_18) (fun _ => v1_1_2_18) (fun _ => v1_1_3_17) (fun _ => v0_2_3_18) (by decide)
theorem v1_1_4_17 : Floor4 α 1 1 4 17 1217 :=
  floor4_step 1 1 4 17 1217 0 941 1037 941 1014 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_4_17) (fun _ => v1_1_3_17) (fun _ => v1_1_4_16) (fun _ => v0_2_4_17) (by decide)
theorem v1_1_5_16 : Floor4 α 1 1 5 16 1135 :=
  floor4_step 1 1 5 16 1135 0 880 941 880 950 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_5_16) (fun _ => v1_1_4_16) (fun _ => v1_1_5_15) (fun _ => v0_2_5_16) (by decide)
theorem v1_1_6_15 : Floor4 α 1 1 6 15 1080 :=
  floor4_step 1 1 6 15 1080 0 839 880 839 908 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_6_15) (fun _ => v1_1_5_15) (fun _ => v1_1_6_14) (fun _ => v0_2_6_15) (by decide)
theorem v1_1_7_14 : Floor4 α 1 1 7 14 1045 :=
  floor4_step 1 1 7 14 1045 0 814 839 814 881 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_7_14) (fun _ => v1_1_6_14) (fun _ => v1_1_7_13) (fun _ => v0_2_7_14) (by decide)
theorem v1_1_8_13 : Floor4 α 1 1 8 13 1021 :=
  floor4_step 1 1 8 13 1021 0 797 814 797 863 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_8_13) (fun _ => v1_1_7_13) (fun _ => v1_1_8_12) (fun _ => v0_2_8_13) (by decide)
theorem v1_1_9_12 : Floor4 α 1 1 9 12 1007 :=
  floor4_step 1 1 9 12 1007 0 788 797 788 852 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_9_12) (fun _ => v1_1_8_12) (fun _ => v1_1_9_11) (fun _ => v0_2_9_12) (by decide)
theorem v1_1_10_11 : Floor4 α 1 1 10 11 1000 :=
  floor4_step 1 1 10 11 1000 0 783 788 785 847 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_10_11) (fun _ => v1_1_9_11) (fun _ => v1_1_10_10) (fun _ => v0_2_10_11) (by decide)
theorem v1_1_11_10 : Floor4 α 1 1 11 10 1000 :=
  floor4_step 1 1 11 10 1000 0 783 785 788 847 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_11_10) (fun _ => v1_1_10_10) (fun _ => v1_1_11_9) (fun _ => v0_2_11_10) (by decide)
theorem v1_1_12_9 : Floor4 α 1 1 12 9 1007 :=
  floor4_step 1 1 12 9 1007 0 788 788 797 852 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_12_9) (fun _ => v1_1_11_9) (fun _ => v1_1_12_8) (fun _ => v0_2_12_9) (by decide)
theorem v1_1_13_8 : Floor4 α 1 1 13 8 1021 :=
  floor4_step 1 1 13 8 1021 0 797 797 814 863 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_13_8) (fun _ => v1_1_12_8) (fun _ => v1_1_13_7) (fun _ => v0_2_13_8) (by decide)
theorem v1_1_14_7 : Floor4 α 1 1 14 7 1045 :=
  floor4_step 1 1 14 7 1045 0 814 814 839 881 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_14_7) (fun _ => v1_1_13_7) (fun _ => v1_1_14_6) (fun _ => v0_2_14_7) (by decide)
theorem v1_1_15_6 : Floor4 α 1 1 15 6 1080 :=
  floor4_step 1 1 15 6 1080 0 839 839 880 908 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_15_6) (fun _ => v1_1_14_6) (fun _ => v1_1_15_5) (fun _ => v0_2_15_6) (by decide)
theorem v1_1_16_5 : Floor4 α 1 1 16 5 1135 :=
  floor4_step 1 1 16 5 1135 0 880 880 941 950 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_16_5) (fun _ => v1_1_15_5) (fun _ => v1_1_16_4) (fun _ => v0_2_16_5) (by decide)
theorem v1_1_17_4 : Floor4 α 1 1 17 4 1217 :=
  floor4_step 1 1 17 4 1217 0 941 941 1037 1014 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_17_4) (fun _ => v1_1_16_4) (fun _ => v1_1_17_3) (fun _ => v0_2_17_4) (by decide)
theorem v1_1_18_3 : Floor4 α 1 1 18 3 1343 :=
  floor4_step 1 1 18 3 1343 0 1037 1037 1192 1115 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_18_3) (fun _ => v1_1_17_3) (fun _ => v1_1_18_2) (fun _ => v0_2_18_3) (by decide)
theorem v1_1_19_2 : Floor4 α 1 1 19 2 1541 :=
  floor4_step 1 1 19 2 1541 0 1192 1192 1442 1276 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_19_2) (fun _ => v1_1_18_2) (fun _ => v1_1_19_1) (fun _ => v0_2_19_2) (by decide)
theorem v1_1_20_1 : Floor4 α 1 1 20 1 1854 :=
  floor4_step 1 1 20 1 1854 0 1442 1442 1854 1537 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_20_1) (fun _ => v1_1_19_1) (fun _ => v1_1_20_0) (fun _ => v0_2_20_1) (by decide)
theorem v1_1_21_0 : Floor4 α 1 1 21 0 2354 :=
  floor4_step 1 1 21 0 2354 0 1854 1854 0 1964 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_21_0) (fun _ => v1_1_20_0) (fun _ => floor_zero _) (fun _ => v0_2_21_0) (by decide)
theorem v2_0_0_20 : Floor4 α 2 0 0 20 2233 :=
  floor4_step 2 0 0 20 2233 0 0 0 1750 1854 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_19) (fun _ => v1_1_0_20) (by decide)
theorem v2_0_1_19 : Floor4 α 2 0 1 19 1750 :=
  floor4_step 2 0 1 19 1750 0 0 1750 1354 1442 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_19) (fun _ => v2_0_1_18) (fun _ => v1_1_1_19) (by decide)
theorem v2_0_2_18 : Floor4 α 2 0 2 18 1446 :=
  floor4_step 2 0 2 18 1446 0 0 1354 1111 1192 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_1_18) (fun _ => v2_0_2_17) (fun _ => v1_1_2_18) (by decide)
theorem v2_0_3_17 : Floor4 α 2 0 3 17 1255 :=
  floor4_step 2 0 3 17 1255 0 0 1111 962 1037 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_2_17) (fun _ => v2_0_3_16) (fun _ => v1_1_3_17) (by decide)
theorem v2_0_4_16 : Floor4 α 2 0 4 16 1133 :=
  floor4_step 2 0 4 16 1133 0 0 962 869 941 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_3_16) (fun _ => v2_0_4_15) (fun _ => v1_1_4_16) (by decide)
theorem v2_0_5_15 : Floor4 α 2 0 5 15 1054 :=
  floor4_step 2 0 5 15 1054 0 0 869 810 880 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_4_15) (fun _ => v2_0_5_14) (fun _ => v1_1_5_15) (by decide)
theorem v2_0_6_14 : Floor4 α 2 0 6 14 1002 :=
  floor4_step 2 0 6 14 1002 0 0 810 772 839 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_5_14) (fun _ => v2_0_6_13) (fun _ => v1_1_6_14) (by decide)
theorem v2_0_7_13 : Floor4 α 2 0 7 13 969 :=
  floor4_step 2 0 7 13 969 0 0 772 749 814 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_6_13) (fun _ => v2_0_7_12) (fun _ => v1_1_7_13) (by decide)
theorem v2_0_8_12 : Floor4 α 2 0 8 12 948 :=
  floor4_step 2 0 8 12 948 0 0 749 735 797 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_7_12) (fun _ => v2_0_8_11) (fun _ => v1_1_8_12) (by decide)
theorem v2_0_9_11 : Floor4 α 2 0 9 11 937 :=
  floor4_step 2 0 9 11 937 0 0 735 729 788 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_8_11) (fun _ => v2_0_9_10) (fun _ => v1_1_9_11) (by decide)
theorem v2_0_10_10 : Floor4 α 2 0 10 10 933 :=
  floor4_step 2 0 10 10 933 0 0 729 729 785 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_9_10) (fun _ => v2_0_10_9) (fun _ => v1_1_10_10) (by decide)
theorem v2_0_11_9 : Floor4 α 2 0 11 9 937 :=
  floor4_step 2 0 11 9 937 0 0 729 735 788 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_10_9) (fun _ => v2_0_11_8) (fun _ => v1_1_11_9) (by decide)
theorem v2_0_12_8 : Floor4 α 2 0 12 8 948 :=
  floor4_step 2 0 12 8 948 0 0 735 749 797 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_11_8) (fun _ => v2_0_12_7) (fun _ => v1_1_12_8) (by decide)
theorem v2_0_13_7 : Floor4 α 2 0 13 7 969 :=
  floor4_step 2 0 13 7 969 0 0 749 772 814 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_12_7) (fun _ => v2_0_13_6) (fun _ => v1_1_13_7) (by decide)
theorem v2_0_14_6 : Floor4 α 2 0 14 6 1002 :=
  floor4_step 2 0 14 6 1002 0 0 772 810 839 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_13_6) (fun _ => v2_0_14_5) (fun _ => v1_1_14_6) (by decide)
theorem v2_0_15_5 : Floor4 α 2 0 15 5 1054 :=
  floor4_step 2 0 15 5 1054 0 0 810 869 880 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_14_5) (fun _ => v2_0_15_4) (fun _ => v1_1_15_5) (by decide)
theorem v2_0_16_4 : Floor4 α 2 0 16 4 1133 :=
  floor4_step 2 0 16 4 1133 0 0 869 962 941 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_15_4) (fun _ => v2_0_16_3) (fun _ => v1_1_16_4) (by decide)
theorem v2_0_17_3 : Floor4 α 2 0 17 3 1255 :=
  floor4_step 2 0 17 3 1255 0 0 962 1111 1037 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_16_3) (fun _ => v2_0_17_2) (fun _ => v1_1_17_3) (by decide)
theorem v2_0_18_2 : Floor4 α 2 0 18 2 1446 :=
  floor4_step 2 0 18 2 1446 0 0 1111 1354 1192 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_17_2) (fun _ => v2_0_18_1) (fun _ => v1_1_18_2) (by decide)
theorem v2_0_19_1 : Floor4 α 2 0 19 1 1750 :=
  floor4_step 2 0 19 1 1750 0 0 1354 1750 1442 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_18_1) (fun _ => v2_0_19_0) (fun _ => v1_1_19_1) (by decide)
theorem v2_0_20_0 : Floor4 α 2 0 20 0 2233 :=
  floor4_step 2 0 20 0 2233 0 0 1750 0 1854 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_19_0) (fun _ => floor_zero _) (fun _ => v1_1_20_0) (by decide)
theorem v2_1_0_19 : Floor4 α 2 1 0 19 2233 :=
  floor4_step 2 1 0 19 2233 0 1750 0 1750 1854 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_0_19) (fun _ => floor_zero _) (fun _ => v2_1_0_18) (fun _ => v1_2_0_19) (by decide)
theorem v2_1_1_18 : Floor4 α 2 1 1 18 1750 :=
  floor4_step 2 1 1 18 1750 0 1354 1750 1354 1442 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_1_18) (fun _ => v2_1_0_18) (fun _ => v2_1_1_17) (fun _ => v1_2_1_18) (by decide)
theorem v2_1_2_17 : Floor4 α 2 1 2 17 1448 :=
  floor4_step 2 1 2 17 1448 0 1111 1354 1113 1193 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_2_17) (fun _ => v2_1_1_17) (fun _ => v2_1_2_16) (fun _ => v1_2_2_17) (by decide)
theorem v2_1_3_16 : Floor4 α 2 1 3 16 1258 :=
  floor4_step 2 1 3 16 1258 0 962 1113 965 1038 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_3_16) (fun _ => v2_1_2_16) (fun _ => v2_1_3_15) (fun _ => v1_2_3_16) (by decide)
theorem v2_1_4_15 : Floor4 α 2 1 4 15 1137 :=
  floor4_step 2 1 4 15 1137 0 869 965 873 942 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_4_15) (fun _ => v2_1_3_15) (fun _ => v2_1_4_14) (fun _ => v1_2_4_15) (by decide)
theorem v2_1_5_14 : Floor4 α 2 1 5 14 1059 :=
  floor4_step 2 1 5 14 1059 0 810 873 815 881 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_5_14) (fun _ => v2_1_4_14) (fun _ => v2_1_5_13) (fun _ => v1_2_5_14) (by decide)
theorem v2_1_6_13 : Floor4 α 2 1 6 13 1009 :=
  floor4_step 2 1 6 13 1009 0 772 815 779 841 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_6_13) (fun _ => v2_1_5_13) (fun _ => v2_1_6_12) (fun _ => v1_2_6_13) (by decide)
theorem v2_1_7_12 : Floor4 α 2 1 7 12 977 :=
  floor4_step 2 1 7 12 977 0 749 779 758 816 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_7_12) (fun _ => v2_1_6_12) (fun _ => v2_1_7_11) (fun _ => v1_2_7_12) (by decide)
theorem v2_1_8_11 : Floor4 α 2 1 8 11 960 :=
  floor4_step 2 1 8 11 960 0 735 758 747 802 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_8_11) (fun _ => v2_1_7_11) (fun _ => v2_1_8_10) (fun _ => v1_2_8_11) (by decide)
theorem v2_1_9_10 : Floor4 α 2 1 9 10 951 :=
  floor4_step 2 1 9 10 951 0 729 747 743 795 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_9_10) (fun _ => v2_1_8_10) (fun _ => v2_1_9_9) (fun _ => v1_2_9_10) (by decide)
theorem v2_1_10_9 : Floor4 α 2 1 10 9 951 :=
  floor4_step 2 1 10 9 951 0 729 743 747 795 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_10_9) (fun _ => v2_1_9_9) (fun _ => v2_1_10_8) (fun _ => v1_2_10_9) (by decide)
theorem v2_1_11_8 : Floor4 α 2 1 11 8 960 :=
  floor4_step 2 1 11 8 960 0 735 747 758 802 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_11_8) (fun _ => v2_1_10_8) (fun _ => v2_1_11_7) (fun _ => v1_2_11_8) (by decide)
theorem v2_1_12_7 : Floor4 α 2 1 12 7 977 :=
  floor4_step 2 1 12 7 977 0 749 758 779 816 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_12_7) (fun _ => v2_1_11_7) (fun _ => v2_1_12_6) (fun _ => v1_2_12_7) (by decide)
theorem v2_1_13_6 : Floor4 α 2 1 13 6 1009 :=
  floor4_step 2 1 13 6 1009 0 772 779 815 841 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_13_6) (fun _ => v2_1_12_6) (fun _ => v2_1_13_5) (fun _ => v1_2_13_6) (by decide)
theorem v2_1_14_5 : Floor4 α 2 1 14 5 1059 :=
  floor4_step 2 1 14 5 1059 0 810 815 873 881 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_14_5) (fun _ => v2_1_13_5) (fun _ => v2_1_14_4) (fun _ => v1_2_14_5) (by decide)
theorem v2_1_15_4 : Floor4 α 2 1 15 4 1137 :=
  floor4_step 2 1 15 4 1137 0 869 873 965 942 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_15_4) (fun _ => v2_1_14_4) (fun _ => v2_1_15_3) (fun _ => v1_2_15_4) (by decide)
theorem v2_1_16_3 : Floor4 α 2 1 16 3 1258 :=
  floor4_step 2 1 16 3 1258 0 962 965 1113 1038 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_16_3) (fun _ => v2_1_15_3) (fun _ => v2_1_16_2) (fun _ => v1_2_16_3) (by decide)
theorem v2_1_17_2 : Floor4 α 2 1 17 2 1448 :=
  floor4_step 2 1 17 2 1448 0 1111 1113 1354 1193 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_17_2) (fun _ => v2_1_16_2) (fun _ => v2_1_17_1) (fun _ => v1_2_17_2) (by decide)
theorem v2_1_18_1 : Floor4 α 2 1 18 1 1750 :=
  floor4_step 2 1 18 1 1750 0 1354 1354 1750 1442 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_18_1) (fun _ => v2_1_17_1) (fun _ => v2_1_18_0) (fun _ => v1_2_18_1) (by decide)
theorem v2_1_19_0 : Floor4 α 2 1 19 0 2233 :=
  floor4_step 2 1 19 0 2233 0 1750 1750 0 1854 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_19_0) (fun _ => v2_1_18_0) (fun _ => floor_zero _) (fun _ => v1_2_19_0) (by decide)
theorem v3_0_0_18 : Floor4 α 3 0 0 18 2114 :=
  floor4_step 3 0 0 18 2114 0 0 0 1648 1750 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_17) (fun _ => v2_1_0_18) (by decide)
theorem v3_0_1_17 : Floor4 α 3 0 1 17 1648 :=
  floor4_step 3 0 1 17 1648 0 0 1648 1267 1354 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_17) (fun _ => v3_0_1_16) (fun _ => v2_1_1_17) (by decide)
theorem v3_0_2_16 : Floor4 α 3 0 2 16 1359 :=
  floor4_step 3 0 2 16 1359 0 0 1267 1037 1113 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_1_16) (fun _ => v3_0_2_15) (fun _ => v2_1_2_16) (by decide)
theorem v3_0_3_15 : Floor4 α 3 0 3 15 1176 :=
  floor4_step 3 0 3 15 1176 0 0 1037 896 965 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_2_15) (fun _ => v3_0_3_14) (fun _ => v2_1_3_15) (by decide)
theorem v3_0_4_14 : Floor4 α 3 0 4 14 1062 :=
  floor4_step 3 0 4 14 1062 0 0 896 810 873 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_3_14) (fun _ => v3_0_4_13) (fun _ => v2_1_4_14) (by decide)
theorem v3_0_5_13 : Floor4 α 3 0 5 13 989 :=
  floor4_step 3 0 5 13 989 0 0 810 757 815 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_4_13) (fun _ => v3_0_5_12) (fun _ => v2_1_5_13) (by decide)
theorem v3_0_6_12 : Floor4 α 3 0 6 12 944 :=
  floor4_step 3 0 6 12 944 0 0 757 726 779 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_5_12) (fun _ => v3_0_6_11) (fun _ => v2_1_6_12) (by decide)
theorem v3_0_7_11 : Floor4 α 3 0 7 11 918 :=
  floor4_step 3 0 7 11 918 0 0 726 710 758 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_6_11) (fun _ => v3_0_7_10) (fun _ => v2_1_7_11) (by decide)
theorem v3_0_8_10 : Floor4 α 3 0 8 10 905 :=
  floor4_step 3 0 8 10 905 0 0 710 702 747 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_7_10) (fun _ => v3_0_8_9) (fun _ => v2_1_8_10) (by decide)
theorem v3_0_9_9 : Floor4 α 3 0 9 9 900 :=
  floor4_step 3 0 9 9 900 0 0 702 702 743 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_8_9) (fun _ => v3_0_9_8) (fun _ => v2_1_9_9) (by decide)
theorem v3_0_10_8 : Floor4 α 3 0 10 8 905 :=
  floor4_step 3 0 10 8 905 0 0 702 710 747 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_9_8) (fun _ => v3_0_10_7) (fun _ => v2_1_10_8) (by decide)
theorem v3_0_11_7 : Floor4 α 3 0 11 7 918 :=
  floor4_step 3 0 11 7 918 0 0 710 726 758 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_10_7) (fun _ => v3_0_11_6) (fun _ => v2_1_11_7) (by decide)
theorem v3_0_12_6 : Floor4 α 3 0 12 6 944 :=
  floor4_step 3 0 12 6 944 0 0 726 757 779 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_11_6) (fun _ => v3_0_12_5) (fun _ => v2_1_12_6) (by decide)
theorem v3_0_13_5 : Floor4 α 3 0 13 5 989 :=
  floor4_step 3 0 13 5 989 0 0 757 810 815 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_12_5) (fun _ => v3_0_13_4) (fun _ => v2_1_13_5) (by decide)
theorem v3_0_14_4 : Floor4 α 3 0 14 4 1062 :=
  floor4_step 3 0 14 4 1062 0 0 810 896 873 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_13_4) (fun _ => v3_0_14_3) (fun _ => v2_1_14_4) (by decide)
theorem v3_0_15_3 : Floor4 α 3 0 15 3 1176 :=
  floor4_step 3 0 15 3 1176 0 0 896 1037 965 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_14_3) (fun _ => v3_0_15_2) (fun _ => v2_1_15_3) (by decide)
theorem v3_0_16_2 : Floor4 α 3 0 16 2 1359 :=
  floor4_step 3 0 16 2 1359 0 0 1037 1267 1113 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_15_2) (fun _ => v3_0_16_1) (fun _ => v2_1_16_2) (by decide)
theorem v3_0_17_1 : Floor4 α 3 0 17 1 1648 :=
  floor4_step 3 0 17 1 1648 0 0 1267 1648 1354 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_16_1) (fun _ => v3_0_17_0) (fun _ => v2_1_17_1) (by decide)
theorem v3_0_18_0 : Floor4 α 3 0 18 0 2114 :=
  floor4_step 3 0 18 0 2114 0 0 1648 0 1750 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_17_0) (fun _ => floor_zero _) (fun _ => v2_1_18_0) (by decide)
theorem v3_1_0_17 : Floor4 α 3 1 0 17 2114 :=
  floor4_step 3 1 0 17 2114 0 1648 0 1648 1750 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_0_17) (fun _ => floor_zero _) (fun _ => v3_1_0_16) (fun _ => v2_2_0_17) (by decide)
theorem v3_1_1_16 : Floor4 α 3 1 1 16 1654 :=
  floor4_step 3 1 1 16 1654 0 1267 1648 1272 1357 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_1_16) (fun _ => v3_1_0_16) (fun _ => v3_1_1_15) (fun _ => v2_2_1_16) (by decide)
theorem v3_1_2_15 : Floor4 α 3 1 2 15 1371 :=
  floor4_step 3 1 2 15 1371 0 1037 1272 1049 1121 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_2_15) (fun _ => v3_1_1_15) (fun _ => v3_1_2_14) (fun _ => v2_2_2_15) (by decide)
theorem v3_1_3_14 : Floor4 α 3 1 3 14 1198 :=
  floor4_step 3 1 3 14 1198 0 896 1049 917 978 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_3_14) (fun _ => v3_1_2_14) (fun _ => v3_1_3_13) (fun _ => v2_2_3_14) (by decide)
theorem v3_1_4_13 : Floor4 α 3 1 4 13 1091 :=
  floor4_step 3 1 4 13 1091 0 810 917 838 890 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_4_13) (fun _ => v3_1_3_13) (fun _ => v3_1_4_12) (fun _ => v2_2_4_13) (by decide)
theorem v3_1_5_12 : Floor4 α 3 1 5 12 1026 :=
  floor4_step 3 1 5 12 1026 0 757 838 793 836 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_5_12) (fun _ => v3_1_4_12) (fun _ => v3_1_5_11) (fun _ => v2_2_5_12) (by decide)
theorem v3_1_6_11 : Floor4 α 3 1 6 11 988 :=
  floor4_step 3 1 6 11 988 0 726 793 768 805 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_6_11) (fun _ => v3_1_5_11) (fun _ => v3_1_6_10) (fun _ => v2_2_6_11) (by decide)
theorem v3_1_7_10 : Floor4 α 3 1 7 10 967 :=
  floor4_step 3 1 7 10 967 0 710 768 756 787 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_7_10) (fun _ => v3_1_6_10) (fun _ => v3_1_7_9) (fun _ => v2_2_7_10) (by decide)
theorem v3_1_8_9 : Floor4 α 3 1 8 9 958 :=
  floor4_step 3 1 8 9 958 0 702 756 752 778 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_8_9) (fun _ => v3_1_7_9) (fun _ => v3_1_8_8) (fun _ => v2_2_8_9) (by decide)
theorem v3_1_9_8 : Floor4 α 3 1 9 8 958 :=
  floor4_step 3 1 9 8 958 0 702 752 756 778 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_9_8) (fun _ => v3_1_8_8) (fun _ => v3_1_9_7) (fun _ => v2_2_9_8) (by decide)
theorem v3_1_10_7 : Floor4 α 3 1 10 7 967 :=
  floor4_step 3 1 10 7 967 0 710 756 768 787 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_10_7) (fun _ => v3_1_9_7) (fun _ => v3_1_10_6) (fun _ => v2_2_10_7) (by decide)
theorem v3_1_11_6 : Floor4 α 3 1 11 6 988 :=
  floor4_step 3 1 11 6 988 0 726 768 793 805 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_11_6) (fun _ => v3_1_10_6) (fun _ => v3_1_11_5) (fun _ => v2_2_11_6) (by decide)
theorem v3_1_12_5 : Floor4 α 3 1 12 5 1026 :=
  floor4_step 3 1 12 5 1026 0 757 793 838 836 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_12_5) (fun _ => v3_1_11_5) (fun _ => v3_1_12_4) (fun _ => v2_2_12_5) (by decide)
theorem v3_1_13_4 : Floor4 α 3 1 13 4 1091 :=
  floor4_step 3 1 13 4 1091 0 810 838 917 890 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_13_4) (fun _ => v3_1_12_4) (fun _ => v3_1_13_3) (fun _ => v2_2_13_4) (by decide)
theorem v3_1_14_3 : Floor4 α 3 1 14 3 1198 :=
  floor4_step 3 1 14 3 1198 0 896 917 1049 978 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_14_3) (fun _ => v3_1_13_3) (fun _ => v3_1_14_2) (fun _ => v2_2_14_3) (by decide)
theorem v3_1_15_2 : Floor4 α 3 1 15 2 1371 :=
  floor4_step 3 1 15 2 1371 0 1037 1049 1272 1121 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_15_2) (fun _ => v3_1_14_2) (fun _ => v3_1_15_1) (fun _ => v2_2_15_2) (by decide)
theorem v3_1_16_1 : Floor4 α 3 1 16 1 1654 :=
  floor4_step 3 1 16 1 1654 0 1267 1272 1648 1357 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_16_1) (fun _ => v3_1_15_1) (fun _ => v3_1_16_0) (fun _ => v2_2_16_1) (by decide)
theorem v3_1_17_0 : Floor4 α 3 1 17 0 2114 :=
  floor4_step 3 1 17 0 2114 0 1648 1648 0 1750 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_17_0) (fun _ => v3_1_16_0) (fun _ => floor_zero _) (fun _ => v2_2_17_0) (by decide)
theorem v4_0_0_16 : Floor4 α 4 0 0 16 1999 :=
  floor4_step 4 0 0 16 1999 0 0 0 1549 1648 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_15) (fun _ => v3_1_0_16) (by decide)
theorem v4_0_1_15 : Floor4 α 4 0 1 15 1558 :=
  floor4_step 4 0 1 15 1558 0 0 1549 1191 1272 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_15) (fun _ => v4_0_1_14) (fun _ => v3_1_1_15) (by decide)
theorem v4_0_2_14 : Floor4 α 4 0 2 14 1291 :=
  floor4_step 4 0 2 14 1291 0 0 1191 982 1049 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_1_14) (fun _ => v4_0_2_13) (fun _ => v3_1_2_14) (by decide)
theorem v4_0_3_13 : Floor4 α 4 0 3 13 1132 :=
  floor4_step 4 0 3 13 1132 0 0 982 863 917 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_2_13) (fun _ => v4_0_3_12) (fun _ => v3_1_3_13) (by decide)
theorem v4_0_4_12 : Floor4 α 4 0 4 12 1038 :=
  floor4_step 4 0 4 12 1038 0 0 863 796 838 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_3_12) (fun _ => v4_0_4_11) (fun _ => v3_1_4_12) (by decide)
theorem v4_0_5_11 : Floor4 α 4 0 5 11 984 :=
  floor4_step 4 0 5 11 984 0 0 796 761 793 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_4_11) (fun _ => v4_0_5_10) (fun _ => v3_1_5_11) (by decide)
theorem v4_0_6_10 : Floor4 α 4 0 6 10 956 :=
  floor4_step 4 0 6 10 956 0 0 761 745 768 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_5_10) (fun _ => v4_0_6_9) (fun _ => v3_1_6_10) (by decide)
theorem v4_0_7_9 : Floor4 α 4 0 7 9 943 :=
  floor4_step 4 0 7 9 943 0 0 745 739 756 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_6_9) (fun _ => v4_0_7_8) (fun _ => v3_1_7_9) (by decide)
theorem v4_0_8_8 : Floor4 α 4 0 8 8 939 :=
  floor4_step 4 0 8 8 939 0 0 739 739 752 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_7_8) (fun _ => v4_0_8_7) (fun _ => v3_1_8_8) (by decide)
theorem v4_0_9_7 : Floor4 α 4 0 9 7 943 :=
  floor4_step 4 0 9 7 943 0 0 739 745 756 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_8_7) (fun _ => v4_0_9_6) (fun _ => v3_1_9_7) (by decide)
theorem v4_0_10_6 : Floor4 α 4 0 10 6 956 :=
  floor4_step 4 0 10 6 956 0 0 745 761 768 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_9_6) (fun _ => v4_0_10_5) (fun _ => v3_1_10_6) (by decide)
theorem v4_0_11_5 : Floor4 α 4 0 11 5 984 :=
  floor4_step 4 0 11 5 984 0 0 761 796 793 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_10_5) (fun _ => v4_0_11_4) (fun _ => v3_1_11_5) (by decide)
theorem v4_0_12_4 : Floor4 α 4 0 12 4 1038 :=
  floor4_step 4 0 12 4 1038 0 0 796 863 838 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_11_4) (fun _ => v4_0_12_3) (fun _ => v3_1_12_4) (by decide)
theorem v4_0_13_3 : Floor4 α 4 0 13 3 1132 :=
  floor4_step 4 0 13 3 1132 0 0 863 982 917 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_12_3) (fun _ => v4_0_13_2) (fun _ => v3_1_13_3) (by decide)
theorem v4_0_14_2 : Floor4 α 4 0 14 2 1291 :=
  floor4_step 4 0 14 2 1291 0 0 982 1191 1049 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_13_2) (fun _ => v4_0_14_1) (fun _ => v3_1_14_2) (by decide)
theorem v4_0_15_1 : Floor4 α 4 0 15 1 1558 :=
  floor4_step 4 0 15 1 1558 0 0 1191 1549 1272 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_14_1) (fun _ => v4_0_15_0) (fun _ => v3_1_15_1) (by decide)
theorem v4_0_16_0 : Floor4 α 4 0 16 0 1999 :=
  floor4_step 4 0 16 0 1999 0 0 1549 0 1648 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_15_0) (fun _ => floor_zero _) (fun _ => v3_1_16_0) (by decide)
theorem v4_1_0_15 : Floor4 α 4 1 0 15 1999 :=
  floor4_step 4 1 0 15 1999 0 1549 0 1549 1648 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_0_15) (fun _ => floor_zero _) (fun _ => v4_1_0_14) (fun _ => v3_2_0_15) (by decide)
theorem v4_1_1_14 : Floor4 α 4 1 1 14 1581 :=
  floor4_step 4 1 1 14 1581 0 1191 1549 1213 1288 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_1_14) (fun _ => v4_1_0_14) (fun _ => v4_1_1_13) (fun _ => v3_2_1_14) (by decide)
theorem v4_1_2_13 : Floor4 α 4 1 2 13 1333 :=
  floor4_step 4 1 2 13 1333 0 982 1213 1022 1078 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_2_13) (fun _ => v4_1_1_13) (fun _ => v4_1_2_12) (fun _ => v3_2_2_13) (by decide)
theorem v4_1_3_12 : Floor4 α 4 1 3 12 1190 :=
  floor4_step 4 1 3 12 1190 0 863 1022 918 957 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_3_12) (fun _ => v4_1_2_12) (fun _ => v4_1_3_11) (fun _ => v3_2_3_12) (by decide)
theorem v4_1_4_11 : Floor4 α 4 1 4 11 1110 :=
  floor4_step 4 1 4 11 1110 0 796 918 864 889 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_4_11) (fun _ => v4_1_3_11) (fun _ => v4_1_4_10) (fun _ => v3_2_4_11) (by decide)
theorem v4_1_5_10 : Floor4 α 4 1 5 10 1069 :=
  floor4_step 4 1 5 10 1069 0 761 864 840 853 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_5_10) (fun _ => v4_1_4_10) (fun _ => v4_1_5_9) (fun _ => v3_2_5_10) (by decide)
theorem v4_1_6_9 : Floor4 α 4 1 6 9 1050 :=
  floor4_step 4 1 6 9 1050 0 745 840 831 835 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_6_9) (fun _ => v4_1_5_9) (fun _ => v4_1_6_8) (fun _ => v3_2_6_9) (by decide)
theorem v4_1_7_8 : Floor4 α 4 1 7 8 1043 :=
  floor4_step 4 1 7 8 1043 0 739 831 828 828 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_7_8) (fun _ => v4_1_6_8) (fun _ => v4_1_7_7) (fun _ => v3_2_7_8) (by decide)
theorem v4_1_8_7 : Floor4 α 4 1 8 7 1043 :=
  floor4_step 4 1 8 7 1043 0 739 828 831 828 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_8_7) (fun _ => v4_1_7_7) (fun _ => v4_1_8_6) (fun _ => v3_2_8_7) (by decide)
theorem v4_1_9_6 : Floor4 α 4 1 9 6 1050 :=
  floor4_step 4 1 9 6 1050 0 745 831 840 835 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_9_6) (fun _ => v4_1_8_6) (fun _ => v4_1_9_5) (fun _ => v3_2_9_6) (by decide)
theorem v4_1_10_5 : Floor4 α 4 1 10 5 1069 :=
  floor4_step 4 1 10 5 1069 0 761 840 864 853 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_10_5) (fun _ => v4_1_9_5) (fun _ => v4_1_10_4) (fun _ => v3_2_10_5) (by decide)
theorem v4_1_11_4 : Floor4 α 4 1 11 4 1110 :=
  floor4_step 4 1 11 4 1110 0 796 864 918 889 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_11_4) (fun _ => v4_1_10_4) (fun _ => v4_1_11_3) (fun _ => v3_2_11_4) (by decide)
theorem v4_1_12_3 : Floor4 α 4 1 12 3 1190 :=
  floor4_step 4 1 12 3 1190 0 863 918 1022 957 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_12_3) (fun _ => v4_1_11_3) (fun _ => v4_1_12_2) (fun _ => v3_2_12_3) (by decide)
theorem v4_1_13_2 : Floor4 α 4 1 13 2 1333 :=
  floor4_step 4 1 13 2 1333 0 982 1022 1213 1078 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_13_2) (fun _ => v4_1_12_2) (fun _ => v4_1_13_1) (fun _ => v3_2_13_2) (by decide)
theorem v4_1_14_1 : Floor4 α 4 1 14 1 1581 :=
  floor4_step 4 1 14 1 1581 0 1191 1213 1549 1288 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_14_1) (fun _ => v4_1_13_1) (fun _ => v4_1_14_0) (fun _ => v3_2_14_1) (by decide)
theorem v4_1_15_0 : Floor4 α 4 1 15 0 1999 :=
  floor4_step 4 1 15 0 1999 0 1549 1549 0 1648 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_15_0) (fun _ => v4_1_14_0) (fun _ => floor_zero _) (fun _ => v3_2_15_0) (by decide)
theorem v5_0_0_14 : Floor4 α 5 0 0 14 1883 :=
  floor4_step 5 0 0 14 1883 0 0 0 1449 1549 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_0_13) (fun _ => v4_1_0_14) (by decide)
theorem v5_0_1_13 : Floor4 α 5 0 1 13 1497 :=
  floor4_step 5 0 1 13 1497 0 0 1449 1142 1213 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_0_13) (fun _ => v5_0_1_12) (fun _ => v4_1_1_13) (by decide)
theorem v5_0_2_12 : Floor4 α 5 0 2 12 1274 :=
  floor4_step 5 0 2 12 1274 0 0 1142 974 1022 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_1_12) (fun _ => v5_0_2_11) (fun _ => v4_1_2_12) (by decide)
theorem v5_0_3_11 : Floor4 α 5 0 3 11 1153 :=
  floor4_step 5 0 3 11 1153 0 0 974 890 918 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_2_11) (fun _ => v5_0_3_10) (fun _ => v4_1_3_11) (by decide)
theorem v5_0_4_10 : Floor4 α 5 0 4 10 1092 :=
  floor4_step 5 0 4 10 1092 0 0 890 853 864 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_3_10) (fun _ => v5_0_4_9) (fun _ => v4_1_4_10) (by decide)
theorem v5_0_5_9 : Floor4 α 5 0 5 9 1065 :=
  floor4_step 5 0 5 9 1065 0 0 853 841 840 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_4_9) (fun _ => v5_0_5_8) (fun _ => v4_1_5_9) (by decide)
theorem v5_0_6_8 : Floor4 α 5 0 6 8 1056 :=
  floor4_step 5 0 6 8 1056 0 0 841 838 831 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_5_8) (fun _ => v5_0_6_7) (fun _ => v4_1_6_8) (by decide)
theorem v5_0_7_7 : Floor4 α 5 0 7 7 1054 :=
  floor4_step 5 0 7 7 1054 0 0 838 838 828 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_6_7) (fun _ => v5_0_7_6) (fun _ => v4_1_7_7) (by decide)
theorem v5_0_8_6 : Floor4 α 5 0 8 6 1056 :=
  floor4_step 5 0 8 6 1056 0 0 838 841 831 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_7_6) (fun _ => v5_0_8_5) (fun _ => v4_1_8_6) (by decide)
theorem v5_0_9_5 : Floor4 α 5 0 9 5 1065 :=
  floor4_step 5 0 9 5 1065 0 0 841 853 840 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_8_5) (fun _ => v5_0_9_4) (fun _ => v4_1_9_5) (by decide)
theorem v5_0_10_4 : Floor4 α 5 0 10 4 1092 :=
  floor4_step 5 0 10 4 1092 0 0 853 890 864 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_9_4) (fun _ => v5_0_10_3) (fun _ => v4_1_10_4) (by decide)
theorem v5_0_11_3 : Floor4 α 5 0 11 3 1153 :=
  floor4_step 5 0 11 3 1153 0 0 890 974 918 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_10_3) (fun _ => v5_0_11_2) (fun _ => v4_1_11_3) (by decide)
theorem v5_0_12_2 : Floor4 α 5 0 12 2 1274 :=
  floor4_step 5 0 12 2 1274 0 0 974 1142 1022 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_11_2) (fun _ => v5_0_12_1) (fun _ => v4_1_12_2) (by decide)
theorem v5_0_13_1 : Floor4 α 5 0 13 1 1497 :=
  floor4_step 5 0 13 1 1497 0 0 1142 1449 1213 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_12_1) (fun _ => v5_0_13_0) (fun _ => v4_1_13_1) (by decide)
theorem v5_0_14_0 : Floor4 α 5 0 14 0 1883 :=
  floor4_step 5 0 14 0 1883 0 0 1449 0 1549 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_13_0) (fun _ => floor_zero _) (fun _ => v4_1_14_0) (by decide)
theorem v5_1_0_13 : Floor4 α 5 1 0 13 1883 :=
  floor4_step 5 1 0 13 1883 0 1449 0 1449 1549 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_0_13) (fun _ => floor_zero _) (fun _ => v5_1_0_12) (fun _ => v4_2_0_13) (by decide)
theorem v5_1_1_12 : Floor4 α 5 1 1 12 1533 :=
  floor4_step 5 1 1 12 1533 0 1142 1449 1175 1242 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_1_12) (fun _ => v5_1_0_12) (fun _ => v5_1_1_11) (fun _ => v4_2_1_12) (by decide)
theorem v5_1_2_11 : Floor4 α 5 1 2 11 1341 :=
  floor4_step 5 1 2 11 1341 0 974 1175 1036 1075 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_2_11) (fun _ => v5_1_1_11) (fun _ => v5_1_2_10) (fun _ => v4_2_2_11) (by decide)
theorem v5_1_3_10 : Floor4 α 5 1 3 10 1247 :=
  floor4_step 5 1 3 10 1247 0 890 1036 977 992 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_3_10) (fun _ => v5_1_2_10) (fun _ => v5_1_3_9) (fun _ => v4_2_3_10) (by decide)
theorem v5_1_4_9 : Floor4 α 5 1 4 9 1208 :=
  floor4_step 5 1 4 9 1208 0 853 977 958 956 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_4_9) (fun _ => v5_1_3_9) (fun _ => v5_1_4_8) (fun _ => v4_2_4_9) (by decide)
theorem v5_1_5_8 : Floor4 α 5 1 5 8 1196 :=
  floor4_step 5 1 5 8 1196 0 841 958 955 944 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_5_8) (fun _ => v5_1_4_8) (fun _ => v5_1_5_7) (fun _ => v4_2_5_8) (by decide)
theorem v5_1_6_7 : Floor4 α 5 1 6 7 1193 :=
  floor4_step 5 1 6 7 1193 0 838 955 956 940 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_6_7) (fun _ => v5_1_5_7) (fun _ => v5_1_6_6) (fun _ => v4_2_6_7) (by decide)
theorem v5_1_7_6 : Floor4 α 5 1 7 6 1193 :=
  floor4_step 5 1 7 6 1193 0 838 956 955 940 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_7_6) (fun _ => v5_1_6_6) (fun _ => v5_1_7_5) (fun _ => v4_2_7_6) (by decide)
theorem v5_1_8_5 : Floor4 α 5 1 8 5 1196 :=
  floor4_step 5 1 8 5 1196 0 841 955 958 944 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_8_5) (fun _ => v5_1_7_5) (fun _ => v5_1_8_4) (fun _ => v4_2_8_5) (by decide)
theorem v5_1_9_4 : Floor4 α 5 1 9 4 1208 :=
  floor4_step 5 1 9 4 1208 0 853 958 977 956 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_9_4) (fun _ => v5_1_8_4) (fun _ => v5_1_9_3) (fun _ => v4_2_9_4) (by decide)
theorem v5_1_10_3 : Floor4 α 5 1 10 3 1247 :=
  floor4_step 5 1 10 3 1247 0 890 977 1036 992 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_10_3) (fun _ => v5_1_9_3) (fun _ => v5_1_10_2) (fun _ => v4_2_10_3) (by decide)
theorem v5_1_11_2 : Floor4 α 5 1 11 2 1341 :=
  floor4_step 5 1 11 2 1341 0 974 1036 1175 1075 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_11_2) (fun _ => v5_1_10_2) (fun _ => v5_1_11_1) (fun _ => v4_2_11_2) (by decide)
theorem v5_1_12_1 : Floor4 α 5 1 12 1 1533 :=
  floor4_step 5 1 12 1 1533 0 1142 1175 1449 1242 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_12_1) (fun _ => v5_1_11_1) (fun _ => v5_1_12_0) (fun _ => v4_2_12_1) (by decide)
theorem v5_1_13_0 : Floor4 α 5 1 13 0 1883 :=
  floor4_step 5 1 13 0 1883 0 1449 1449 0 1549 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_13_0) (fun _ => v5_1_12_0) (fun _ => floor_zero _) (fun _ => v4_2_13_0) (by decide)
theorem v6_0_0_12 : Floor4 α 6 0 0 12 1768 :=
  floor4_step 6 0 0 12 1768 0 0 0 1350 1449 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_0_11) (fun _ => v5_1_0_12) (by decide)
theorem v6_0_1_11 : Floor4 α 6 0 1 11 1457 :=
  floor4_step 6 0 1 11 1457 0 0 1350 1111 1175 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_0_11) (fun _ => v6_0_1_10) (fun _ => v5_1_1_11) (by decide)
theorem v6_0_2_10 : Floor4 α 6 0 2 10 1300 :=
  floor4_step 6 0 2 10 1300 0 0 1111 1003 1036 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_1_10) (fun _ => v6_0_2_9) (fun _ => v5_1_2_10) (by decide)
theorem v6_0_3_9 : Floor4 α 6 0 3 9 1234 :=
  floor4_step 6 0 3 9 1234 0 0 1003 968 977 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_2_9) (fun _ => v6_0_3_8) (fun _ => v5_1_3_9) (by decide)
theorem v6_0_4_8 : Floor4 α 6 0 4 8 1215 :=
  floor4_step 6 0 4 8 1215 0 0 968 964 958 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_3_8) (fun _ => v6_0_4_7) (fun _ => v5_1_4_8) (by decide)
theorem v6_0_5_7 : Floor4 α 6 0 5 7 1214 :=
  floor4_step 6 0 5 7 1214 0 0 964 968 955 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_4_7) (fun _ => v6_0_5_6) (fun _ => v5_1_5_7) (by decide)
theorem v6_0_6_6 : Floor4 α 6 0 6 6 1216 :=
  floor4_step 6 0 6 6 1216 0 0 968 968 956 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_5_6) (fun _ => v6_0_6_5) (fun _ => v5_1_6_6) (by decide)
theorem v6_0_7_5 : Floor4 α 6 0 7 5 1214 :=
  floor4_step 6 0 7 5 1214 0 0 968 964 955 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_6_5) (fun _ => v6_0_7_4) (fun _ => v5_1_7_5) (by decide)
theorem v6_0_8_4 : Floor4 α 6 0 8 4 1215 :=
  floor4_step 6 0 8 4 1215 0 0 964 968 958 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_7_4) (fun _ => v6_0_8_3) (fun _ => v5_1_8_4) (by decide)
theorem v6_0_9_3 : Floor4 α 6 0 9 3 1234 :=
  floor4_step 6 0 9 3 1234 0 0 968 1003 977 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_8_3) (fun _ => v6_0_9_2) (fun _ => v5_1_9_3) (by decide)
theorem v6_0_10_2 : Floor4 α 6 0 10 2 1300 :=
  floor4_step 6 0 10 2 1300 0 0 1003 1111 1036 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_9_2) (fun _ => v6_0_10_1) (fun _ => v5_1_10_2) (by decide)
theorem v6_0_11_1 : Floor4 α 6 0 11 1 1457 :=
  floor4_step 6 0 11 1 1457 0 0 1111 1350 1175 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_10_1) (fun _ => v6_0_11_0) (fun _ => v5_1_11_1) (by decide)
theorem v6_0_12_0 : Floor4 α 6 0 12 0 1768 :=
  floor4_step 6 0 12 0 1768 0 0 1350 0 1449 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_11_0) (fun _ => floor_zero _) (fun _ => v5_1_12_0) (by decide)
theorem v6_1_0_11 : Floor4 α 6 1 0 11 1768 :=
  floor4_step 6 1 0 11 1768 0 1350 0 1350 1449 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_0_11) (fun _ => floor_zero _) (fun _ => v6_1_0_10) (fun _ => v5_2_0_11) (by decide)
theorem v6_1_1_10 : Floor4 α 6 1 1 10 1502 :=
  floor4_step 6 1 1 10 1502 0 1111 1350 1152 1213 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_1_10) (fun _ => v6_1_0_10) (fun _ => v6_1_1_9) (fun _ => v5_2_1_10) (by decide)
theorem v6_1_2_9 : Floor4 α 6 1 2 9 1387 :=
  floor4_step 6 1 2 9 1387 0 1003 1152 1080 1109 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_2_9) (fun _ => v6_1_1_9) (fun _ => v6_1_2_8) (fun _ => v5_2_2_9) (by decide)
theorem v6_1_3_8 : Floor4 α 6 1 3 8 1349 :=
  floor4_step 6 1 3 8 1349 0 968 1080 1066 1074 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_3_8) (fun _ => v6_1_2_8) (fun _ => v6_1_3_7) (fun _ => v5_2_3_8) (by decide)
theorem v6_1_4_7 : Floor4 α 6 1 4 7 1347 :=
  floor4_step 6 1 4 7 1347 0 964 1066 1073 1070 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_4_7) (fun _ => v6_1_3_7) (fun _ => v6_1_4_6) (fun _ => v5_2_4_7) (by decide)
theorem v6_1_5_6 : Floor4 α 6 1 5 6 1352 :=
  floor4_step 6 1 5 6 1352 0 968 1073 1077 1074 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_5_6) (fun _ => v6_1_4_6) (fun _ => v6_1_5_5) (fun _ => v5_2_5_6) (by decide)
theorem v6_1_6_5 : Floor4 α 6 1 6 5 1352 :=
  floor4_step 6 1 6 5 1352 0 968 1077 1073 1074 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_6_5) (fun _ => v6_1_5_5) (fun _ => v6_1_6_4) (fun _ => v5_2_6_5) (by decide)
theorem v6_1_7_4 : Floor4 α 6 1 7 4 1347 :=
  floor4_step 6 1 7 4 1347 0 964 1073 1066 1070 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_7_4) (fun _ => v6_1_6_4) (fun _ => v6_1_7_3) (fun _ => v5_2_7_4) (by decide)
theorem v6_1_8_3 : Floor4 α 6 1 8 3 1349 :=
  floor4_step 6 1 8 3 1349 0 968 1066 1080 1074 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_8_3) (fun _ => v6_1_7_3) (fun _ => v6_1_8_2) (fun _ => v5_2_8_3) (by decide)
theorem v6_1_9_2 : Floor4 α 6 1 9 2 1387 :=
  floor4_step 6 1 9 2 1387 0 1003 1080 1152 1109 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_9_2) (fun _ => v6_1_8_2) (fun _ => v6_1_9_1) (fun _ => v5_2_9_2) (by decide)
theorem v6_1_10_1 : Floor4 α 6 1 10 1 1502 :=
  floor4_step 6 1 10 1 1502 0 1111 1152 1350 1213 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_10_1) (fun _ => v6_1_9_1) (fun _ => v6_1_10_0) (fun _ => v5_2_10_1) (by decide)
theorem v6_1_11_0 : Floor4 α 6 1 11 0 1768 :=
  floor4_step 6 1 11 0 1768 0 1350 1350 0 1449 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_11_0) (fun _ => v6_1_10_0) (fun _ => floor_zero _) (fun _ => v5_2_11_0) (by decide)
theorem v7_0_0_10 : Floor4 α 7 0 0 10 1653 :=
  floor4_step 7 0 0 10 1653 0 0 0 1250 1350 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_0_9) (fun _ => v6_1_0_10) (by decide)
theorem v7_0_1_9 : Floor4 α 7 0 1 9 1434 :=
  floor4_step 7 0 1 9 1434 0 0 1250 1095 1152 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_0_9) (fun _ => v7_0_1_8) (fun _ => v6_1_1_9) (by decide)
theorem v7_0_2_8 : Floor4 α 7 0 2 8 1354 :=
  floor4_step 7 0 2 8 1354 0 0 1095 1052 1080 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_1_8) (fun _ => v7_0_2_7) (fun _ => v6_1_2_8) (by decide)
theorem v7_0_3_7 : Floor4 α 7 0 3 7 1340 :=
  floor4_step 7 0 3 7 1340 0 0 1052 1054 1066 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_2_7) (fun _ => v7_0_3_6) (fun _ => v6_1_3_7) (by decide)
theorem v7_0_4_6 : Floor4 α 7 0 4 6 1349 :=
  floor4_step 7 0 4 6 1349 0 0 1054 1064 1073 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_3_6) (fun _ => v7_0_4_5) (fun _ => v6_1_4_6) (by decide)
theorem v7_0_5_5 : Floor4 α 7 0 5 5 1354 :=
  floor4_step 7 0 5 5 1354 0 0 1064 1064 1077 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_4_5) (fun _ => v7_0_5_4) (fun _ => v6_1_5_5) (by decide)
theorem v7_0_6_4 : Floor4 α 7 0 6 4 1349 :=
  floor4_step 7 0 6 4 1349 0 0 1064 1054 1073 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_5_4) (fun _ => v7_0_6_3) (fun _ => v6_1_6_4) (by decide)
theorem v7_0_7_3 : Floor4 α 7 0 7 3 1340 :=
  floor4_step 7 0 7 3 1340 0 0 1054 1052 1066 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_6_3) (fun _ => v7_0_7_2) (fun _ => v6_1_7_3) (by decide)
theorem v7_0_8_2 : Floor4 α 7 0 8 2 1354 :=
  floor4_step 7 0 8 2 1354 0 0 1052 1095 1080 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_7_2) (fun _ => v7_0_8_1) (fun _ => v6_1_8_2) (by decide)
theorem v7_0_9_1 : Floor4 α 7 0 9 1 1434 :=
  floor4_step 7 0 9 1 1434 0 0 1095 1250 1152 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_8_1) (fun _ => v7_0_9_0) (fun _ => v6_1_9_1) (by decide)
theorem v7_0_10_0 : Floor4 α 7 0 10 0 1653 :=
  floor4_step 7 0 10 0 1653 0 0 1250 0 1350 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_9_0) (fun _ => floor_zero _) (fun _ => v6_1_10_0) (by decide)
theorem v7_1_0_9 : Floor4 α 7 1 0 9 1653 :=
  floor4_step 7 1 0 9 1653 0 1250 0 1250 1350 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_0_9) (fun _ => floor_zero _) (fun _ => v7_1_0_8) (fun _ => v6_2_0_9) (by decide)
theorem v7_1_1_8 : Floor4 α 7 1 1 8 1485 :=
  floor4_step 7 1 1 8 1485 0 1095 1250 1138 1197 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_1_8) (fun _ => v7_1_0_8) (fun _ => v7_1_1_7) (fun _ => v6_2_1_8) (by decide)
theorem v7_1_2_7 : Floor4 α 7 1 2 7 1440 :=
  floor4_step 7 1 2 7 1440 0 1052 1138 1121 1155 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_2_7) (fun _ => v7_1_1_7) (fun _ => v7_1_2_6) (fun _ => v6_2_2_7) (by decide)
theorem v7_1_3_6 : Floor4 α 7 1 3 6 1445 :=
  floor4_step 7 1 3 6 1445 0 1054 1121 1133 1159 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_3_6) (fun _ => v7_1_2_6) (fun _ => v7_1_3_5) (fun _ => v6_2_3_6) (by decide)
theorem v7_1_4_5 : Floor4 α 7 1 4 5 1456 :=
  floor4_step 7 1 4 5 1456 0 1064 1133 1140 1168 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_4_5) (fun _ => v7_1_3_5) (fun _ => v7_1_4_4) (fun _ => v6_2_4_5) (by decide)
theorem v7_1_5_4 : Floor4 α 7 1 5 4 1456 :=
  floor4_step 7 1 5 4 1456 0 1064 1140 1133 1168 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_5_4) (fun _ => v7_1_4_4) (fun _ => v7_1_5_3) (fun _ => v6_2_5_4) (by decide)
theorem v7_1_6_3 : Floor4 α 7 1 6 3 1445 :=
  floor4_step 7 1 6 3 1445 0 1054 1133 1121 1159 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_6_3) (fun _ => v7_1_5_3) (fun _ => v7_1_6_2) (fun _ => v6_2_6_3) (by decide)
theorem v7_1_7_2 : Floor4 α 7 1 7 2 1440 :=
  floor4_step 7 1 7 2 1440 0 1052 1121 1138 1155 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_7_2) (fun _ => v7_1_6_2) (fun _ => v7_1_7_1) (fun _ => v6_2_7_2) (by decide)
theorem v7_1_8_1 : Floor4 α 7 1 8 1 1485 :=
  floor4_step 7 1 8 1 1485 0 1095 1138 1250 1197 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_8_1) (fun _ => v7_1_7_1) (fun _ => v7_1_8_0) (fun _ => v6_2_8_1) (by decide)
theorem v7_1_9_0 : Floor4 α 7 1 9 0 1653 :=
  floor4_step 7 1 9 0 1653 0 1250 1250 0 1350 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_9_0) (fun _ => v7_1_8_0) (fun _ => floor_zero _) (fun _ => v6_2_9_0) (by decide)
theorem v8_0_0_8 : Floor4 α 8 0 0 8 1538 :=
  floor4_step 8 0 0 8 1538 0 0 0 1151 1250 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_0_7) (fun _ => v7_1_0_8) (by decide)
theorem v8_0_1_7 : Floor4 α 8 0 1 7 1417 :=
  floor4_step 8 0 1 7 1417 0 0 1151 1078 1138 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_0_7) (fun _ => v8_0_1_6) (fun _ => v7_1_1_7) (by decide)
theorem v8_0_2_6 : Floor4 α 8 0 2 6 1398 :=
  floor4_step 8 0 2 6 1398 0 0 1078 1077 1121 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_1_6) (fun _ => v8_0_2_5) (fun _ => v7_1_2_6) (by decide)
theorem v8_0_3_5 : Floor4 α 8 0 3 5 1411 :=
  floor4_step 8 0 3 5 1411 0 0 1077 1089 1133 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_2_5) (fun _ => v8_0_3_4) (fun _ => v7_1_3_5) (by decide)
theorem v8_0_4_4 : Floor4 α 8 0 4 4 1419 :=
  floor4_step 8 0 4 4 1419 0 0 1089 1089 1140 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_3_4) (fun _ => v8_0_4_3) (fun _ => v7_1_4_4) (by decide)
theorem v8_0_5_3 : Floor4 α 8 0 5 3 1411 :=
  floor4_step 8 0 5 3 1411 0 0 1089 1077 1133 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_4_3) (fun _ => v8_0_5_2) (fun _ => v7_1_5_3) (by decide)
theorem v8_0_6_2 : Floor4 α 8 0 6 2 1398 :=
  floor4_step 8 0 6 2 1398 0 0 1077 1078 1121 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_5_2) (fun _ => v8_0_6_1) (fun _ => v7_1_6_2) (by decide)
theorem v8_0_7_1 : Floor4 α 8 0 7 1 1417 :=
  floor4_step 8 0 7 1 1417 0 0 1078 1151 1138 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_6_1) (fun _ => v8_0_7_0) (fun _ => v7_1_7_1) (by decide)
theorem v8_0_8_0 : Floor4 α 8 0 8 0 1538 :=
  floor4_step 8 0 8 0 1538 0 0 1151 0 1250 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_7_0) (fun _ => floor_zero _) (fun _ => v7_1_8_0) (by decide)
theorem v8_1_0_7 : Floor4 α 8 1 0 7 1538 :=
  floor4_step 8 1 0 7 1538 0 1151 0 1151 1250 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_0_7) (fun _ => floor_zero _) (fun _ => v8_1_0_6) (fun _ => v7_2_0_7) (by decide)
theorem v8_1_1_6 : Floor4 α 8 1 1 6 1459 :=
  floor4_step 8 1 1 6 1459 0 1078 1151 1109 1177 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_1_6) (fun _ => v8_1_0_6) (fun _ => v8_1_1_5) (fun _ => v7_2_1_6) (by decide)
theorem v8_1_2_5 : Floor4 α 8 1 2 5 1459 :=
  floor4_step 8 1 2 5 1459 0 1077 1109 1118 1177 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_2_5) (fun _ => v8_1_1_5) (fun _ => v8_1_2_4) (fun _ => v7_2_2_5) (by decide)
theorem v8_1_3_4 : Floor4 α 8 1 3 4 1474 :=
  floor4_step 8 1 3 4 1474 0 1089 1118 1126 1191 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_3_4) (fun _ => v8_1_2_4) (fun _ => v8_1_3_3) (fun _ => v7_2_3_4) (by decide)
theorem v8_1_4_3 : Floor4 α 8 1 4 3 1474 :=
  floor4_step 8 1 4 3 1474 0 1089 1126 1118 1191 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_4_3) (fun _ => v8_1_3_3) (fun _ => v8_1_4_2) (fun _ => v7_2_4_3) (by decide)
theorem v8_1_5_2 : Floor4 α 8 1 5 2 1459 :=
  floor4_step 8 1 5 2 1459 0 1077 1118 1109 1177 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_5_2) (fun _ => v8_1_4_2) (fun _ => v8_1_5_1) (fun _ => v7_2_5_2) (by decide)
theorem v8_1_6_1 : Floor4 α 8 1 6 1 1459 :=
  floor4_step 8 1 6 1 1459 0 1078 1109 1151 1177 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_6_1) (fun _ => v8_1_5_1) (fun _ => v8_1_6_0) (fun _ => v7_2_6_1) (by decide)
theorem v8_1_7_0 : Floor4 α 8 1 7 0 1538 :=
  floor4_step 8 1 7 0 1538 0 1151 1151 0 1250 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_7_0) (fun _ => v8_1_6_0) (fun _ => floor_zero _) (fun _ => v7_2_7_0) (by decide)
theorem v9_0_0_6 : Floor4 α 9 0 0 6 1423 :=
  floor4_step 9 0 0 6 1423 0 0 0 1052 1151 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_0_5) (fun _ => v8_1_0_6) (by decide)
theorem v9_0_1_5 : Floor4 α 9 0 1 5 1378 :=
  floor4_step 9 0 1 5 1378 0 0 1052 1033 1109 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_0_5) (fun _ => v9_0_1_4) (fun _ => v8_1_1_5) (by decide)
theorem v9_0_2_4 : Floor4 α 9 0 2 4 1388 :=
  floor4_step 9 0 2 4 1388 0 0 1033 1044 1118 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_1_4) (fun _ => v9_0_2_3) (fun _ => v8_1_2_4) (by decide)
theorem v9_0_3_3 : Floor4 α 9 0 3 3 1397 :=
  floor4_step 9 0 3 3 1397 0 0 1044 1044 1126 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_2_3) (fun _ => v9_0_3_2) (fun _ => v8_1_3_3) (by decide)
theorem v9_0_4_2 : Floor4 α 9 0 4 2 1388 :=
  floor4_step 9 0 4 2 1388 0 0 1044 1033 1118 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_3_2) (fun _ => v9_0_4_1) (fun _ => v8_1_4_2) (by decide)
theorem v9_0_5_1 : Floor4 α 9 0 5 1 1378 :=
  floor4_step 9 0 5 1 1378 0 0 1033 1052 1109 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_4_1) (fun _ => v9_0_5_0) (fun _ => v8_1_5_1) (by decide)
theorem v9_0_6_0 : Floor4 α 9 0 6 0 1423 :=
  floor4_step 9 0 6 0 1423 0 0 1052 0 1151 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_5_0) (fun _ => floor_zero _) (fun _ => v8_1_6_0) (by decide)
theorem v9_1_0_5 : Floor4 α 9 1 0 5 1423 :=
  floor4_step 9 1 0 5 1423 0 1052 0 1052 1151 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_0_0_5) (fun _ => floor_zero _) (fun _ => v9_1_0_4) (fun _ => v8_2_0_5) (by decide)
theorem v9_1_1_4 : Floor4 α 9 1 1 4 1401 :=
  floor4_step 9 1 1 4 1401 0 1033 1052 1046 1130 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_0_1_4) (fun _ => v9_1_0_4) (fun _ => v9_1_1_3) (fun _ => v8_2_1_4) (by decide)
theorem v9_1_2_3 : Floor4 α 9 1 2 3 1413 :=
  floor4_step 9 1 2 3 1413 0 1044 1046 1052 1141 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_0_2_3) (fun _ => v9_1_1_3) (fun _ => v9_1_2_2) (fun _ => v8_2_2_3) (by decide)
theorem v9_1_3_2 : Floor4 α 9 1 3 2 1413 :=
  floor4_step 9 1 3 2 1413 0 1044 1052 1046 1141 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_0_3_2) (fun _ => v9_1_2_2) (fun _ => v9_1_3_1) (fun _ => v8_2_3_2) (by decide)
theorem v9_1_4_1 : Floor4 α 9 1 4 1 1401 :=
  floor4_step 9 1 4 1 1401 0 1033 1046 1052 1130 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_0_4_1) (fun _ => v9_1_3_1) (fun _ => v9_1_4_0) (fun _ => v8_2_4_1) (by decide)
theorem v9_1_5_0 : Floor4 α 9 1 5 0 1423 :=
  floor4_step 9 1 5 0 1423 0 1052 1052 0 1151 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_0_5_0) (fun _ => v9_1_4_0) (fun _ => floor_zero _) (fun _ => v8_2_5_0) (by decide)
theorem v10_0_0_4 : Floor4 α 10 0 0 4 1310 :=
  floor4_step 10 0 0 4 1310 0 0 0 958 1052 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_0_0_3) (fun _ => v9_1_0_4) (by decide)
theorem v10_0_1_3 : Floor4 α 10 0 1 3 1303 :=
  floor4_step 10 0 1 3 1303 0 0 958 958 1046 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_0_0_3) (fun _ => v10_0_1_2) (fun _ => v9_1_1_3) (by decide)
theorem v10_0_2_2 : Floor4 α 10 0 2 2 1310 :=
  floor4_step 10 0 2 2 1310 0 0 958 958 1052 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_0_1_2) (fun _ => v10_0_2_1) (fun _ => v9_1_2_2) (by decide)
theorem v10_0_3_1 : Floor4 α 10 0 3 1 1303 :=
  floor4_step 10 0 3 1 1303 0 0 958 958 1046 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_0_2_1) (fun _ => v10_0_3_0) (fun _ => v9_1_3_1) (by decide)
theorem v10_0_4_0 : Floor4 α 10 0 4 0 1310 :=
  floor4_step 10 0 4 0 1310 0 0 958 0 1052 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_0_3_0) (fun _ => floor_zero _) (fun _ => v9_1_4_0) (by decide)
theorem v10_1_0_3 : Floor4 α 10 1 0 3 1310 :=
  floor4_step 10 1 0 3 1310 0 958 0 958 1052 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_0_0_3) (fun _ => floor_zero _) (fun _ => v10_1_0_2) (fun _ => v9_2_0_3) (by decide)
theorem v10_1_1_2 : Floor4 α 10 1 1 2 1310 :=
  floor4_step 10 1 1 2 1310 0 958 958 958 1052 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_0_1_2) (fun _ => v10_1_0_2) (fun _ => v10_1_1_1) (fun _ => v9_2_1_2) (by decide)
theorem v10_1_2_1 : Floor4 α 10 1 2 1 1310 :=
  floor4_step 10 1 2 1 1310 0 958 958 958 1052 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_0_2_1) (fun _ => v10_1_1_1) (fun _ => v10_1_2_0) (fun _ => v9_2_2_1) (by decide)
theorem v10_1_3_0 : Floor4 α 10 1 3 0 1310 :=
  floor4_step 10 1 3 0 1310 0 958 958 0 1052 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_0_3_0) (fun _ => v10_1_2_0) (fun _ => floor_zero _) (fun _ => v9_2_3_0) (by decide)
theorem v11_0_0_2 : Floor4 α 11 0 0 2 1202 :=
  floor4_step 11 0 0 2 1202 0 0 0 875 958 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v11_0_0_1) (fun _ => v10_1_0_2) (by decide)
theorem v11_0_1_1 : Floor4 α 11 0 1 1 1202 :=
  floor4_step 11 0 1 1 1202 0 0 875 875 958 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v11_0_0_1) (fun _ => v11_0_1_0) (fun _ => v10_1_1_1) (by decide)
theorem v11_0_2_0 : Floor4 α 11 0 2 0 1202 :=
  floor4_step 11 0 2 0 1202 0 0 875 0 958 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v11_0_1_0) (fun _ => floor_zero _) (fun _ => v10_1_2_0) (by decide)
theorem v11_1_0_1 : Floor4 α 11 1 0 1 1202 :=
  floor4_step 11 1 0 1 1202 0 875 0 875 958 (by decide)
    (fun _ => floor_zero _) (fun _ => v11_0_0_1) (fun _ => floor_zero _) (fun _ => v11_1_0_0) (fun _ => v10_2_0_1) (by decide)
theorem v11_1_1_0 : Floor4 α 11 1 1 0 1202 :=
  floor4_step 11 1 1 0 1202 0 875 875 0 958 (by decide)
    (fun _ => floor_zero _) (fun _ => v11_0_1_0) (fun _ => v11_1_0_0) (fun _ => floor_zero _) (fun _ => v10_2_1_0) (by decide)
theorem v12_0_0_0 : Floor4 α 12 0 0 0 1221 :=
  floor4_step 12 0 0 0 1221 712 0 0 0 0 (by decide)
    (fun _ => v11_0_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
end SharpHyperbola.Mixed
