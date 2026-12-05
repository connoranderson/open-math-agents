import SevenMixedTable34M25
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_2_0_24 : Floor4 α 0 2 0 24 3841 :=
  floor4_step 0 2 0 24 3841 0 3102 0 3102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_0_24) (fun _ => floor_zero _) (fun _ => v0_2_0_23) (fun _ => floor_zero _) (by decide)
theorem v0_2_1_23 : Floor4 α 0 2 1 23 3102 :=
  floor4_step 0 2 1 23 3102 0 2481 3102 2481 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_1_23) (fun _ => v0_2_0_23) (fun _ => v0_2_1_22) (fun _ => floor_zero _) (by decide)
theorem v0_2_2_22 : Floor4 α 0 2 2 22 2617 :=
  floor4_step 0 2 2 22 2617 0 2083 2481 2083 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_2_22) (fun _ => v0_2_1_22) (fun _ => v0_2_2_21) (fun _ => floor_zero _) (by decide)
theorem v0_2_3_21 : Floor4 α 0 2 3 21 2296 :=
  floor4_step 0 2 3 21 2296 0 1824 2083 1824 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_3_21) (fun _ => v0_2_2_21) (fun _ => v0_2_3_20) (fun _ => floor_zero _) (by decide)
theorem v0_2_4_20 : Floor4 α 0 2 4 20 2082 :=
  floor4_step 0 2 4 20 2082 0 1655 1824 1655 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_4_20) (fun _ => v0_2_3_20) (fun _ => v0_2_4_19) (fun _ => floor_zero _) (by decide)
theorem v0_2_5_19 : Floor4 α 0 2 5 19 1938 :=
  floor4_step 0 2 5 19 1938 0 1543 1655 1543 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_5_19) (fun _ => v0_2_4_19) (fun _ => v0_2_5_18) (fun _ => floor_zero _) (by decide)
theorem v0_2_6_18 : Floor4 α 0 2 6 18 1840 :=
  floor4_step 0 2 6 18 1840 0 1469 1543 1469 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_6_18) (fun _ => v0_2_5_18) (fun _ => v0_2_6_17) (fun _ => floor_zero _) (by decide)
theorem v0_2_7_17 : Floor4 α 0 2 7 17 1773 :=
  floor4_step 0 2 7 17 1773 0 1418 1469 1418 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_7_17) (fun _ => v0_2_6_17) (fun _ => v0_2_7_16) (fun _ => floor_zero _) (by decide)
theorem v0_2_8_16 : Floor4 α 0 2 8 16 1726 :=
  floor4_step 0 2 8 16 1726 0 1383 1418 1383 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_8_16) (fun _ => v0_2_7_16) (fun _ => v0_2_8_15) (fun _ => floor_zero _) (by decide)
theorem v0_2_9_15 : Floor4 α 0 2 9 15 1694 :=
  floor4_step 0 2 9 15 1694 0 1360 1383 1360 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_9_15) (fun _ => v0_2_8_15) (fun _ => v0_2_9_14) (fun _ => floor_zero _) (by decide)
theorem v0_2_10_14 : Floor4 α 0 2 10 14 1674 :=
  floor4_step 0 2 10 14 1674 0 1345 1360 1346 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_10_14) (fun _ => v0_2_9_14) (fun _ => v0_2_10_13) (fun _ => floor_zero _) (by decide)
theorem v0_2_11_13 : Floor4 α 0 2 11 13 1662 :=
  floor4_step 0 2 11 13 1662 0 1336 1346 1339 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_11_13) (fun _ => v0_2_10_13) (fun _ => v0_2_11_12) (fun _ => floor_zero _) (by decide)
theorem v0_2_12_12 : Floor4 α 0 2 12 12 1658 :=
  floor4_step 0 2 12 12 1658 0 1333 1339 1339 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_12_12) (fun _ => v0_2_11_12) (fun _ => v0_2_12_11) (fun _ => floor_zero _) (by decide)
theorem v0_2_13_11 : Floor4 α 0 2 13 11 1662 :=
  floor4_step 0 2 13 11 1662 0 1336 1339 1346 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_13_11) (fun _ => v0_2_12_11) (fun _ => v0_2_13_10) (fun _ => floor_zero _) (by decide)
theorem v0_2_14_10 : Floor4 α 0 2 14 10 1674 :=
  floor4_step 0 2 14 10 1674 0 1345 1346 1360 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_14_10) (fun _ => v0_2_13_10) (fun _ => v0_2_14_9) (fun _ => floor_zero _) (by decide)
theorem v0_2_15_9 : Floor4 α 0 2 15 9 1694 :=
  floor4_step 0 2 15 9 1694 0 1360 1360 1383 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_15_9) (fun _ => v0_2_14_9) (fun _ => v0_2_15_8) (fun _ => floor_zero _) (by decide)
theorem v0_2_16_8 : Floor4 α 0 2 16 8 1726 :=
  floor4_step 0 2 16 8 1726 0 1383 1383 1418 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_16_8) (fun _ => v0_2_15_8) (fun _ => v0_2_16_7) (fun _ => floor_zero _) (by decide)
theorem v0_2_17_7 : Floor4 α 0 2 17 7 1773 :=
  floor4_step 0 2 17 7 1773 0 1418 1418 1469 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_17_7) (fun _ => v0_2_16_7) (fun _ => v0_2_17_6) (fun _ => floor_zero _) (by decide)
theorem v0_2_18_6 : Floor4 α 0 2 18 6 1840 :=
  floor4_step 0 2 18 6 1840 0 1469 1469 1543 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_18_6) (fun _ => v0_2_17_6) (fun _ => v0_2_18_5) (fun _ => floor_zero _) (by decide)
theorem v0_2_19_5 : Floor4 α 0 2 19 5 1938 :=
  floor4_step 0 2 19 5 1938 0 1543 1543 1655 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_19_5) (fun _ => v0_2_18_5) (fun _ => v0_2_19_4) (fun _ => floor_zero _) (by decide)
theorem v0_2_20_4 : Floor4 α 0 2 20 4 2082 :=
  floor4_step 0 2 20 4 2082 0 1655 1655 1824 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_20_4) (fun _ => v0_2_19_4) (fun _ => v0_2_20_3) (fun _ => floor_zero _) (by decide)
theorem v0_2_21_3 : Floor4 α 0 2 21 3 2296 :=
  floor4_step 0 2 21 3 2296 0 1824 1824 2083 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_21_3) (fun _ => v0_2_20_3) (fun _ => v0_2_21_2) (fun _ => floor_zero _) (by decide)
theorem v0_2_22_2 : Floor4 α 0 2 22 2 2617 :=
  floor4_step 0 2 22 2 2617 0 2083 2083 2481 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_22_2) (fun _ => v0_2_21_2) (fun _ => v0_2_22_1) (fun _ => floor_zero _) (by decide)
theorem v0_2_23_1 : Floor4 α 0 2 23 1 3102 :=
  floor4_step 0 2 23 1 3102 0 2481 2481 3102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_23_1) (fun _ => v0_2_22_1) (fun _ => v0_2_23_0) (fun _ => floor_zero _) (by decide)
theorem v0_2_24_0 : Floor4 α 0 2 24 0 3841 :=
  floor4_step 0 2 24 0 3841 0 3102 3102 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_24_0) (fun _ => v0_2_23_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_3_0_23 : Floor4 α 0 3 0 23 3841 :=
  floor4_step 0 3 0 23 3841 0 3102 0 3102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_0_23) (fun _ => floor_zero _) (fun _ => v0_3_0_22) (fun _ => floor_zero _) (by decide)
theorem v0_3_1_22 : Floor4 α 0 3 1 22 3102 :=
  floor4_step 0 3 1 22 3102 0 2481 3102 2481 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_1_22) (fun _ => v0_3_0_22) (fun _ => v0_3_1_21) (fun _ => floor_zero _) (by decide)
theorem v0_3_2_21 : Floor4 α 0 3 2 21 2617 :=
  floor4_step 0 3 2 21 2617 0 2083 2481 2083 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_2_21) (fun _ => v0_3_1_21) (fun _ => v0_3_2_20) (fun _ => floor_zero _) (by decide)
theorem v0_3_3_20 : Floor4 α 0 3 3 20 2296 :=
  floor4_step 0 3 3 20 2296 0 1824 2083 1824 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_3_20) (fun _ => v0_3_2_20) (fun _ => v0_3_3_19) (fun _ => floor_zero _) (by decide)
theorem v0_3_4_19 : Floor4 α 0 3 4 19 2082 :=
  floor4_step 0 3 4 19 2082 0 1655 1824 1655 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_4_19) (fun _ => v0_3_3_19) (fun _ => v0_3_4_18) (fun _ => floor_zero _) (by decide)
theorem v0_3_5_18 : Floor4 α 0 3 5 18 1938 :=
  floor4_step 0 3 5 18 1938 0 1543 1655 1543 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_5_18) (fun _ => v0_3_4_18) (fun _ => v0_3_5_17) (fun _ => floor_zero _) (by decide)
theorem v0_3_6_17 : Floor4 α 0 3 6 17 1840 :=
  floor4_step 0 3 6 17 1840 0 1469 1543 1469 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_6_17) (fun _ => v0_3_5_17) (fun _ => v0_3_6_16) (fun _ => floor_zero _) (by decide)
theorem v0_3_7_16 : Floor4 α 0 3 7 16 1773 :=
  floor4_step 0 3 7 16 1773 0 1418 1469 1418 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_7_16) (fun _ => v0_3_6_16) (fun _ => v0_3_7_15) (fun _ => floor_zero _) (by decide)
theorem v0_3_8_15 : Floor4 α 0 3 8 15 1726 :=
  floor4_step 0 3 8 15 1726 0 1383 1418 1383 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_8_15) (fun _ => v0_3_7_15) (fun _ => v0_3_8_14) (fun _ => floor_zero _) (by decide)
theorem v0_3_9_14 : Floor4 α 0 3 9 14 1695 :=
  floor4_step 0 3 9 14 1695 0 1360 1383 1361 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_9_14) (fun _ => v0_3_8_14) (fun _ => v0_3_9_13) (fun _ => floor_zero _) (by decide)
theorem v0_3_10_13 : Floor4 α 0 3 10 13 1675 :=
  floor4_step 0 3 10 13 1675 0 1346 1361 1348 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_10_13) (fun _ => v0_3_9_13) (fun _ => v0_3_10_12) (fun _ => floor_zero _) (by decide)
theorem v0_3_11_12 : Floor4 α 0 3 11 12 1665 :=
  floor4_step 0 3 11 12 1665 0 1339 1348 1343 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_11_12) (fun _ => v0_3_10_12) (fun _ => v0_3_11_11) (fun _ => floor_zero _) (by decide)
theorem v0_3_12_11 : Floor4 α 0 3 12 11 1665 :=
  floor4_step 0 3 12 11 1665 0 1339 1343 1348 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_12_11) (fun _ => v0_3_11_11) (fun _ => v0_3_12_10) (fun _ => floor_zero _) (by decide)
theorem v0_3_13_10 : Floor4 α 0 3 13 10 1675 :=
  floor4_step 0 3 13 10 1675 0 1346 1348 1361 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_13_10) (fun _ => v0_3_12_10) (fun _ => v0_3_13_9) (fun _ => floor_zero _) (by decide)
theorem v0_3_14_9 : Floor4 α 0 3 14 9 1695 :=
  floor4_step 0 3 14 9 1695 0 1360 1361 1383 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_14_9) (fun _ => v0_3_13_9) (fun _ => v0_3_14_8) (fun _ => floor_zero _) (by decide)
theorem v0_3_15_8 : Floor4 α 0 3 15 8 1726 :=
  floor4_step 0 3 15 8 1726 0 1383 1383 1418 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_15_8) (fun _ => v0_3_14_8) (fun _ => v0_3_15_7) (fun _ => floor_zero _) (by decide)
theorem v0_3_16_7 : Floor4 α 0 3 16 7 1773 :=
  floor4_step 0 3 16 7 1773 0 1418 1418 1469 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_16_7) (fun _ => v0_3_15_7) (fun _ => v0_3_16_6) (fun _ => floor_zero _) (by decide)
theorem v0_3_17_6 : Floor4 α 0 3 17 6 1840 :=
  floor4_step 0 3 17 6 1840 0 1469 1469 1543 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_17_6) (fun _ => v0_3_16_6) (fun _ => v0_3_17_5) (fun _ => floor_zero _) (by decide)
theorem v0_3_18_5 : Floor4 α 0 3 18 5 1938 :=
  floor4_step 0 3 18 5 1938 0 1543 1543 1655 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_18_5) (fun _ => v0_3_17_5) (fun _ => v0_3_18_4) (fun _ => floor_zero _) (by decide)
theorem v0_3_19_4 : Floor4 α 0 3 19 4 2082 :=
  floor4_step 0 3 19 4 2082 0 1655 1655 1824 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_19_4) (fun _ => v0_3_18_4) (fun _ => v0_3_19_3) (fun _ => floor_zero _) (by decide)
theorem v0_3_20_3 : Floor4 α 0 3 20 3 2296 :=
  floor4_step 0 3 20 3 2296 0 1824 1824 2083 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_20_3) (fun _ => v0_3_19_3) (fun _ => v0_3_20_2) (fun _ => floor_zero _) (by decide)
theorem v0_3_21_2 : Floor4 α 0 3 21 2 2617 :=
  floor4_step 0 3 21 2 2617 0 2083 2083 2481 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_21_2) (fun _ => v0_3_20_2) (fun _ => v0_3_21_1) (fun _ => floor_zero _) (by decide)
theorem v0_3_22_1 : Floor4 α 0 3 22 1 3102 :=
  floor4_step 0 3 22 1 3102 0 2481 2481 3102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_22_1) (fun _ => v0_3_21_1) (fun _ => v0_3_22_0) (fun _ => floor_zero _) (by decide)
theorem v0_3_23_0 : Floor4 α 0 3 23 0 3841 :=
  floor4_step 0 3 23 0 3841 0 3102 3102 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_23_0) (fun _ => v0_3_22_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_4_0_22 : Floor4 α 0 4 0 22 3841 :=
  floor4_step 0 4 0 22 3841 0 3102 0 3102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_0_22) (fun _ => floor_zero _) (fun _ => v0_4_0_21) (fun _ => floor_zero _) (by decide)
theorem v0_4_1_21 : Floor4 α 0 4 1 21 3103 :=
  floor4_step 0 4 1 21 3103 0 2481 3102 2482 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_1_21) (fun _ => v0_4_0_21) (fun _ => v0_4_1_20) (fun _ => floor_zero _) (by decide)
theorem v0_4_2_20 : Floor4 α 0 4 2 20 2619 :=
  floor4_step 0 4 2 20 2619 0 2083 2482 2085 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_2_20) (fun _ => v0_4_1_20) (fun _ => v0_4_2_19) (fun _ => floor_zero _) (by decide)
theorem v0_4_3_19 : Floor4 α 0 4 3 19 2299 :=
  floor4_step 0 4 3 19 2299 0 1824 2085 1827 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_3_19) (fun _ => v0_4_2_19) (fun _ => v0_4_3_18) (fun _ => floor_zero _) (by decide)
theorem v0_4_4_18 : Floor4 α 0 4 4 18 2086 :=
  floor4_step 0 4 4 18 2086 0 1655 1827 1659 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_4_18) (fun _ => v0_4_3_18) (fun _ => v0_4_4_17) (fun _ => floor_zero _) (by decide)
theorem v0_4_5_17 : Floor4 α 0 4 5 17 1943 :=
  floor4_step 0 4 5 17 1943 0 1543 1659 1548 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_5_17) (fun _ => v0_4_4_17) (fun _ => v0_4_5_16) (fun _ => floor_zero _) (by decide)
theorem v0_4_6_16 : Floor4 α 0 4 6 16 1846 :=
  floor4_step 0 4 6 16 1846 0 1469 1548 1475 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_6_16) (fun _ => v0_4_5_16) (fun _ => v0_4_6_15) (fun _ => floor_zero _) (by decide)
theorem v0_4_7_15 : Floor4 α 0 4 7 15 1780 :=
  floor4_step 0 4 7 15 1780 0 1418 1475 1425 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_7_15) (fun _ => v0_4_6_15) (fun _ => v0_4_7_14) (fun _ => floor_zero _) (by decide)
theorem v0_4_8_14 : Floor4 α 0 4 8 14 1734 :=
  floor4_step 0 4 8 14 1734 0 1383 1425 1391 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_8_14) (fun _ => v0_4_7_14) (fun _ => v0_4_8_13) (fun _ => floor_zero _) (by decide)
theorem v0_4_9_13 : Floor4 α 0 4 9 13 1704 :=
  floor4_step 0 4 9 13 1704 0 1361 1391 1370 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_9_13) (fun _ => v0_4_8_13) (fun _ => v0_4_9_12) (fun _ => floor_zero _) (by decide)
theorem v0_4_10_12 : Floor4 α 0 4 10 12 1687 :=
  floor4_step 0 4 10 12 1687 0 1348 1370 1360 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_10_12) (fun _ => v0_4_9_12) (fun _ => v0_4_10_11) (fun _ => floor_zero _) (by decide)
theorem v0_4_11_11 : Floor4 α 0 4 11 11 1681 :=
  floor4_step 0 4 11 11 1681 0 1343 1360 1360 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_11_11) (fun _ => v0_4_10_11) (fun _ => v0_4_11_10) (fun _ => floor_zero _) (by decide)
theorem v0_4_12_10 : Floor4 α 0 4 12 10 1687 :=
  floor4_step 0 4 12 10 1687 0 1348 1360 1370 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_12_10) (fun _ => v0_4_11_10) (fun _ => v0_4_12_9) (fun _ => floor_zero _) (by decide)
theorem v0_4_13_9 : Floor4 α 0 4 13 9 1704 :=
  floor4_step 0 4 13 9 1704 0 1361 1370 1391 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_13_9) (fun _ => v0_4_12_9) (fun _ => v0_4_13_8) (fun _ => floor_zero _) (by decide)
theorem v0_4_14_8 : Floor4 α 0 4 14 8 1734 :=
  floor4_step 0 4 14 8 1734 0 1383 1391 1425 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_14_8) (fun _ => v0_4_13_8) (fun _ => v0_4_14_7) (fun _ => floor_zero _) (by decide)
theorem v0_4_15_7 : Floor4 α 0 4 15 7 1780 :=
  floor4_step 0 4 15 7 1780 0 1418 1425 1475 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_15_7) (fun _ => v0_4_14_7) (fun _ => v0_4_15_6) (fun _ => floor_zero _) (by decide)
theorem v0_4_16_6 : Floor4 α 0 4 16 6 1846 :=
  floor4_step 0 4 16 6 1846 0 1469 1475 1548 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_16_6) (fun _ => v0_4_15_6) (fun _ => v0_4_16_5) (fun _ => floor_zero _) (by decide)
theorem v0_4_17_5 : Floor4 α 0 4 17 5 1943 :=
  floor4_step 0 4 17 5 1943 0 1543 1548 1659 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_17_5) (fun _ => v0_4_16_5) (fun _ => v0_4_17_4) (fun _ => floor_zero _) (by decide)
theorem v0_4_18_4 : Floor4 α 0 4 18 4 2086 :=
  floor4_step 0 4 18 4 2086 0 1655 1659 1827 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_18_4) (fun _ => v0_4_17_4) (fun _ => v0_4_18_3) (fun _ => floor_zero _) (by decide)
theorem v0_4_19_3 : Floor4 α 0 4 19 3 2299 :=
  floor4_step 0 4 19 3 2299 0 1824 1827 2085 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_19_3) (fun _ => v0_4_18_3) (fun _ => v0_4_19_2) (fun _ => floor_zero _) (by decide)
theorem v0_4_20_2 : Floor4 α 0 4 20 2 2619 :=
  floor4_step 0 4 20 2 2619 0 2083 2085 2482 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_20_2) (fun _ => v0_4_19_2) (fun _ => v0_4_20_1) (fun _ => floor_zero _) (by decide)
theorem v0_4_21_1 : Floor4 α 0 4 21 1 3103 :=
  floor4_step 0 4 21 1 3103 0 2481 2482 3102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_21_1) (fun _ => v0_4_20_1) (fun _ => v0_4_21_0) (fun _ => floor_zero _) (by decide)
theorem v0_4_22_0 : Floor4 α 0 4 22 0 3841 :=
  floor4_step 0 4 22 0 3841 0 3102 3102 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_22_0) (fun _ => v0_4_21_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_5_0_21 : Floor4 α 0 5 0 21 3841 :=
  floor4_step 0 5 0 21 3841 0 3102 0 3102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_0_21) (fun _ => floor_zero _) (fun _ => v0_5_0_20) (fun _ => floor_zero _) (by decide)
theorem v0_5_1_20 : Floor4 α 0 5 1 20 3107 :=
  floor4_step 0 5 1 20 3107 0 2482 3102 2486 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_1_20) (fun _ => v0_5_0_20) (fun _ => v0_5_1_19) (fun _ => floor_zero _) (by decide)
theorem v0_5_2_19 : Floor4 α 0 5 2 19 2627 :=
  floor4_step 0 5 2 19 2627 0 2085 2486 2093 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_2_19) (fun _ => v0_5_1_19) (fun _ => v0_5_2_18) (fun _ => floor_zero _) (by decide)
theorem v0_5_3_18 : Floor4 α 0 5 3 18 2310 :=
  floor4_step 0 5 3 18 2310 0 1827 2093 1838 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_3_18) (fun _ => v0_5_2_18) (fun _ => v0_5_3_17) (fun _ => floor_zero _) (by decide)
theorem v0_5_4_17 : Floor4 α 0 5 4 17 2100 :=
  floor4_step 0 5 4 17 2100 0 1659 1838 1673 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_4_17) (fun _ => v0_5_3_17) (fun _ => v0_5_4_16) (fun _ => floor_zero _) (by decide)
theorem v0_5_5_16 : Floor4 α 0 5 5 16 1960 :=
  floor4_step 0 5 5 16 1960 0 1548 1673 1565 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_5_16) (fun _ => v0_5_4_16) (fun _ => v0_5_5_15) (fun _ => floor_zero _) (by decide)
theorem v0_5_6_15 : Floor4 α 0 5 6 15 1866 :=
  floor4_step 0 5 6 15 1866 0 1475 1565 1494 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_6_15) (fun _ => v0_5_5_15) (fun _ => v0_5_6_14) (fun _ => floor_zero _) (by decide)
theorem v0_5_7_14 : Floor4 α 0 5 7 14 1802 :=
  floor4_step 0 5 7 14 1802 0 1425 1494 1447 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_7_14) (fun _ => v0_5_6_14) (fun _ => v0_5_7_13) (fun _ => floor_zero _) (by decide)
theorem v0_5_8_13 : Floor4 α 0 5 8 13 1759 :=
  floor4_step 0 5 8 13 1759 0 1391 1447 1416 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_8_13) (fun _ => v0_5_7_13) (fun _ => v0_5_8_12) (fun _ => floor_zero _) (by decide)
theorem v0_5_9_12 : Floor4 α 0 5 9 12 1733 :=
  floor4_step 0 5 9 12 1733 0 1370 1416 1399 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_9_12) (fun _ => v0_5_8_12) (fun _ => v0_5_9_11) (fun _ => floor_zero _) (by decide)
theorem v0_5_10_11 : Floor4 α 0 5 10 11 1720 :=
  floor4_step 0 5 10 11 1720 0 1360 1399 1393 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_10_11) (fun _ => v0_5_9_11) (fun _ => v0_5_10_10) (fun _ => floor_zero _) (by decide)
theorem v0_5_11_10 : Floor4 α 0 5 11 10 1720 :=
  floor4_step 0 5 11 10 1720 0 1360 1393 1399 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_11_10) (fun _ => v0_5_10_10) (fun _ => v0_5_11_9) (fun _ => floor_zero _) (by decide)
theorem v0_5_12_9 : Floor4 α 0 5 12 9 1733 :=
  floor4_step 0 5 12 9 1733 0 1370 1399 1416 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_12_9) (fun _ => v0_5_11_9) (fun _ => v0_5_12_8) (fun _ => floor_zero _) (by decide)
theorem v0_5_13_8 : Floor4 α 0 5 13 8 1759 :=
  floor4_step 0 5 13 8 1759 0 1391 1416 1447 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_13_8) (fun _ => v0_5_12_8) (fun _ => v0_5_13_7) (fun _ => floor_zero _) (by decide)
theorem v0_5_14_7 : Floor4 α 0 5 14 7 1802 :=
  floor4_step 0 5 14 7 1802 0 1425 1447 1494 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_14_7) (fun _ => v0_5_13_7) (fun _ => v0_5_14_6) (fun _ => floor_zero _) (by decide)
theorem v0_5_15_6 : Floor4 α 0 5 15 6 1866 :=
  floor4_step 0 5 15 6 1866 0 1475 1494 1565 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_15_6) (fun _ => v0_5_14_6) (fun _ => v0_5_15_5) (fun _ => floor_zero _) (by decide)
theorem v0_5_16_5 : Floor4 α 0 5 16 5 1960 :=
  floor4_step 0 5 16 5 1960 0 1548 1565 1673 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_16_5) (fun _ => v0_5_15_5) (fun _ => v0_5_16_4) (fun _ => floor_zero _) (by decide)
theorem v0_5_17_4 : Floor4 α 0 5 17 4 2100 :=
  floor4_step 0 5 17 4 2100 0 1659 1673 1838 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_17_4) (fun _ => v0_5_16_4) (fun _ => v0_5_17_3) (fun _ => floor_zero _) (by decide)
theorem v0_5_18_3 : Floor4 α 0 5 18 3 2310 :=
  floor4_step 0 5 18 3 2310 0 1827 1838 2093 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_18_3) (fun _ => v0_5_17_3) (fun _ => v0_5_18_2) (fun _ => floor_zero _) (by decide)
theorem v0_5_19_2 : Floor4 α 0 5 19 2 2627 :=
  floor4_step 0 5 19 2 2627 0 2085 2093 2486 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_19_2) (fun _ => v0_5_18_2) (fun _ => v0_5_19_1) (fun _ => floor_zero _) (by decide)
theorem v0_5_20_1 : Floor4 α 0 5 20 1 3107 :=
  floor4_step 0 5 20 1 3107 0 2482 2486 3102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_20_1) (fun _ => v0_5_19_1) (fun _ => v0_5_20_0) (fun _ => floor_zero _) (by decide)
theorem v0_5_21_0 : Floor4 α 0 5 21 0 3841 :=
  floor4_step 0 5 21 0 3841 0 3102 3102 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_21_0) (fun _ => v0_5_20_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_6_0_20 : Floor4 α 0 6 0 20 3841 :=
  floor4_step 0 6 0 20 3841 0 3102 0 3102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_0_20) (fun _ => floor_zero _) (fun _ => v0_6_0_19) (fun _ => floor_zero _) (by decide)
theorem v0_6_1_19 : Floor4 α 0 6 1 19 3117 :=
  floor4_step 0 6 1 19 3117 0 2486 3102 2496 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_1_19) (fun _ => v0_6_0_19) (fun _ => v0_6_1_18) (fun _ => floor_zero _) (by decide)
theorem v0_6_2_18 : Floor4 α 0 6 2 18 2645 :=
  floor4_step 0 6 2 18 2645 0 2093 2496 2110 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_2_18) (fun _ => v0_6_1_18) (fun _ => v0_6_2_17) (fun _ => floor_zero _) (by decide)
theorem v0_6_3_17 : Floor4 α 0 6 3 17 2336 :=
  floor4_step 0 6 3 17 2336 0 1838 2110 1864 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_3_17) (fun _ => v0_6_2_17) (fun _ => v0_6_3_16) (fun _ => floor_zero _) (by decide)
theorem v0_6_4_16 : Floor4 α 0 6 4 16 2133 :=
  floor4_step 0 6 4 16 2133 0 1673 1864 1705 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_4_16) (fun _ => v0_6_3_16) (fun _ => v0_6_4_15) (fun _ => floor_zero _) (by decide)
theorem v0_6_5_15 : Floor4 α 0 6 5 15 1999 :=
  floor4_step 0 6 5 15 1999 0 1565 1705 1603 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_5_15) (fun _ => v0_6_4_15) (fun _ => v0_6_5_14) (fun _ => floor_zero _) (by decide)
theorem v0_6_6_14 : Floor4 α 0 6 6 14 1910 :=
  floor4_step 0 6 6 14 1910 0 1494 1603 1537 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_6_14) (fun _ => v0_6_5_14) (fun _ => v0_6_6_13) (fun _ => floor_zero _) (by decide)
theorem v0_6_7_13 : Floor4 α 0 6 7 13 1852 :=
  floor4_step 0 6 7 13 1852 0 1447 1537 1495 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_7_13) (fun _ => v0_6_6_13) (fun _ => v0_6_7_12) (fun _ => floor_zero _) (by decide)
theorem v0_6_8_12 : Floor4 α 0 6 8 12 1815 :=
  floor4_step 0 6 8 12 1815 0 1416 1495 1470 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_8_12) (fun _ => v0_6_7_12) (fun _ => v0_6_8_11) (fun _ => floor_zero _) (by decide)
theorem v0_6_9_11 : Floor4 α 0 6 9 11 1794 :=
  floor4_step 0 6 9 11 1794 0 1399 1470 1458 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_9_11) (fun _ => v0_6_8_11) (fun _ => v0_6_9_10) (fun _ => floor_zero _) (by decide)
theorem v0_6_10_10 : Floor4 α 0 6 10 10 1787 :=
  floor4_step 0 6 10 10 1787 0 1393 1458 1458 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_10_10) (fun _ => v0_6_9_10) (fun _ => v0_6_10_9) (fun _ => floor_zero _) (by decide)
theorem v0_6_11_9 : Floor4 α 0 6 11 9 1794 :=
  floor4_step 0 6 11 9 1794 0 1399 1458 1470 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_11_9) (fun _ => v0_6_10_9) (fun _ => v0_6_11_8) (fun _ => floor_zero _) (by decide)
theorem v0_6_12_8 : Floor4 α 0 6 12 8 1815 :=
  floor4_step 0 6 12 8 1815 0 1416 1470 1495 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_12_8) (fun _ => v0_6_11_8) (fun _ => v0_6_12_7) (fun _ => floor_zero _) (by decide)
theorem v0_6_13_7 : Floor4 α 0 6 13 7 1852 :=
  floor4_step 0 6 13 7 1852 0 1447 1495 1537 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_13_7) (fun _ => v0_6_12_7) (fun _ => v0_6_13_6) (fun _ => floor_zero _) (by decide)
theorem v0_6_14_6 : Floor4 α 0 6 14 6 1910 :=
  floor4_step 0 6 14 6 1910 0 1494 1537 1603 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_14_6) (fun _ => v0_6_13_6) (fun _ => v0_6_14_5) (fun _ => floor_zero _) (by decide)
theorem v0_6_15_5 : Floor4 α 0 6 15 5 1999 :=
  floor4_step 0 6 15 5 1999 0 1565 1603 1705 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_15_5) (fun _ => v0_6_14_5) (fun _ => v0_6_15_4) (fun _ => floor_zero _) (by decide)
theorem v0_6_16_4 : Floor4 α 0 6 16 4 2133 :=
  floor4_step 0 6 16 4 2133 0 1673 1705 1864 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_16_4) (fun _ => v0_6_15_4) (fun _ => v0_6_16_3) (fun _ => floor_zero _) (by decide)
theorem v0_6_17_3 : Floor4 α 0 6 17 3 2336 :=
  floor4_step 0 6 17 3 2336 0 1838 1864 2110 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_17_3) (fun _ => v0_6_16_3) (fun _ => v0_6_17_2) (fun _ => floor_zero _) (by decide)
theorem v0_6_18_2 : Floor4 α 0 6 18 2 2645 :=
  floor4_step 0 6 18 2 2645 0 2093 2110 2496 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_18_2) (fun _ => v0_6_17_2) (fun _ => v0_6_18_1) (fun _ => floor_zero _) (by decide)
theorem v0_6_19_1 : Floor4 α 0 6 19 1 3117 :=
  floor4_step 0 6 19 1 3117 0 2486 2496 3102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_19_1) (fun _ => v0_6_18_1) (fun _ => v0_6_19_0) (fun _ => floor_zero _) (by decide)
theorem v0_6_20_0 : Floor4 α 0 6 20 0 3841 :=
  floor4_step 0 6 20 0 3841 0 3102 3102 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_20_0) (fun _ => v0_6_19_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_7_0_19 : Floor4 α 0 7 0 19 3841 :=
  floor4_step 0 7 0 19 3841 0 3102 0 3102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_0_19) (fun _ => floor_zero _) (fun _ => v0_7_0_18) (fun _ => floor_zero _) (by decide)
theorem v0_7_1_18 : Floor4 α 0 7 1 18 3135 :=
  floor4_step 0 7 1 18 3135 0 2496 3102 2514 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_1_18) (fun _ => v0_7_0_18) (fun _ => v0_7_1_17) (fun _ => floor_zero _) (by decide)
theorem v0_7_2_17 : Floor4 α 0 7 2 17 2677 :=
  floor4_step 0 7 2 17 2677 0 2110 2514 2142 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_2_17) (fun _ => v0_7_1_17) (fun _ => v0_7_2_16) (fun _ => floor_zero _) (by decide)
theorem v0_7_3_16 : Floor4 α 0 7 3 16 2382 :=
  floor4_step 0 7 3 16 2382 0 1864 2142 1909 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_3_16) (fun _ => v0_7_2_16) (fun _ => v0_7_3_15) (fun _ => floor_zero _) (by decide)
theorem v0_7_4_15 : Floor4 α 0 7 4 15 2190 :=
  floor4_step 0 7 4 15 2190 0 1705 1909 1761 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_4_15) (fun _ => v0_7_3_15) (fun _ => v0_7_4_14) (fun _ => floor_zero _) (by decide)
theorem v0_7_5_14 : Floor4 α 0 7 5 14 2067 :=
  floor4_step 0 7 5 14 2067 0 1603 1761 1669 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_5_14) (fun _ => v0_7_4_14) (fun _ => v0_7_5_13) (fun _ => floor_zero _) (by decide)
theorem v0_7_6_13 : Floor4 α 0 7 6 13 1987 :=
  floor4_step 0 7 6 13 1987 0 1537 1669 1611 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_6_13) (fun _ => v0_7_5_13) (fun _ => v0_7_6_12) (fun _ => floor_zero _) (by decide)
theorem v0_7_7_12 : Floor4 α 0 7 7 12 1937 :=
  floor4_step 0 7 7 12 1937 0 1495 1611 1577 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_7_12) (fun _ => v0_7_6_12) (fun _ => v0_7_7_11) (fun _ => floor_zero _) (by decide)
theorem v0_7_8_11 : Floor4 α 0 7 8 11 1907 :=
  floor4_step 0 7 8 11 1907 0 1470 1577 1558 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_8_11) (fun _ => v0_7_7_11) (fun _ => v0_7_8_10) (fun _ => floor_zero _) (by decide)
theorem v0_7_9_10 : Floor4 α 0 7 9 10 1893 :=
  floor4_step 0 7 9 10 1893 0 1458 1558 1552 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_9_10) (fun _ => v0_7_8_10) (fun _ => v0_7_9_9) (fun _ => floor_zero _) (by decide)
theorem v0_7_10_9 : Floor4 α 0 7 10 9 1893 :=
  floor4_step 0 7 10 9 1893 0 1458 1552 1558 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_10_9) (fun _ => v0_7_9_9) (fun _ => v0_7_10_8) (fun _ => floor_zero _) (by decide)
theorem v0_7_11_8 : Floor4 α 0 7 11 8 1907 :=
  floor4_step 0 7 11 8 1907 0 1470 1558 1577 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_11_8) (fun _ => v0_7_10_8) (fun _ => v0_7_11_7) (fun _ => floor_zero _) (by decide)
theorem v0_7_12_7 : Floor4 α 0 7 12 7 1937 :=
  floor4_step 0 7 12 7 1937 0 1495 1577 1611 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_12_7) (fun _ => v0_7_11_7) (fun _ => v0_7_12_6) (fun _ => floor_zero _) (by decide)
theorem v0_7_13_6 : Floor4 α 0 7 13 6 1987 :=
  floor4_step 0 7 13 6 1987 0 1537 1611 1669 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_13_6) (fun _ => v0_7_12_6) (fun _ => v0_7_13_5) (fun _ => floor_zero _) (by decide)
theorem v0_7_14_5 : Floor4 α 0 7 14 5 2067 :=
  floor4_step 0 7 14 5 2067 0 1603 1669 1761 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_14_5) (fun _ => v0_7_13_5) (fun _ => v0_7_14_4) (fun _ => floor_zero _) (by decide)
theorem v0_7_15_4 : Floor4 α 0 7 15 4 2190 :=
  floor4_step 0 7 15 4 2190 0 1705 1761 1909 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_15_4) (fun _ => v0_7_14_4) (fun _ => v0_7_15_3) (fun _ => floor_zero _) (by decide)
theorem v0_7_16_3 : Floor4 α 0 7 16 3 2382 :=
  floor4_step 0 7 16 3 2382 0 1864 1909 2142 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_16_3) (fun _ => v0_7_15_3) (fun _ => v0_7_16_2) (fun _ => floor_zero _) (by decide)
theorem v0_7_17_2 : Floor4 α 0 7 17 2 2677 :=
  floor4_step 0 7 17 2 2677 0 2110 2142 2514 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_17_2) (fun _ => v0_7_16_2) (fun _ => v0_7_17_1) (fun _ => floor_zero _) (by decide)
theorem v0_7_18_1 : Floor4 α 0 7 18 1 3135 :=
  floor4_step 0 7 18 1 3135 0 2496 2514 3102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_18_1) (fun _ => v0_7_17_1) (fun _ => v0_7_18_0) (fun _ => floor_zero _) (by decide)
theorem v0_7_19_0 : Floor4 α 0 7 19 0 3841 :=
  floor4_step 0 7 19 0 3841 0 3102 3102 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_19_0) (fun _ => v0_7_18_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_8_0_18 : Floor4 α 0 8 0 18 3841 :=
  floor4_step 0 8 0 18 3841 0 3102 0 3102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_0_18) (fun _ => floor_zero _) (fun _ => v0_8_0_17) (fun _ => floor_zero _) (by decide)
theorem v0_8_1_17 : Floor4 α 0 8 1 17 3162 :=
  floor4_step 0 8 1 17 3162 0 2514 3102 2540 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_1_17) (fun _ => v0_8_0_17) (fun _ => v0_8_1_16) (fun _ => floor_zero _) (by decide)
theorem v0_8_2_16 : Floor4 α 0 8 2 16 2727 :=
  floor4_step 0 8 2 16 2727 0 2142 2540 2190 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_2_16) (fun _ => v0_8_1_16) (fun _ => v0_8_2_15) (fun _ => floor_zero _) (by decide)
theorem v0_8_3_15 : Floor4 α 0 8 3 15 2452 :=
  floor4_step 0 8 3 15 2452 0 1909 2190 1976 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_3_15) (fun _ => v0_8_2_15) (fun _ => v0_8_3_14) (fun _ => floor_zero _) (by decide)
theorem v0_8_4_14 : Floor4 α 0 8 4 14 2277 :=
  floor4_step 0 8 4 14 2277 0 1761 1976 1844 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_4_14) (fun _ => v0_8_3_14) (fun _ => v0_8_4_13) (fun _ => floor_zero _) (by decide)
theorem v0_8_5_13 : Floor4 α 0 8 5 13 2168 :=
  floor4_step 0 8 5 13 2168 0 1669 1844 1765 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_5_13) (fun _ => v0_8_4_13) (fun _ => v0_8_5_12) (fun _ => floor_zero _) (by decide)
theorem v0_8_6_12 : Floor4 α 0 8 6 12 2100 :=
  floor4_step 0 8 6 12 2100 0 1611 1765 1718 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_6_12) (fun _ => v0_8_5_12) (fun _ => v0_8_6_11) (fun _ => floor_zero _) (by decide)
theorem v0_8_7_11 : Floor4 α 0 8 7 11 2061 :=
  floor4_step 0 8 7 11 2061 0 1577 1718 1693 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_7_11) (fun _ => v0_8_6_11) (fun _ => v0_8_7_10) (fun _ => floor_zero _) (by decide)
theorem v0_8_8_10 : Floor4 α 0 8 8 10 2039 :=
  floor4_step 0 8 8 10 2039 0 1558 1693 1681 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_8_10) (fun _ => v0_8_7_10) (fun _ => v0_8_8_9) (fun _ => floor_zero _) (by decide)
theorem v0_8_9_9 : Floor4 α 0 8 9 9 2033 :=
  floor4_step 0 8 9 9 2033 0 1552 1681 1681 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_9_9) (fun _ => v0_8_8_9) (fun _ => v0_8_9_8) (fun _ => floor_zero _) (by decide)
theorem v0_8_10_8 : Floor4 α 0 8 10 8 2039 :=
  floor4_step 0 8 10 8 2039 0 1558 1681 1693 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_10_8) (fun _ => v0_8_9_8) (fun _ => v0_8_10_7) (fun _ => floor_zero _) (by decide)
theorem v0_8_11_7 : Floor4 α 0 8 11 7 2061 :=
  floor4_step 0 8 11 7 2061 0 1577 1693 1718 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_11_7) (fun _ => v0_8_10_7) (fun _ => v0_8_11_6) (fun _ => floor_zero _) (by decide)
theorem v0_8_12_6 : Floor4 α 0 8 12 6 2100 :=
  floor4_step 0 8 12 6 2100 0 1611 1718 1765 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_12_6) (fun _ => v0_8_11_6) (fun _ => v0_8_12_5) (fun _ => floor_zero _) (by decide)
theorem v0_8_13_5 : Floor4 α 0 8 13 5 2168 :=
  floor4_step 0 8 13 5 2168 0 1669 1765 1844 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_13_5) (fun _ => v0_8_12_5) (fun _ => v0_8_13_4) (fun _ => floor_zero _) (by decide)
theorem v0_8_14_4 : Floor4 α 0 8 14 4 2277 :=
  floor4_step 0 8 14 4 2277 0 1761 1844 1976 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_14_4) (fun _ => v0_8_13_4) (fun _ => v0_8_14_3) (fun _ => floor_zero _) (by decide)
theorem v0_8_15_3 : Floor4 α 0 8 15 3 2452 :=
  floor4_step 0 8 15 3 2452 0 1909 1976 2190 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_15_3) (fun _ => v0_8_14_3) (fun _ => v0_8_15_2) (fun _ => floor_zero _) (by decide)
theorem v0_8_16_2 : Floor4 α 0 8 16 2 2727 :=
  floor4_step 0 8 16 2 2727 0 2142 2190 2540 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_16_2) (fun _ => v0_8_15_2) (fun _ => v0_8_16_1) (fun _ => floor_zero _) (by decide)
theorem v0_8_17_1 : Floor4 α 0 8 17 1 3162 :=
  floor4_step 0 8 17 1 3162 0 2514 2540 3102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_17_1) (fun _ => v0_8_16_1) (fun _ => v0_8_17_0) (fun _ => floor_zero _) (by decide)
theorem v0_8_18_0 : Floor4 α 0 8 18 0 3841 :=
  floor4_step 0 8 18 0 3841 0 3102 3102 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_18_0) (fun _ => v0_8_17_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_2_0_22 : Floor4 α 1 2 0 22 3674 :=
  floor4_step 1 2 0 22 3674 0 2956 0 2956 3102 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_0_22) (fun _ => floor_zero _) (fun _ => v1_2_0_21) (fun _ => v0_3_0_22) (by decide)
theorem v1_2_1_21 : Floor4 α 1 2 1 21 2956 :=
  floor4_step 1 2 1 21 2956 0 2354 2956 2354 2481 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_1_21) (fun _ => v1_2_0_21) (fun _ => v1_2_1_20) (fun _ => v0_3_1_21) (by decide)
theorem v1_2_2_20 : Floor4 α 1 2 2 20 2486 :=
  floor4_step 1 2 2 20 2486 0 1968 2354 1969 2083 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_2_20) (fun _ => v1_2_1_20) (fun _ => v1_2_2_19) (fun _ => v0_3_2_20) (by decide)
theorem v1_2_3_19 : Floor4 α 1 2 3 19 2174 :=
  floor4_step 1 2 3 19 2174 0 1718 1969 1719 1824 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_3_19) (fun _ => v1_2_2_19) (fun _ => v1_2_3_18) (fun _ => v0_3_3_19) (by decide)
theorem v1_2_4_18 : Floor4 α 1 2 4 18 1968 :=
  floor4_step 1 2 4 18 1968 0 1556 1719 1557 1655 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_4_18) (fun _ => v1_2_3_18) (fun _ => v1_2_4_17) (fun _ => v0_3_4_18) (by decide)
theorem v1_2_5_17 : Floor4 α 1 2 5 17 1830 :=
  floor4_step 1 2 5 17 1830 0 1448 1557 1450 1543 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_5_17) (fun _ => v1_2_4_17) (fun _ => v1_2_5_16) (fun _ => v0_3_5_17) (by decide)
theorem v1_2_6_16 : Floor4 α 1 2 6 16 1735 :=
  floor4_step 1 2 6 16 1735 0 1375 1450 1377 1469 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_6_16) (fun _ => v1_2_5_16) (fun _ => v1_2_6_15) (fun _ => v0_3_6_16) (by decide)
theorem v1_2_7_15 : Floor4 α 1 2 7 15 1670 :=
  floor4_step 1 2 7 15 1670 0 1327 1377 1329 1418 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_7_15) (fun _ => v1_2_6_15) (fun _ => v1_2_7_14) (fun _ => v0_3_7_15) (by decide)
theorem v1_2_8_14 : Floor4 α 1 2 8 14 1626 :=
  floor4_step 1 2 8 14 1626 0 1294 1329 1297 1383 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_8_14) (fun _ => v1_2_7_14) (fun _ => v1_2_8_13) (fun _ => v0_3_8_14) (by decide)
theorem v1_2_9_13 : Floor4 α 1 2 9 13 1599 :=
  floor4_step 1 2 9 13 1599 0 1273 1297 1279 1361 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_9_13) (fun _ => v1_2_8_13) (fun _ => v1_2_9_12) (fun _ => v0_3_9_13) (by decide)
theorem v1_2_10_12 : Floor4 α 1 2 10 12 1583 :=
  floor4_step 1 2 10 12 1583 0 1261 1279 1269 1348 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_10_12) (fun _ => v1_2_9_12) (fun _ => v1_2_10_11) (fun _ => v0_3_10_12) (by decide)
theorem v1_2_11_11 : Floor4 α 1 2 11 11 1578 :=
  floor4_step 1 2 11 11 1578 0 1257 1269 1269 1343 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_11_11) (fun _ => v1_2_10_11) (fun _ => v1_2_11_10) (fun _ => v0_3_11_11) (by decide)
theorem v1_2_12_10 : Floor4 α 1 2 12 10 1583 :=
  floor4_step 1 2 12 10 1583 0 1261 1269 1279 1348 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_12_10) (fun _ => v1_2_11_10) (fun _ => v1_2_12_9) (fun _ => v0_3_12_10) (by decide)
theorem v1_2_13_9 : Floor4 α 1 2 13 9 1599 :=
  floor4_step 1 2 13 9 1599 0 1273 1279 1297 1361 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_13_9) (fun _ => v1_2_12_9) (fun _ => v1_2_13_8) (fun _ => v0_3_13_9) (by decide)
theorem v1_2_14_8 : Floor4 α 1 2 14 8 1626 :=
  floor4_step 1 2 14 8 1626 0 1294 1297 1329 1383 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_14_8) (fun _ => v1_2_13_8) (fun _ => v1_2_14_7) (fun _ => v0_3_14_8) (by decide)
theorem v1_2_15_7 : Floor4 α 1 2 15 7 1670 :=
  floor4_step 1 2 15 7 1670 0 1327 1329 1377 1418 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_15_7) (fun _ => v1_2_14_7) (fun _ => v1_2_15_6) (fun _ => v0_3_15_7) (by decide)
theorem v1_2_16_6 : Floor4 α 1 2 16 6 1735 :=
  floor4_step 1 2 16 6 1735 0 1375 1377 1450 1469 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_16_6) (fun _ => v1_2_15_6) (fun _ => v1_2_16_5) (fun _ => v0_3_16_6) (by decide)
theorem v1_2_17_5 : Floor4 α 1 2 17 5 1830 :=
  floor4_step 1 2 17 5 1830 0 1448 1450 1557 1543 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_17_5) (fun _ => v1_2_16_5) (fun _ => v1_2_17_4) (fun _ => v0_3_17_5) (by decide)
theorem v1_2_18_4 : Floor4 α 1 2 18 4 1968 :=
  floor4_step 1 2 18 4 1968 0 1556 1557 1719 1655 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_18_4) (fun _ => v1_2_17_4) (fun _ => v1_2_18_3) (fun _ => v0_3_18_4) (by decide)
theorem v1_2_19_3 : Floor4 α 1 2 19 3 2174 :=
  floor4_step 1 2 19 3 2174 0 1718 1719 1969 1824 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_19_3) (fun _ => v1_2_18_3) (fun _ => v1_2_19_2) (fun _ => v0_3_19_3) (by decide)
theorem v1_2_20_2 : Floor4 α 1 2 20 2 2486 :=
  floor4_step 1 2 20 2 2486 0 1968 1969 2354 2083 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_20_2) (fun _ => v1_2_19_2) (fun _ => v1_2_20_1) (fun _ => v0_3_20_2) (by decide)
theorem v1_2_21_1 : Floor4 α 1 2 21 1 2956 :=
  floor4_step 1 2 21 1 2956 0 2354 2354 2956 2481 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_21_1) (fun _ => v1_2_20_1) (fun _ => v1_2_21_0) (fun _ => v0_3_21_1) (by decide)
theorem v1_2_22_0 : Floor4 α 1 2 22 0 3674 :=
  floor4_step 1 2 22 0 3674 0 2956 2956 0 3102 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_22_0) (fun _ => v1_2_21_0) (fun _ => floor_zero _) (fun _ => v0_3_22_0) (by decide)
theorem v1_3_0_21 : Floor4 α 1 3 0 21 3674 :=
  floor4_step 1 3 0 21 3674 0 2956 0 2956 3102 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_0_21) (fun _ => floor_zero _) (fun _ => v1_3_0_20) (fun _ => v0_4_0_21) (by decide)
theorem v1_3_1_20 : Floor4 α 1 3 1 20 2958 :=
  floor4_step 1 3 1 20 2958 0 2354 2956 2356 2482 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_1_20) (fun _ => v1_3_0_20) (fun _ => v1_3_1_19) (fun _ => v0_4_1_20) (by decide)
theorem v1_3_2_19 : Floor4 α 1 3 2 19 2490 :=
  floor4_step 1 3 2 19 2490 0 1969 2356 1973 2085 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_2_19) (fun _ => v1_3_1_19) (fun _ => v1_3_2_18) (fun _ => v0_4_2_19) (by decide)
theorem v1_3_3_18 : Floor4 α 1 3 3 18 2181 :=
  floor4_step 1 3 3 18 2181 0 1719 1973 1726 1827 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_3_18) (fun _ => v1_3_2_18) (fun _ => v1_3_3_17) (fun _ => v0_4_3_18) (by decide)
theorem v1_3_4_17 : Floor4 α 1 3 4 17 1977 :=
  floor4_step 1 3 4 17 1977 0 1557 1726 1566 1659 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_4_17) (fun _ => v1_3_3_17) (fun _ => v1_3_4_16) (fun _ => v0_4_4_17) (by decide)
theorem v1_3_5_16 : Floor4 α 1 3 5 16 1841 :=
  floor4_step 1 3 5 16 1841 0 1450 1566 1461 1548 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_5_16) (fun _ => v1_3_4_16) (fun _ => v1_3_5_15) (fun _ => v0_4_5_16) (by decide)
theorem v1_3_6_15 : Floor4 α 1 3 6 15 1748 :=
  floor4_step 1 3 6 15 1748 0 1377 1461 1390 1475 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_6_15) (fun _ => v1_3_5_15) (fun _ => v1_3_6_14) (fun _ => v0_4_6_15) (by decide)
theorem v1_3_7_14 : Floor4 α 1 3 7 14 1686 :=
  floor4_step 1 3 7 14 1686 0 1329 1390 1345 1425 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_7_14) (fun _ => v1_3_6_14) (fun _ => v1_3_7_13) (fun _ => v0_4_7_14) (by decide)
theorem v1_3_8_13 : Floor4 α 1 3 8 13 1645 :=
  floor4_step 1 3 8 13 1645 0 1297 1345 1316 1391 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_8_13) (fun _ => v1_3_7_13) (fun _ => v1_3_8_12) (fun _ => v0_4_8_13) (by decide)
theorem v1_3_9_12 : Floor4 α 1 3 9 12 1621 :=
  floor4_step 1 3 9 12 1621 0 1279 1316 1300 1370 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_9_12) (fun _ => v1_3_8_12) (fun _ => v1_3_9_11) (fun _ => v0_4_9_12) (by decide)
theorem v1_3_10_11 : Floor4 α 1 3 10 11 1609 :=
  floor4_step 1 3 10 11 1609 0 1269 1300 1295 1360 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_10_11) (fun _ => v1_3_9_11) (fun _ => v1_3_10_10) (fun _ => v0_4_10_11) (by decide)
theorem v1_3_11_10 : Floor4 α 1 3 11 10 1609 :=
  floor4_step 1 3 11 10 1609 0 1269 1295 1300 1360 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_11_10) (fun _ => v1_3_10_10) (fun _ => v1_3_11_9) (fun _ => v0_4_11_10) (by decide)
theorem v1_3_12_9 : Floor4 α 1 3 12 9 1621 :=
  floor4_step 1 3 12 9 1621 0 1279 1300 1316 1370 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_12_9) (fun _ => v1_3_11_9) (fun _ => v1_3_12_8) (fun _ => v0_4_12_9) (by decide)
theorem v1_3_13_8 : Floor4 α 1 3 13 8 1645 :=
  floor4_step 1 3 13 8 1645 0 1297 1316 1345 1391 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_13_8) (fun _ => v1_3_12_8) (fun _ => v1_3_13_7) (fun _ => v0_4_13_8) (by decide)
theorem v1_3_14_7 : Floor4 α 1 3 14 7 1686 :=
  floor4_step 1 3 14 7 1686 0 1329 1345 1390 1425 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_14_7) (fun _ => v1_3_13_7) (fun _ => v1_3_14_6) (fun _ => v0_4_14_7) (by decide)
theorem v1_3_15_6 : Floor4 α 1 3 15 6 1748 :=
  floor4_step 1 3 15 6 1748 0 1377 1390 1461 1475 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_15_6) (fun _ => v1_3_14_6) (fun _ => v1_3_15_5) (fun _ => v0_4_15_6) (by decide)
theorem v1_3_16_5 : Floor4 α 1 3 16 5 1841 :=
  floor4_step 1 3 16 5 1841 0 1450 1461 1566 1548 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_16_5) (fun _ => v1_3_15_5) (fun _ => v1_3_16_4) (fun _ => v0_4_16_5) (by decide)
theorem v1_3_17_4 : Floor4 α 1 3 17 4 1977 :=
  floor4_step 1 3 17 4 1977 0 1557 1566 1726 1659 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_17_4) (fun _ => v1_3_16_4) (fun _ => v1_3_17_3) (fun _ => v0_4_17_4) (by decide)
theorem v1_3_18_3 : Floor4 α 1 3 18 3 2181 :=
  floor4_step 1 3 18 3 2181 0 1719 1726 1973 1827 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_18_3) (fun _ => v1_3_17_3) (fun _ => v1_3_18_2) (fun _ => v0_4_18_3) (by decide)
theorem v1_3_19_2 : Floor4 α 1 3 19 2 2490 :=
  floor4_step 1 3 19 2 2490 0 1969 1973 2356 2085 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_19_2) (fun _ => v1_3_18_2) (fun _ => v1_3_19_1) (fun _ => v0_4_19_2) (by decide)
theorem v1_3_20_1 : Floor4 α 1 3 20 1 2958 :=
  floor4_step 1 3 20 1 2958 0 2354 2356 2956 2482 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_20_1) (fun _ => v1_3_19_1) (fun _ => v1_3_20_0) (fun _ => v0_4_20_1) (by decide)
theorem v1_3_21_0 : Floor4 α 1 3 21 0 3674 :=
  floor4_step 1 3 21 0 3674 0 2956 2956 0 3102 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_21_0) (fun _ => v1_3_20_0) (fun _ => floor_zero _) (fun _ => v0_4_21_0) (by decide)
theorem v1_4_0_20 : Floor4 α 1 4 0 20 3674 :=
  floor4_step 1 4 0 20 3674 0 2956 0 2956 3102 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_0_20) (fun _ => floor_zero _) (fun _ => v1_4_0_19) (fun _ => v0_5_0_20) (by decide)
theorem v1_4_1_19 : Floor4 α 1 4 1 19 2965 :=
  floor4_step 1 4 1 19 2965 0 2356 2956 2363 2486 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_1_19) (fun _ => v1_4_0_19) (fun _ => v1_4_1_18) (fun _ => v0_5_1_19) (by decide)
theorem v1_4_2_18 : Floor4 α 1 4 2 18 2504 :=
  floor4_step 1 4 2 18 2504 0 1973 2363 1987 2093 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_2_18) (fun _ => v1_4_1_18) (fun _ => v1_4_2_17) (fun _ => v0_5_2_18) (by decide)
theorem v1_4_3_17 : Floor4 α 1 4 3 17 2202 :=
  floor4_step 1 4 3 17 2202 0 1726 1987 1746 1838 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_3_17) (fun _ => v1_4_2_17) (fun _ => v1_4_3_16) (fun _ => v0_5_3_17) (by decide)
theorem v1_4_4_16 : Floor4 α 1 4 4 16 2002 :=
  floor4_step 1 4 4 16 2002 0 1566 1746 1590 1673 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_4_16) (fun _ => v1_4_3_16) (fun _ => v1_4_4_15) (fun _ => v0_5_4_16) (by decide)
theorem v1_4_5_15 : Floor4 α 1 4 5 15 1871 :=
  floor4_step 1 4 5 15 1871 0 1461 1590 1490 1565 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_5_15) (fun _ => v1_4_4_15) (fun _ => v1_4_5_14) (fun _ => v0_5_5_15) (by decide)
theorem v1_4_6_14 : Floor4 α 1 4 6 14 1783 :=
  floor4_step 1 4 6 14 1783 0 1390 1490 1425 1494 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_6_14) (fun _ => v1_4_5_14) (fun _ => v1_4_6_13) (fun _ => v0_5_6_14) (by decide)
theorem v1_4_7_13 : Floor4 α 1 4 7 13 1726 :=
  floor4_step 1 4 7 13 1726 0 1345 1425 1384 1447 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_7_13) (fun _ => v1_4_6_13) (fun _ => v1_4_7_12) (fun _ => v0_5_7_13) (by decide)
theorem v1_4_8_12 : Floor4 α 1 4 8 12 1690 :=
  floor4_step 1 4 8 12 1690 0 1316 1384 1359 1416 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_8_12) (fun _ => v1_4_7_12) (fun _ => v1_4_8_11) (fun _ => v0_5_8_12) (by decide)
theorem v1_4_9_11 : Floor4 α 1 4 9 11 1670 :=
  floor4_step 1 4 9 11 1670 0 1300 1359 1348 1399 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_9_11) (fun _ => v1_4_8_11) (fun _ => v1_4_9_10) (fun _ => v0_5_9_11) (by decide)
theorem v1_4_10_10 : Floor4 α 1 4 10 10 1664 :=
  floor4_step 1 4 10 10 1664 0 1295 1348 1348 1393 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_10_10) (fun _ => v1_4_9_10) (fun _ => v1_4_10_9) (fun _ => v0_5_10_10) (by decide)
theorem v1_4_11_9 : Floor4 α 1 4 11 9 1670 :=
  floor4_step 1 4 11 9 1670 0 1300 1348 1359 1399 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_11_9) (fun _ => v1_4_10_9) (fun _ => v1_4_11_8) (fun _ => v0_5_11_9) (by decide)
theorem v1_4_12_8 : Floor4 α 1 4 12 8 1690 :=
  floor4_step 1 4 12 8 1690 0 1316 1359 1384 1416 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_12_8) (fun _ => v1_4_11_8) (fun _ => v1_4_12_7) (fun _ => v0_5_12_8) (by decide)
theorem v1_4_13_7 : Floor4 α 1 4 13 7 1726 :=
  floor4_step 1 4 13 7 1726 0 1345 1384 1425 1447 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_13_7) (fun _ => v1_4_12_7) (fun _ => v1_4_13_6) (fun _ => v0_5_13_7) (by decide)
theorem v1_4_14_6 : Floor4 α 1 4 14 6 1783 :=
  floor4_step 1 4 14 6 1783 0 1390 1425 1490 1494 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_14_6) (fun _ => v1_4_13_6) (fun _ => v1_4_14_5) (fun _ => v0_5_14_6) (by decide)
theorem v1_4_15_5 : Floor4 α 1 4 15 5 1871 :=
  floor4_step 1 4 15 5 1871 0 1461 1490 1590 1565 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_15_5) (fun _ => v1_4_14_5) (fun _ => v1_4_15_4) (fun _ => v0_5_15_5) (by decide)
theorem v1_4_16_4 : Floor4 α 1 4 16 4 2002 :=
  floor4_step 1 4 16 4 2002 0 1566 1590 1746 1673 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_16_4) (fun _ => v1_4_15_4) (fun _ => v1_4_16_3) (fun _ => v0_5_16_4) (by decide)
theorem v1_4_17_3 : Floor4 α 1 4 17 3 2202 :=
  floor4_step 1 4 17 3 2202 0 1726 1746 1987 1838 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_17_3) (fun _ => v1_4_16_3) (fun _ => v1_4_17_2) (fun _ => v0_5_17_3) (by decide)
theorem v1_4_18_2 : Floor4 α 1 4 18 2 2504 :=
  floor4_step 1 4 18 2 2504 0 1973 1987 2363 2093 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_18_2) (fun _ => v1_4_17_2) (fun _ => v1_4_18_1) (fun _ => v0_5_18_2) (by decide)
theorem v1_4_19_1 : Floor4 α 1 4 19 1 2965 :=
  floor4_step 1 4 19 1 2965 0 2356 2363 2956 2486 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_19_1) (fun _ => v1_4_18_1) (fun _ => v1_4_19_0) (fun _ => v0_5_19_1) (by decide)
theorem v1_4_20_0 : Floor4 α 1 4 20 0 3674 :=
  floor4_step 1 4 20 0 3674 0 2956 2956 0 3102 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_20_0) (fun _ => v1_4_19_0) (fun _ => floor_zero _) (fun _ => v0_5_20_0) (by decide)
theorem v1_5_0_19 : Floor4 α 1 5 0 19 3674 :=
  floor4_step 1 5 0 19 3674 0 2956 0 2956 3102 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_0_19) (fun _ => floor_zero _) (fun _ => v1_5_0_18) (fun _ => v0_6_0_19) (by decide)
theorem v1_5_1_18 : Floor4 α 1 5 1 18 2981 :=
  floor4_step 1 5 1 18 2981 0 2363 2956 2379 2496 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_1_18) (fun _ => v1_5_0_18) (fun _ => v1_5_1_17) (fun _ => v0_6_1_18) (by decide)
theorem v1_5_2_17 : Floor4 α 1 5 2 17 2532 :=
  floor4_step 1 5 2 17 2532 0 1987 2379 2015 2110 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_2_17) (fun _ => v1_5_1_17) (fun _ => v1_5_2_16) (fun _ => v0_6_2_17) (by decide)
theorem v1_5_3_16 : Floor4 α 1 5 3 16 2241 :=
  floor4_step 1 5 3 16 2241 0 1746 2015 1784 1864 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_3_16) (fun _ => v1_5_2_16) (fun _ => v1_5_3_15) (fun _ => v0_6_3_16) (by decide)
theorem v1_5_4_15 : Floor4 α 1 5 4 15 2051 :=
  floor4_step 1 5 4 15 2051 0 1590 1784 1637 1705 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_4_15) (fun _ => v1_5_3_15) (fun _ => v1_5_4_14) (fun _ => v0_6_4_15) (by decide)
theorem v1_5_5_14 : Floor4 α 1 5 5 14 1928 :=
  floor4_step 1 5 5 14 1928 0 1490 1637 1545 1603 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_5_14) (fun _ => v1_5_4_14) (fun _ => v1_5_5_13) (fun _ => v0_6_5_14) (by decide)
theorem v1_5_6_13 : Floor4 α 1 5 6 13 1849 :=
  floor4_step 1 5 6 13 1849 0 1425 1545 1488 1537 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_6_13) (fun _ => v1_5_5_13) (fun _ => v1_5_6_12) (fun _ => v0_6_6_13) (by decide)
theorem v1_5_7_12 : Floor4 α 1 5 7 12 1800 :=
  floor4_step 1 5 7 12 1800 0 1384 1488 1455 1495 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_7_12) (fun _ => v1_5_6_12) (fun _ => v1_5_7_11) (fun _ => v0_6_7_12) (by decide)
theorem v1_5_8_11 : Floor4 α 1 5 8 11 1771 :=
  floor4_step 1 5 8 11 1771 0 1359 1455 1436 1470 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_8_11) (fun _ => v1_5_7_11) (fun _ => v1_5_8_10) (fun _ => v0_6_8_11) (by decide)
theorem v1_5_9_10 : Floor4 α 1 5 9 10 1757 :=
  floor4_step 1 5 9 10 1757 0 1348 1436 1430 1458 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_9_10) (fun _ => v1_5_8_10) (fun _ => v1_5_9_9) (fun _ => v0_6_9_10) (by decide)
theorem v1_5_10_9 : Floor4 α 1 5 10 9 1757 :=
  floor4_step 1 5 10 9 1757 0 1348 1430 1436 1458 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_10_9) (fun _ => v1_5_9_9) (fun _ => v1_5_10_8) (fun _ => v0_6_10_9) (by decide)
theorem v1_5_11_8 : Floor4 α 1 5 11 8 1771 :=
  floor4_step 1 5 11 8 1771 0 1359 1436 1455 1470 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_11_8) (fun _ => v1_5_10_8) (fun _ => v1_5_11_7) (fun _ => v0_6_11_8) (by decide)
theorem v1_5_12_7 : Floor4 α 1 5 12 7 1800 :=
  floor4_step 1 5 12 7 1800 0 1384 1455 1488 1495 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_12_7) (fun _ => v1_5_11_7) (fun _ => v1_5_12_6) (fun _ => v0_6_12_7) (by decide)
theorem v1_5_13_6 : Floor4 α 1 5 13 6 1849 :=
  floor4_step 1 5 13 6 1849 0 1425 1488 1545 1537 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_13_6) (fun _ => v1_5_12_6) (fun _ => v1_5_13_5) (fun _ => v0_6_13_6) (by decide)
theorem v1_5_14_5 : Floor4 α 1 5 14 5 1928 :=
  floor4_step 1 5 14 5 1928 0 1490 1545 1637 1603 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_14_5) (fun _ => v1_5_13_5) (fun _ => v1_5_14_4) (fun _ => v0_6_14_5) (by decide)
theorem v1_5_15_4 : Floor4 α 1 5 15 4 2051 :=
  floor4_step 1 5 15 4 2051 0 1590 1637 1784 1705 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_15_4) (fun _ => v1_5_14_4) (fun _ => v1_5_15_3) (fun _ => v0_6_15_4) (by decide)
theorem v1_5_16_3 : Floor4 α 1 5 16 3 2241 :=
  floor4_step 1 5 16 3 2241 0 1746 1784 2015 1864 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_16_3) (fun _ => v1_5_15_3) (fun _ => v1_5_16_2) (fun _ => v0_6_16_3) (by decide)
theorem v1_5_17_2 : Floor4 α 1 5 17 2 2532 :=
  floor4_step 1 5 17 2 2532 0 1987 2015 2379 2110 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_17_2) (fun _ => v1_5_16_2) (fun _ => v1_5_17_1) (fun _ => v0_6_17_2) (by decide)
theorem v1_5_18_1 : Floor4 α 1 5 18 1 2981 :=
  floor4_step 1 5 18 1 2981 0 2363 2379 2956 2496 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_18_1) (fun _ => v1_5_17_1) (fun _ => v1_5_18_0) (fun _ => v0_6_18_1) (by decide)
theorem v1_5_19_0 : Floor4 α 1 5 19 0 3674 :=
  floor4_step 1 5 19 0 3674 0 2956 2956 0 3102 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_19_0) (fun _ => v1_5_18_0) (fun _ => floor_zero _) (fun _ => v0_6_19_0) (by decide)
theorem v1_6_0_18 : Floor4 α 1 6 0 18 3674 :=
  floor4_step 1 6 0 18 3674 0 2956 0 2956 3102 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_0_18) (fun _ => floor_zero _) (fun _ => v1_6_0_17) (fun _ => v0_7_0_18) (by decide)
theorem v1_6_1_17 : Floor4 α 1 6 1 17 3005 :=
  floor4_step 1 6 1 17 3005 0 2379 2956 2402 2514 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_1_17) (fun _ => v1_6_0_17) (fun _ => v1_6_1_16) (fun _ => v0_7_1_17) (by decide)
theorem v1_6_2_16 : Floor4 α 1 6 2 16 2576 :=
  floor4_step 1 6 2 16 2576 0 2015 2402 2057 2142 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_2_16) (fun _ => v1_6_1_16) (fun _ => v1_6_2_15) (fun _ => v0_7_2_16) (by decide)
theorem v1_6_3_15 : Floor4 α 1 6 3 15 2302 :=
  floor4_step 1 6 3 15 2302 0 1784 2057 1843 1909 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_3_15) (fun _ => v1_6_2_15) (fun _ => v1_6_3_14) (fun _ => v0_7_3_15) (by decide)
theorem v1_6_4_14 : Floor4 α 1 6 4 14 2128 :=
  floor4_step 1 6 4 14 2128 0 1637 1843 1711 1761 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_4_14) (fun _ => v1_6_3_14) (fun _ => v1_6_4_13) (fun _ => v0_7_4_14) (by decide)
theorem v1_6_5_13 : Floor4 α 1 6 5 13 2019 :=
  floor4_step 1 6 5 13 2019 0 1545 1711 1632 1669 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_5_13) (fun _ => v1_6_4_13) (fun _ => v1_6_5_12) (fun _ => v0_7_5_13) (by decide)
theorem v1_6_6_12 : Floor4 α 1 6 6 12 1952 :=
  floor4_step 1 6 6 12 1952 0 1488 1632 1586 1611 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_6_12) (fun _ => v1_6_5_12) (fun _ => v1_6_6_11) (fun _ => v0_7_6_12) (by decide)
theorem v1_6_7_11 : Floor4 α 1 6 7 11 1913 :=
  floor4_step 1 6 7 11 1913 0 1455 1586 1561 1577 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_7_11) (fun _ => v1_6_6_11) (fun _ => v1_6_7_10) (fun _ => v0_7_7_11) (by decide)
theorem v1_6_8_10 : Floor4 α 1 6 8 10 1891 :=
  floor4_step 1 6 8 10 1891 0 1436 1561 1549 1558 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_8_10) (fun _ => v1_6_7_10) (fun _ => v1_6_8_9) (fun _ => v0_7_8_10) (by decide)
theorem v1_6_9_9 : Floor4 α 1 6 9 9 1885 :=
  floor4_step 1 6 9 9 1885 0 1430 1549 1549 1552 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_9_9) (fun _ => v1_6_8_9) (fun _ => v1_6_9_8) (fun _ => v0_7_9_9) (by decide)
theorem v1_6_10_8 : Floor4 α 1 6 10 8 1891 :=
  floor4_step 1 6 10 8 1891 0 1436 1549 1561 1558 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_10_8) (fun _ => v1_6_9_8) (fun _ => v1_6_10_7) (fun _ => v0_7_10_8) (by decide)
theorem v1_6_11_7 : Floor4 α 1 6 11 7 1913 :=
  floor4_step 1 6 11 7 1913 0 1455 1561 1586 1577 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_11_7) (fun _ => v1_6_10_7) (fun _ => v1_6_11_6) (fun _ => v0_7_11_7) (by decide)
theorem v1_6_12_6 : Floor4 α 1 6 12 6 1952 :=
  floor4_step 1 6 12 6 1952 0 1488 1586 1632 1611 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_12_6) (fun _ => v1_6_11_6) (fun _ => v1_6_12_5) (fun _ => v0_7_12_6) (by decide)
theorem v1_6_13_5 : Floor4 α 1 6 13 5 2019 :=
  floor4_step 1 6 13 5 2019 0 1545 1632 1711 1669 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_13_5) (fun _ => v1_6_12_5) (fun _ => v1_6_13_4) (fun _ => v0_7_13_5) (by decide)
theorem v1_6_14_4 : Floor4 α 1 6 14 4 2128 :=
  floor4_step 1 6 14 4 2128 0 1637 1711 1843 1761 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_14_4) (fun _ => v1_6_13_4) (fun _ => v1_6_14_3) (fun _ => v0_7_14_4) (by decide)
theorem v1_6_15_3 : Floor4 α 1 6 15 3 2302 :=
  floor4_step 1 6 15 3 2302 0 1784 1843 2057 1909 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_15_3) (fun _ => v1_6_14_3) (fun _ => v1_6_15_2) (fun _ => v0_7_15_3) (by decide)
theorem v1_6_16_2 : Floor4 α 1 6 16 2 2576 :=
  floor4_step 1 6 16 2 2576 0 2015 2057 2402 2142 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_16_2) (fun _ => v1_6_15_2) (fun _ => v1_6_16_1) (fun _ => v0_7_16_2) (by decide)
theorem v1_6_17_1 : Floor4 α 1 6 17 1 3005 :=
  floor4_step 1 6 17 1 3005 0 2379 2402 2956 2514 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_17_1) (fun _ => v1_6_16_1) (fun _ => v1_6_17_0) (fun _ => v0_7_17_1) (by decide)
theorem v1_6_18_0 : Floor4 α 1 6 18 0 3674 :=
  floor4_step 1 6 18 0 3674 0 2956 2956 0 3102 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_18_0) (fun _ => v1_6_17_0) (fun _ => floor_zero _) (fun _ => v0_7_18_0) (by decide)
theorem v1_7_0_17 : Floor4 α 1 7 0 17 3674 :=
  floor4_step 1 7 0 17 3674 0 2956 0 2956 3102 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_0_17) (fun _ => floor_zero _) (fun _ => v1_7_0_16) (fun _ => v0_8_0_17) (by decide)
theorem v1_7_1_16 : Floor4 α 1 7 1 16 3038 :=
  floor4_step 1 7 1 16 3038 0 2402 2956 2434 2540 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_1_16) (fun _ => v1_7_0_16) (fun _ => v1_7_1_15) (fun _ => v0_8_1_16) (by decide)
theorem v1_7_2_15 : Floor4 α 1 7 2 15 2638 :=
  floor4_step 1 7 2 15 2638 0 2057 2434 2116 2190 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_2_15) (fun _ => v1_7_1_15) (fun _ => v1_7_2_14) (fun _ => v0_8_2_15) (by decide)
theorem v1_7_3_14 : Floor4 α 1 7 3 14 2389 :=
  floor4_step 1 7 3 14 2389 0 1843 2116 1925 1976 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_3_14) (fun _ => v1_7_2_14) (fun _ => v1_7_3_13) (fun _ => v0_8_3_14) (by decide)
theorem v1_7_4_13 : Floor4 α 1 7 4 13 2235 :=
  floor4_step 1 7 4 13 2235 0 1711 1925 1813 1844 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_4_13) (fun _ => v1_7_3_13) (fun _ => v1_7_4_12) (fun _ => v0_8_4_13) (by decide)
theorem v1_7_5_12 : Floor4 α 1 7 5 12 2144 :=
  floor4_step 1 7 5 12 2144 0 1632 1813 1750 1765 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_5_12) (fun _ => v1_7_4_12) (fun _ => v1_7_5_11) (fun _ => v0_8_5_12) (by decide)
theorem v1_7_6_11 : Floor4 α 1 7 6 11 2092 :=
  floor4_step 1 7 6 11 2092 0 1586 1750 1716 1718 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_6_11) (fun _ => v1_7_5_11) (fun _ => v1_7_6_10) (fun _ => v0_8_6_11) (by decide)
theorem v1_7_7_10 : Floor4 α 1 7 7 10 2064 :=
  floor4_step 1 7 7 10 2064 0 1561 1716 1700 1693 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_7_10) (fun _ => v1_7_6_10) (fun _ => v1_7_7_9) (fun _ => v0_8_7_10) (by decide)
theorem v1_7_8_9 : Floor4 α 1 7 8 9 2051 :=
  floor4_step 1 7 8 9 2051 0 1549 1700 1695 1681 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_8_9) (fun _ => v1_7_7_9) (fun _ => v1_7_8_8) (fun _ => v0_8_8_9) (by decide)
theorem v1_7_9_8 : Floor4 α 1 7 9 8 2051 :=
  floor4_step 1 7 9 8 2051 0 1549 1695 1700 1681 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_9_8) (fun _ => v1_7_8_8) (fun _ => v1_7_9_7) (fun _ => v0_8_9_8) (by decide)
theorem v1_7_10_7 : Floor4 α 1 7 10 7 2064 :=
  floor4_step 1 7 10 7 2064 0 1561 1700 1716 1693 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_10_7) (fun _ => v1_7_9_7) (fun _ => v1_7_10_6) (fun _ => v0_8_10_7) (by decide)
theorem v1_7_11_6 : Floor4 α 1 7 11 6 2092 :=
  floor4_step 1 7 11 6 2092 0 1586 1716 1750 1718 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_11_6) (fun _ => v1_7_10_6) (fun _ => v1_7_11_5) (fun _ => v0_8_11_6) (by decide)
theorem v1_7_12_5 : Floor4 α 1 7 12 5 2144 :=
  floor4_step 1 7 12 5 2144 0 1632 1750 1813 1765 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_12_5) (fun _ => v1_7_11_5) (fun _ => v1_7_12_4) (fun _ => v0_8_12_5) (by decide)
theorem v1_7_13_4 : Floor4 α 1 7 13 4 2235 :=
  floor4_step 1 7 13 4 2235 0 1711 1813 1925 1844 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_13_4) (fun _ => v1_7_12_4) (fun _ => v1_7_13_3) (fun _ => v0_8_13_4) (by decide)
theorem v1_7_14_3 : Floor4 α 1 7 14 3 2389 :=
  floor4_step 1 7 14 3 2389 0 1843 1925 2116 1976 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_14_3) (fun _ => v1_7_13_3) (fun _ => v1_7_14_2) (fun _ => v0_8_14_3) (by decide)
theorem v1_7_15_2 : Floor4 α 1 7 15 2 2638 :=
  floor4_step 1 7 15 2 2638 0 2057 2116 2434 2190 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_15_2) (fun _ => v1_7_14_2) (fun _ => v1_7_15_1) (fun _ => v0_8_15_2) (by decide)
theorem v1_7_16_1 : Floor4 α 1 7 16 1 3038 :=
  floor4_step 1 7 16 1 3038 0 2402 2434 2956 2540 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_16_1) (fun _ => v1_7_15_1) (fun _ => v1_7_16_0) (fun _ => v0_8_16_1) (by decide)
theorem v1_7_17_0 : Floor4 α 1 7 17 0 3674 :=
  floor4_step 1 7 17 0 3674 0 2956 2956 0 3102 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_17_0) (fun _ => v1_7_16_0) (fun _ => floor_zero _) (fun _ => v0_8_17_0) (by decide)
theorem v1_8_0_16 : Floor4 α 1 8 0 16 3674 :=
  floor4_step 1 8 0 16 3674 0 2956 0 2956 3102 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_0_16) (fun _ => floor_zero _) (fun _ => v1_8_0_15) (fun _ => v0_9_0_16) (by decide)
theorem v1_8_1_15 : Floor4 α 1 8 1 15 3080 :=
  floor4_step 1 8 1 15 3080 0 2434 2956 2473 2574 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_1_15) (fun _ => v1_8_0_15) (fun _ => v1_8_1_14) (fun _ => v0_9_1_15) (by decide)
theorem v1_8_2_14 : Floor4 α 1 8 2 14 2717 :=
  floor4_step 1 8 2 14 2717 0 2116 2473 2190 2254 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_2_14) (fun _ => v1_8_1_14) (fun _ => v1_8_2_13) (fun _ => v0_9_2_14) (by decide)
theorem v1_8_3_13 : Floor4 α 1 8 3 13 2498 :=
  floor4_step 1 8 3 13 2498 0 1925 2190 2027 2064 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_3_13) (fun _ => v1_8_2_13) (fun _ => v1_8_3_12) (fun _ => v0_9_3_13) (by decide)
theorem v1_8_4_12 : Floor4 α 1 8 4 12 2371 :=
  floor4_step 1 8 4 12 2371 0 1813 2027 1938 1953 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_4_12) (fun _ => v1_8_3_12) (fun _ => v1_8_4_11) (fun _ => v0_9_4_12) (by decide)
theorem v1_8_5_11 : Floor4 α 1 8 5 11 2301 :=
  floor4_step 1 8 5 11 2301 0 1750 1938 1894 1889 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_5_11) (fun _ => v1_8_4_11) (fun _ => v1_8_5_10) (fun _ => v0_9_5_11) (by decide)
theorem v1_8_6_10 : Floor4 α 1 8 6 10 2264 :=
  floor4_step 1 8 6 10 2264 0 1716 1894 1874 1856 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_6_10) (fun _ => v1_8_5_10) (fun _ => v1_8_6_9) (fun _ => v0_9_6_10) (by decide)
theorem v1_8_7_9 : Floor4 α 1 8 7 9 2248 :=
  floor4_step 1 8 7 9 2248 0 1700 1874 1866 1840 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_7_9) (fun _ => v1_8_6_9) (fun _ => v1_8_7_8) (fun _ => v0_9_7_9) (by decide)
theorem v1_8_8_8 : Floor4 α 1 8 8 8 2243 :=
  floor4_step 1 8 8 8 2243 0 1695 1866 1866 1835 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_8_8) (fun _ => v1_8_7_8) (fun _ => v1_8_8_7) (fun _ => v0_9_8_8) (by decide)
theorem v1_8_9_7 : Floor4 α 1 8 9 7 2248 :=
  floor4_step 1 8 9 7 2248 0 1700 1866 1874 1840 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_9_7) (fun _ => v1_8_8_7) (fun _ => v1_8_9_6) (fun _ => v0_9_9_7) (by decide)
theorem v1_8_10_6 : Floor4 α 1 8 10 6 2264 :=
  floor4_step 1 8 10 6 2264 0 1716 1874 1894 1856 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_10_6) (fun _ => v1_8_9_6) (fun _ => v1_8_10_5) (fun _ => v0_9_10_6) (by decide)
theorem v1_8_11_5 : Floor4 α 1 8 11 5 2301 :=
  floor4_step 1 8 11 5 2301 0 1750 1894 1938 1889 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_11_5) (fun _ => v1_8_10_5) (fun _ => v1_8_11_4) (fun _ => v0_9_11_5) (by decide)
theorem v1_8_12_4 : Floor4 α 1 8 12 4 2371 :=
  floor4_step 1 8 12 4 2371 0 1813 1938 2027 1953 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_12_4) (fun _ => v1_8_11_4) (fun _ => v1_8_12_3) (fun _ => v0_9_12_4) (by decide)
theorem v1_8_13_3 : Floor4 α 1 8 13 3 2498 :=
  floor4_step 1 8 13 3 2498 0 1925 2027 2190 2064 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_13_3) (fun _ => v1_8_12_3) (fun _ => v1_8_13_2) (fun _ => v0_9_13_3) (by decide)
theorem v1_8_14_2 : Floor4 α 1 8 14 2 2717 :=
  floor4_step 1 8 14 2 2717 0 2116 2190 2473 2254 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_14_2) (fun _ => v1_8_13_2) (fun _ => v1_8_14_1) (fun _ => v0_9_14_2) (by decide)
theorem v1_8_15_1 : Floor4 α 1 8 15 1 3080 :=
  floor4_step 1 8 15 1 3080 0 2434 2473 2956 2574 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_15_1) (fun _ => v1_8_14_1) (fun _ => v1_8_15_0) (fun _ => v0_9_15_1) (by decide)
theorem v1_8_16_0 : Floor4 α 1 8 16 0 3674 :=
  floor4_step 1 8 16 0 3674 0 2956 2956 0 3102 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_16_0) (fun _ => v1_8_15_0) (fun _ => floor_zero _) (fun _ => v0_9_16_0) (by decide)
theorem v2_2_0_20 : Floor4 α 2 2 0 20 3514 :=
  floor4_step 2 2 0 20 3514 0 2816 0 2816 2956 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_0_20) (fun _ => floor_zero _) (fun _ => v2_2_0_19) (fun _ => v1_3_0_20) (by decide)
theorem v2_2_1_19 : Floor4 α 2 2 1 19 2819 :=
  floor4_step 2 2 1 19 2819 0 2233 2816 2236 2356 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_1_19) (fun _ => v2_2_0_19) (fun _ => v2_2_1_18) (fun _ => v1_3_1_19) (by decide)
theorem v2_2_2_18 : Floor4 α 2 2 2 18 2367 :=
  floor4_step 2 2 2 18 2367 0 1859 2236 1867 1973 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_2_18) (fun _ => v2_2_1_18) (fun _ => v2_2_2_17) (fun _ => v1_3_2_18) (by decide)
theorem v2_2_3_17 : Floor4 α 2 2 3 17 2071 :=
  floor4_step 2 2 3 17 2071 0 1619 1867 1632 1726 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_3_17) (fun _ => v2_2_2_17) (fun _ => v2_2_3_16) (fun _ => v1_3_3_17) (by decide)
theorem v2_2_4_16 : Floor4 α 2 2 4 16 1876 :=
  floor4_step 2 2 4 16 1876 0 1462 1632 1479 1566 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_4_16) (fun _ => v2_2_3_16) (fun _ => v2_2_4_15) (fun _ => v1_3_4_16) (by decide)
theorem v2_2_5_15 : Floor4 α 2 2 5 15 1746 :=
  floor4_step 2 2 5 15 1746 0 1359 1479 1380 1461 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_5_15) (fun _ => v2_2_4_15) (fun _ => v2_2_5_14) (fun _ => v1_3_5_15) (by decide)
theorem v2_2_6_14 : Floor4 α 2 2 6 14 1660 :=
  floor4_step 2 2 6 14 1660 0 1291 1380 1317 1390 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_6_14) (fun _ => v2_2_5_14) (fun _ => v2_2_6_13) (fun _ => v1_3_6_14) (by decide)
theorem v2_2_7_13 : Floor4 α 2 2 7 13 1606 :=
  floor4_step 2 2 7 13 1606 0 1247 1317 1278 1345 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_7_13) (fun _ => v2_2_6_13) (fun _ => v2_2_7_12) (fun _ => v1_3_7_13) (by decide)
theorem v2_2_8_12 : Floor4 α 2 2 8 12 1571 :=
  floor4_step 2 2 8 12 1571 0 1220 1278 1254 1316 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_8_12) (fun _ => v2_2_7_12) (fun _ => v2_2_8_11) (fun _ => v1_3_8_12) (by decide)
theorem v2_2_9_11 : Floor4 α 2 2 9 11 1551 :=
  floor4_step 2 2 9 11 1551 0 1205 1254 1243 1300 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_9_11) (fun _ => v2_2_8_11) (fun _ => v2_2_9_10) (fun _ => v1_3_9_11) (by decide)
theorem v2_2_10_10 : Floor4 α 2 2 10 10 1545 :=
  floor4_step 2 2 10 10 1545 0 1200 1243 1243 1295 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_10_10) (fun _ => v2_2_9_10) (fun _ => v2_2_10_9) (fun _ => v1_3_10_10) (by decide)
theorem v2_2_11_9 : Floor4 α 2 2 11 9 1551 :=
  floor4_step 2 2 11 9 1551 0 1205 1243 1254 1300 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_11_9) (fun _ => v2_2_10_9) (fun _ => v2_2_11_8) (fun _ => v1_3_11_9) (by decide)
theorem v2_2_12_8 : Floor4 α 2 2 12 8 1571 :=
  floor4_step 2 2 12 8 1571 0 1220 1254 1278 1316 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_12_8) (fun _ => v2_2_11_8) (fun _ => v2_2_12_7) (fun _ => v1_3_12_8) (by decide)
theorem v2_2_13_7 : Floor4 α 2 2 13 7 1606 :=
  floor4_step 2 2 13 7 1606 0 1247 1278 1317 1345 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_13_7) (fun _ => v2_2_12_7) (fun _ => v2_2_13_6) (fun _ => v1_3_13_7) (by decide)
theorem v2_2_14_6 : Floor4 α 2 2 14 6 1660 :=
  floor4_step 2 2 14 6 1660 0 1291 1317 1380 1390 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_14_6) (fun _ => v2_2_13_6) (fun _ => v2_2_14_5) (fun _ => v1_3_14_6) (by decide)
theorem v2_2_15_5 : Floor4 α 2 2 15 5 1746 :=
  floor4_step 2 2 15 5 1746 0 1359 1380 1479 1461 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_15_5) (fun _ => v2_2_14_5) (fun _ => v2_2_15_4) (fun _ => v1_3_15_5) (by decide)
theorem v2_2_16_4 : Floor4 α 2 2 16 4 1876 :=
  floor4_step 2 2 16 4 1876 0 1462 1479 1632 1566 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_16_4) (fun _ => v2_2_15_4) (fun _ => v2_2_16_3) (fun _ => v1_3_16_4) (by decide)
theorem v2_2_17_3 : Floor4 α 2 2 17 3 2071 :=
  floor4_step 2 2 17 3 2071 0 1619 1632 1867 1726 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_17_3) (fun _ => v2_2_16_3) (fun _ => v2_2_17_2) (fun _ => v1_3_17_3) (by decide)
theorem v2_2_18_2 : Floor4 α 2 2 18 2 2367 :=
  floor4_step 2 2 18 2 2367 0 1859 1867 2236 1973 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_18_2) (fun _ => v2_2_17_2) (fun _ => v2_2_18_1) (fun _ => v1_3_18_2) (by decide)
theorem v2_2_19_1 : Floor4 α 2 2 19 1 2819 :=
  floor4_step 2 2 19 1 2819 0 2233 2236 2816 2356 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_19_1) (fun _ => v2_2_18_1) (fun _ => v2_2_19_0) (fun _ => v1_3_19_1) (by decide)
theorem v2_2_20_0 : Floor4 α 2 2 20 0 3514 :=
  floor4_step 2 2 20 0 3514 0 2816 2816 0 2956 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_20_0) (fun _ => v2_2_19_0) (fun _ => floor_zero _) (fun _ => v1_3_20_0) (by decide)
theorem v2_3_0_19 : Floor4 α 2 3 0 19 3514 :=
  floor4_step 2 3 0 19 3514 0 2816 0 2816 2956 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_0_19) (fun _ => floor_zero _) (fun _ => v2_3_0_18) (fun _ => v1_4_0_19) (by decide)
theorem v2_3_1_18 : Floor4 α 2 3 1 18 2830 :=
  floor4_step 2 3 1 18 2830 0 2236 2816 2247 2363 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_1_18) (fun _ => v2_3_0_18) (fun _ => v2_3_1_17) (fun _ => v1_4_1_18) (by decide)
theorem v2_3_2_17 : Floor4 α 2 3 2 17 2389 :=
  floor4_step 2 3 2 17 2389 0 1867 2247 1889 1987 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_2_17) (fun _ => v2_3_1_17) (fun _ => v2_3_2_16) (fun _ => v1_4_2_17) (by decide)
theorem v2_3_3_16 : Floor4 α 2 3 3 16 2102 :=
  floor4_step 2 3 3 16 2102 0 1632 1889 1662 1746 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_3_16) (fun _ => v2_3_2_16) (fun _ => v2_3_3_15) (fun _ => v1_4_3_16) (by decide)
theorem v2_3_4_15 : Floor4 α 2 3 4 15 1915 :=
  floor4_step 2 3 4 15 1915 0 1479 1662 1517 1590 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_4_15) (fun _ => v2_3_3_15) (fun _ => v2_3_4_14) (fun _ => v1_4_4_15) (by decide)
theorem v2_3_5_14 : Floor4 α 2 3 5 14 1794 :=
  floor4_step 2 3 5 14 1794 0 1380 1517 1427 1490 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_5_14) (fun _ => v2_3_4_14) (fun _ => v2_3_5_13) (fun _ => v1_4_5_14) (by decide)
theorem v2_3_6_13 : Floor4 α 2 3 6 13 1716 :=
  floor4_step 2 3 6 13 1716 0 1317 1427 1371 1425 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_6_13) (fun _ => v2_3_5_13) (fun _ => v2_3_6_12) (fun _ => v1_4_6_13) (by decide)
theorem v2_3_7_12 : Floor4 α 2 3 7 12 1668 :=
  floor4_step 2 3 7 12 1668 0 1278 1371 1337 1384 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_7_12) (fun _ => v2_3_6_12) (fun _ => v2_3_7_11) (fun _ => v1_4_7_12) (by decide)
theorem v2_3_8_11 : Floor4 α 2 3 8 11 1639 :=
  floor4_step 2 3 8 11 1639 0 1254 1337 1319 1359 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_8_11) (fun _ => v2_3_7_11) (fun _ => v2_3_8_10) (fun _ => v1_4_8_11) (by decide)
theorem v2_3_9_10 : Floor4 α 2 3 9 10 1625 :=
  floor4_step 2 3 9 10 1625 0 1243 1319 1313 1348 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_9_10) (fun _ => v2_3_8_10) (fun _ => v2_3_9_9) (fun _ => v1_4_9_10) (by decide)
theorem v2_3_10_9 : Floor4 α 2 3 10 9 1625 :=
  floor4_step 2 3 10 9 1625 0 1243 1313 1319 1348 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_10_9) (fun _ => v2_3_9_9) (fun _ => v2_3_10_8) (fun _ => v1_4_10_9) (by decide)
theorem v2_3_11_8 : Floor4 α 2 3 11 8 1639 :=
  floor4_step 2 3 11 8 1639 0 1254 1319 1337 1359 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_11_8) (fun _ => v2_3_10_8) (fun _ => v2_3_11_7) (fun _ => v1_4_11_8) (by decide)
theorem v2_3_12_7 : Floor4 α 2 3 12 7 1668 :=
  floor4_step 2 3 12 7 1668 0 1278 1337 1371 1384 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_12_7) (fun _ => v2_3_11_7) (fun _ => v2_3_12_6) (fun _ => v1_4_12_7) (by decide)
theorem v2_3_13_6 : Floor4 α 2 3 13 6 1716 :=
  floor4_step 2 3 13 6 1716 0 1317 1371 1427 1425 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_13_6) (fun _ => v2_3_12_6) (fun _ => v2_3_13_5) (fun _ => v1_4_13_6) (by decide)
theorem v2_3_14_5 : Floor4 α 2 3 14 5 1794 :=
  floor4_step 2 3 14 5 1794 0 1380 1427 1517 1490 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_14_5) (fun _ => v2_3_13_5) (fun _ => v2_3_14_4) (fun _ => v1_4_14_5) (by decide)
theorem v2_3_15_4 : Floor4 α 2 3 15 4 1915 :=
  floor4_step 2 3 15 4 1915 0 1479 1517 1662 1590 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_15_4) (fun _ => v2_3_14_4) (fun _ => v2_3_15_3) (fun _ => v1_4_15_4) (by decide)
theorem v2_3_16_3 : Floor4 α 2 3 16 3 2102 :=
  floor4_step 2 3 16 3 2102 0 1632 1662 1889 1746 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_16_3) (fun _ => v2_3_15_3) (fun _ => v2_3_16_2) (fun _ => v1_4_16_3) (by decide)
theorem v2_3_17_2 : Floor4 α 2 3 17 2 2389 :=
  floor4_step 2 3 17 2 2389 0 1867 1889 2247 1987 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_17_2) (fun _ => v2_3_16_2) (fun _ => v2_3_17_1) (fun _ => v1_4_17_2) (by decide)
theorem v2_3_18_1 : Floor4 α 2 3 18 1 2830 :=
  floor4_step 2 3 18 1 2830 0 2236 2247 2816 2363 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_18_1) (fun _ => v2_3_17_1) (fun _ => v2_3_18_0) (fun _ => v1_4_18_1) (by decide)
theorem v2_3_19_0 : Floor4 α 2 3 19 0 3514 :=
  floor4_step 2 3 19 0 3514 0 2816 2816 0 2956 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_19_0) (fun _ => v2_3_18_0) (fun _ => floor_zero _) (fun _ => v1_4_19_0) (by decide)
theorem v2_4_0_18 : Floor4 α 2 4 0 18 3514 :=
  floor4_step 2 4 0 18 3514 0 2816 0 2816 2956 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_0_18) (fun _ => floor_zero _) (fun _ => v2_4_0_17) (fun _ => v1_5_0_18) (by decide)
theorem v2_4_1_17 : Floor4 α 2 4 1 17 2853 :=
  floor4_step 2 4 1 17 2853 0 2247 2816 2269 2379 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_1_17) (fun _ => v2_4_0_17) (fun _ => v2_4_1_16) (fun _ => v1_5_1_17) (by decide)
theorem v2_4_2_16 : Floor4 α 2 4 2 16 2428 :=
  floor4_step 2 4 2 16 2428 0 1889 2269 1927 2015 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_2_16) (fun _ => v2_4_1_16) (fun _ => v2_4_2_15) (fun _ => v1_5_2_16) (by decide)
theorem v2_4_3_15 : Floor4 α 2 4 3 15 2156 :=
  floor4_step 2 4 3 15 2156 0 1662 1927 1714 1784 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_3_15) (fun _ => v2_4_2_15) (fun _ => v2_4_3_14) (fun _ => v1_5_3_15) (by decide)
theorem v2_4_4_14 : Floor4 α 2 4 4 14 1983 :=
  floor4_step 2 4 4 14 1983 0 1517 1714 1583 1637 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_4_14) (fun _ => v2_4_3_14) (fun _ => v2_4_4_13) (fun _ => v1_5_4_14) (by decide)
theorem v2_4_5_13 : Floor4 α 2 4 5 13 1875 :=
  floor4_step 2 4 5 13 1875 0 1427 1583 1504 1545 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_5_13) (fun _ => v2_4_4_13) (fun _ => v2_4_5_12) (fun _ => v1_5_5_13) (by decide)
theorem v2_4_6_12 : Floor4 α 2 4 6 12 1807 :=
  floor4_step 2 4 6 12 1807 0 1371 1504 1457 1488 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_6_12) (fun _ => v2_4_5_12) (fun _ => v2_4_6_11) (fun _ => v1_5_6_12) (by decide)
theorem v2_4_7_11 : Floor4 α 2 4 7 11 1768 :=
  floor4_step 2 4 7 11 1768 0 1337 1457 1432 1455 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_7_11) (fun _ => v2_4_6_11) (fun _ => v2_4_7_10) (fun _ => v1_5_7_11) (by decide)
theorem v2_4_8_10 : Floor4 α 2 4 8 10 1747 :=
  floor4_step 2 4 8 10 1747 0 1319 1432 1421 1436 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_8_10) (fun _ => v2_4_7_10) (fun _ => v2_4_8_9) (fun _ => v1_5_8_10) (by decide)
theorem v2_4_9_9 : Floor4 α 2 4 9 9 1741 :=
  floor4_step 2 4 9 9 1741 0 1313 1421 1421 1430 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_9_9) (fun _ => v2_4_8_9) (fun _ => v2_4_9_8) (fun _ => v1_5_9_9) (by decide)
theorem v2_4_10_8 : Floor4 α 2 4 10 8 1747 :=
  floor4_step 2 4 10 8 1747 0 1319 1421 1432 1436 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_10_8) (fun _ => v2_4_9_8) (fun _ => v2_4_10_7) (fun _ => v1_5_10_8) (by decide)
theorem v2_4_11_7 : Floor4 α 2 4 11 7 1768 :=
  floor4_step 2 4 11 7 1768 0 1337 1432 1457 1455 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_11_7) (fun _ => v2_4_10_7) (fun _ => v2_4_11_6) (fun _ => v1_5_11_7) (by decide)
theorem v2_4_12_6 : Floor4 α 2 4 12 6 1807 :=
  floor4_step 2 4 12 6 1807 0 1371 1457 1504 1488 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_12_6) (fun _ => v2_4_11_6) (fun _ => v2_4_12_5) (fun _ => v1_5_12_6) (by decide)
theorem v2_4_13_5 : Floor4 α 2 4 13 5 1875 :=
  floor4_step 2 4 13 5 1875 0 1427 1504 1583 1545 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_13_5) (fun _ => v2_4_12_5) (fun _ => v2_4_13_4) (fun _ => v1_5_13_5) (by decide)
theorem v2_4_14_4 : Floor4 α 2 4 14 4 1983 :=
  floor4_step 2 4 14 4 1983 0 1517 1583 1714 1637 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_14_4) (fun _ => v2_4_13_4) (fun _ => v2_4_14_3) (fun _ => v1_5_14_4) (by decide)
theorem v2_4_15_3 : Floor4 α 2 4 15 3 2156 :=
  floor4_step 2 4 15 3 2156 0 1662 1714 1927 1784 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_15_3) (fun _ => v2_4_14_3) (fun _ => v2_4_15_2) (fun _ => v1_5_15_3) (by decide)
theorem v2_4_16_2 : Floor4 α 2 4 16 2 2428 :=
  floor4_step 2 4 16 2 2428 0 1889 1927 2269 2015 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_16_2) (fun _ => v2_4_15_2) (fun _ => v2_4_16_1) (fun _ => v1_5_16_2) (by decide)
theorem v2_4_17_1 : Floor4 α 2 4 17 1 2853 :=
  floor4_step 2 4 17 1 2853 0 2247 2269 2816 2379 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_17_1) (fun _ => v2_4_16_1) (fun _ => v2_4_17_0) (fun _ => v1_5_17_1) (by decide)
theorem v2_4_18_0 : Floor4 α 2 4 18 0 3514 :=
  floor4_step 2 4 18 0 3514 0 2816 2816 0 2956 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_18_0) (fun _ => v2_4_17_0) (fun _ => floor_zero _) (fun _ => v1_5_18_0) (by decide)
theorem v2_5_0_17 : Floor4 α 2 5 0 17 3514 :=
  floor4_step 2 5 0 17 3514 0 2816 0 2816 2956 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_0_17) (fun _ => floor_zero _) (fun _ => v2_5_0_16) (fun _ => v1_6_0_17) (by decide)
theorem v2_5_1_16 : Floor4 α 2 5 1 16 2883 :=
  floor4_step 2 5 1 16 2883 0 2269 2816 2298 2402 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_1_16) (fun _ => v2_5_0_16) (fun _ => v2_5_1_15) (fun _ => v1_6_1_16) (by decide)
theorem v2_5_2_15 : Floor4 α 2 5 2 15 2484 :=
  floor4_step 2 5 2 15 2484 0 1927 2298 1980 2057 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_2_15) (fun _ => v2_5_1_15) (fun _ => v2_5_2_14) (fun _ => v1_6_2_15) (by decide)
theorem v2_5_3_14 : Floor4 α 2 5 3 14 2235 :=
  floor4_step 2 5 3 14 2235 0 1714 1980 1789 1843 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_3_14) (fun _ => v2_5_2_14) (fun _ => v2_5_3_13) (fun _ => v1_6_3_14) (by decide)
theorem v2_5_4_13 : Floor4 α 2 5 4 13 2082 :=
  floor4_step 2 5 4 13 2082 0 1583 1789 1677 1711 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_4_13) (fun _ => v2_5_3_13) (fun _ => v2_5_4_12) (fun _ => v1_6_4_13) (by decide)
theorem v2_5_5_12 : Floor4 α 2 5 5 12 1990 :=
  floor4_step 2 5 5 12 1990 0 1504 1677 1613 1632 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_5_12) (fun _ => v2_5_4_12) (fun _ => v2_5_5_11) (fun _ => v1_6_5_12) (by decide)
theorem v2_5_6_11 : Floor4 α 2 5 6 11 1937 :=
  floor4_step 2 5 6 11 1937 0 1457 1613 1579 1586 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_6_11) (fun _ => v2_5_5_11) (fun _ => v2_5_6_10) (fun _ => v1_6_6_11) (by decide)
theorem v2_5_7_10 : Floor4 α 2 5 7 10 1909 :=
  floor4_step 2 5 7 10 1909 0 1432 1579 1563 1561 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_7_10) (fun _ => v2_5_6_10) (fun _ => v2_5_7_9) (fun _ => v1_6_7_10) (by decide)
theorem v2_5_8_9 : Floor4 α 2 5 8 9 1897 :=
  floor4_step 2 5 8 9 1897 0 1421 1563 1559 1549 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_8_9) (fun _ => v2_5_7_9) (fun _ => v2_5_8_8) (fun _ => v1_6_8_9) (by decide)
theorem v2_5_9_8 : Floor4 α 2 5 9 8 1897 :=
  floor4_step 2 5 9 8 1897 0 1421 1559 1563 1549 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_9_8) (fun _ => v2_5_8_8) (fun _ => v2_5_9_7) (fun _ => v1_6_9_8) (by decide)
theorem v2_5_10_7 : Floor4 α 2 5 10 7 1909 :=
  floor4_step 2 5 10 7 1909 0 1432 1563 1579 1561 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_10_7) (fun _ => v2_5_9_7) (fun _ => v2_5_10_6) (fun _ => v1_6_10_7) (by decide)
theorem v2_5_11_6 : Floor4 α 2 5 11 6 1937 :=
  floor4_step 2 5 11 6 1937 0 1457 1579 1613 1586 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_11_6) (fun _ => v2_5_10_6) (fun _ => v2_5_11_5) (fun _ => v1_6_11_6) (by decide)
theorem v2_5_12_5 : Floor4 α 2 5 12 5 1990 :=
  floor4_step 2 5 12 5 1990 0 1504 1613 1677 1632 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_12_5) (fun _ => v2_5_11_5) (fun _ => v2_5_12_4) (fun _ => v1_6_12_5) (by decide)
theorem v2_5_13_4 : Floor4 α 2 5 13 4 2082 :=
  floor4_step 2 5 13 4 2082 0 1583 1677 1789 1711 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_13_4) (fun _ => v2_5_12_4) (fun _ => v2_5_13_3) (fun _ => v1_6_13_4) (by decide)
theorem v2_5_14_3 : Floor4 α 2 5 14 3 2235 :=
  floor4_step 2 5 14 3 2235 0 1714 1789 1980 1843 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_14_3) (fun _ => v2_5_13_3) (fun _ => v2_5_14_2) (fun _ => v1_6_14_3) (by decide)
theorem v2_5_15_2 : Floor4 α 2 5 15 2 2484 :=
  floor4_step 2 5 15 2 2484 0 1927 1980 2298 2057 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_15_2) (fun _ => v2_5_14_2) (fun _ => v2_5_15_1) (fun _ => v1_6_15_2) (by decide)
theorem v2_5_16_1 : Floor4 α 2 5 16 1 2883 :=
  floor4_step 2 5 16 1 2883 0 2269 2298 2816 2402 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_16_1) (fun _ => v2_5_15_1) (fun _ => v2_5_16_0) (fun _ => v1_6_16_1) (by decide)
theorem v2_5_17_0 : Floor4 α 2 5 17 0 3514 :=
  floor4_step 2 5 17 0 3514 0 2816 2816 0 2956 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_17_0) (fun _ => v2_5_16_0) (fun _ => floor_zero _) (fun _ => v1_6_17_0) (by decide)
theorem v2_6_0_16 : Floor4 α 2 6 0 16 3514 :=
  floor4_step 2 6 0 16 3514 0 2816 0 2816 2956 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_0_16) (fun _ => floor_zero _) (fun _ => v2_6_0_15) (fun _ => v1_7_0_16) (by decide)
theorem v2_6_1_15 : Floor4 α 2 6 1 15 2923 :=
  floor4_step 2 6 1 15 2923 0 2298 2816 2336 2434 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_1_15) (fun _ => v2_6_0_15) (fun _ => v2_6_1_14) (fun _ => v1_7_1_15) (by decide)
theorem v2_6_2_14 : Floor4 α 2 6 2 14 2558 :=
  floor4_step 2 6 2 14 2558 0 1980 2336 2050 2116 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_2_14) (fun _ => v2_6_1_14) (fun _ => v2_6_2_13) (fun _ => v1_7_2_14) (by decide)
theorem v2_6_3_13 : Floor4 α 2 6 3 13 2339 :=
  floor4_step 2 6 3 13 2339 0 1789 2050 1886 1925 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_3_13) (fun _ => v2_6_2_13) (fun _ => v2_6_3_12) (fun _ => v1_7_3_13) (by decide)
theorem v2_6_4_12 : Floor4 α 2 6 4 12 2210 :=
  floor4_step 2 6 4 12 2210 0 1677 1886 1796 1813 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_4_12) (fun _ => v2_6_3_12) (fun _ => v2_6_4_11) (fun _ => v1_7_4_12) (by decide)
theorem v2_6_5_11 : Floor4 α 2 6 5 11 2139 :=
  floor4_step 2 6 5 11 2139 0 1613 1796 1751 1750 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_5_11) (fun _ => v2_6_4_11) (fun _ => v2_6_5_10) (fun _ => v1_7_5_11) (by decide)
theorem v2_6_6_10 : Floor4 α 2 6 6 10 2103 :=
  floor4_step 2 6 6 10 2103 0 1579 1751 1730 1716 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_6_10) (fun _ => v2_6_5_10) (fun _ => v2_6_6_9) (fun _ => v1_7_6_10) (by decide)
theorem v2_6_7_9 : Floor4 α 2 6 7 9 2086 :=
  floor4_step 2 6 7 9 2086 0 1563 1730 1723 1700 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_7_9) (fun _ => v2_6_6_9) (fun _ => v2_6_7_8) (fun _ => v1_7_7_9) (by decide)
theorem v2_6_8_8 : Floor4 α 2 6 8 8 2082 :=
  floor4_step 2 6 8 8 2082 0 1559 1723 1723 1695 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_8_8) (fun _ => v2_6_7_8) (fun _ => v2_6_8_7) (fun _ => v1_7_8_8) (by decide)
theorem v2_6_9_7 : Floor4 α 2 6 9 7 2086 :=
  floor4_step 2 6 9 7 2086 0 1563 1723 1730 1700 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_9_7) (fun _ => v2_6_8_7) (fun _ => v2_6_9_6) (fun _ => v1_7_9_7) (by decide)
theorem v2_6_10_6 : Floor4 α 2 6 10 6 2103 :=
  floor4_step 2 6 10 6 2103 0 1579 1730 1751 1716 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_10_6) (fun _ => v2_6_9_6) (fun _ => v2_6_10_5) (fun _ => v1_7_10_6) (by decide)
theorem v2_6_11_5 : Floor4 α 2 6 11 5 2139 :=
  floor4_step 2 6 11 5 2139 0 1613 1751 1796 1750 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_11_5) (fun _ => v2_6_10_5) (fun _ => v2_6_11_4) (fun _ => v1_7_11_5) (by decide)
theorem v2_6_12_4 : Floor4 α 2 6 12 4 2210 :=
  floor4_step 2 6 12 4 2210 0 1677 1796 1886 1813 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_12_4) (fun _ => v2_6_11_4) (fun _ => v2_6_12_3) (fun _ => v1_7_12_4) (by decide)
theorem v2_6_13_3 : Floor4 α 2 6 13 3 2339 :=
  floor4_step 2 6 13 3 2339 0 1789 1886 2050 1925 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_13_3) (fun _ => v2_6_12_3) (fun _ => v2_6_13_2) (fun _ => v1_7_13_3) (by decide)
theorem v2_6_14_2 : Floor4 α 2 6 14 2 2558 :=
  floor4_step 2 6 14 2 2558 0 1980 2050 2336 2116 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_14_2) (fun _ => v2_6_13_2) (fun _ => v2_6_14_1) (fun _ => v1_7_14_2) (by decide)
theorem v2_6_15_1 : Floor4 α 2 6 15 1 2923 :=
  floor4_step 2 6 15 1 2923 0 2298 2336 2816 2434 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_15_1) (fun _ => v2_6_14_1) (fun _ => v2_6_15_0) (fun _ => v1_7_15_1) (by decide)
theorem v2_6_16_0 : Floor4 α 2 6 16 0 3514 :=
  floor4_step 2 6 16 0 3514 0 2816 2816 0 2956 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_16_0) (fun _ => v2_6_15_0) (fun _ => floor_zero _) (fun _ => v1_7_16_0) (by decide)
theorem v2_7_0_15 : Floor4 α 2 7 0 15 3514 :=
  floor4_step 2 7 0 15 3514 0 2816 0 2816 2956 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_0_15) (fun _ => floor_zero _) (fun _ => v2_7_0_14) (fun _ => v1_8_0_15) (by decide)
theorem v2_7_1_14 : Floor4 α 2 7 1 14 2972 :=
  floor4_step 2 7 1 14 2972 0 2336 2816 2381 2473 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_1_14) (fun _ => v2_7_0_14) (fun _ => v2_7_1_13) (fun _ => v1_8_1_14) (by decide)
theorem v2_7_2_13 : Floor4 α 2 7 2 13 2649 :=
  floor4_step 2 7 2 13 2649 0 2050 2381 2134 2190 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_2_13) (fun _ => v2_7_1_13) (fun _ => v2_7_2_12) (fun _ => v1_8_2_13) (by decide)
theorem v2_7_3_12 : Floor4 α 2 7 3 12 2464 :=
  floor4_step 2 7 3 12 2464 0 1886 2134 2002 2027 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_3_12) (fun _ => v2_7_2_12) (fun _ => v2_7_3_11) (fun _ => v1_8_3_12) (by decide)
theorem v2_7_4_11 : Floor4 α 2 7 4 11 2364 :=
  floor4_step 2 7 4 11 2364 0 1796 2002 1937 1938 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_4_11) (fun _ => v2_7_3_11) (fun _ => v2_7_4_10) (fun _ => v1_8_4_11) (by decide)
theorem v2_7_5_10 : Floor4 α 2 7 5 10 2316 :=
  floor4_step 2 7 5 10 2316 0 1751 1937 1910 1894 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_5_10) (fun _ => v2_7_4_10) (fun _ => v2_7_5_9) (fun _ => v1_8_5_10) (by decide)
theorem v2_7_6_9 : Floor4 α 2 7 6 9 2295 :=
  floor4_step 2 7 6 9 2295 0 1730 1910 1902 1874 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_6_9) (fun _ => v2_7_5_9) (fun _ => v2_7_6_8) (fun _ => v1_8_6_9) (by decide)
theorem v2_7_7_8 : Floor4 α 2 7 7 8 2288 :=
  floor4_step 2 7 7 8 2288 0 1723 1902 1900 1866 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_7_8) (fun _ => v2_7_6_8) (fun _ => v2_7_7_7) (fun _ => v1_8_7_8) (by decide)
theorem v2_7_8_7 : Floor4 α 2 7 8 7 2288 :=
  floor4_step 2 7 8 7 2288 0 1723 1900 1902 1866 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_8_7) (fun _ => v2_7_7_7) (fun _ => v2_7_8_6) (fun _ => v1_8_8_7) (by decide)
theorem v2_7_9_6 : Floor4 α 2 7 9 6 2295 :=
  floor4_step 2 7 9 6 2295 0 1730 1902 1910 1874 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_9_6) (fun _ => v2_7_8_6) (fun _ => v2_7_9_5) (fun _ => v1_8_9_6) (by decide)
theorem v2_7_10_5 : Floor4 α 2 7 10 5 2316 :=
  floor4_step 2 7 10 5 2316 0 1751 1910 1937 1894 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_10_5) (fun _ => v2_7_9_5) (fun _ => v2_7_10_4) (fun _ => v1_8_10_5) (by decide)
theorem v2_7_11_4 : Floor4 α 2 7 11 4 2364 :=
  floor4_step 2 7 11 4 2364 0 1796 1937 2002 1938 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_11_4) (fun _ => v2_7_10_4) (fun _ => v2_7_11_3) (fun _ => v1_8_11_4) (by decide)
theorem v2_7_12_3 : Floor4 α 2 7 12 3 2464 :=
  floor4_step 2 7 12 3 2464 0 1886 2002 2134 2027 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_12_3) (fun _ => v2_7_11_3) (fun _ => v2_7_12_2) (fun _ => v1_8_12_3) (by decide)
theorem v2_7_13_2 : Floor4 α 2 7 13 2 2649 :=
  floor4_step 2 7 13 2 2649 0 2050 2134 2381 2190 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_13_2) (fun _ => v2_7_12_2) (fun _ => v2_7_13_1) (fun _ => v1_8_13_2) (by decide)
theorem v2_7_14_1 : Floor4 α 2 7 14 1 2972 :=
  floor4_step 2 7 14 1 2972 0 2336 2381 2816 2473 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_14_1) (fun _ => v2_7_13_1) (fun _ => v2_7_14_0) (fun _ => v1_8_14_1) (by decide)
theorem v2_7_15_0 : Floor4 α 2 7 15 0 3514 :=
  floor4_step 2 7 15 0 3514 0 2816 2816 0 2956 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_15_0) (fun _ => v2_7_14_0) (fun _ => floor_zero _) (fun _ => v1_8_15_0) (by decide)
theorem v2_8_0_14 : Floor4 α 2 8 0 14 3514 :=
  floor4_step 2 8 0 14 3514 0 2816 0 2816 2956 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_0_14) (fun _ => floor_zero _) (fun _ => v2_8_0_13) (fun _ => v1_9_0_14) (by decide)
theorem v2_8_1_13 : Floor4 α 2 8 1 13 3028 :=
  floor4_step 2 8 1 13 3028 0 2381 2816 2433 2521 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_1_13) (fun _ => v2_8_0_13) (fun _ => v2_8_1_12) (fun _ => v1_9_1_13) (by decide)
theorem v2_8_2_12 : Floor4 α 2 8 2 12 2753 :=
  floor4_step 2 8 2 12 2753 0 2134 2433 2230 2277 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_2_12) (fun _ => v2_8_1_12) (fun _ => v2_8_2_11) (fun _ => v1_9_2_12) (by decide)
theorem v2_8_3_11 : Floor4 α 2 8 3 11 2607 :=
  floor4_step 2 8 3 11 2607 0 2002 2230 2131 2146 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_3_11) (fun _ => v2_8_2_11) (fun _ => v2_8_3_10) (fun _ => v1_9_3_11) (by decide)
theorem v2_8_4_10 : Floor4 α 2 8 4 10 2537 :=
  floor4_step 2 8 4 10 2537 0 1937 2131 2091 2083 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_4_10) (fun _ => v2_8_3_10) (fun _ => v2_8_4_9) (fun _ => v1_9_4_10) (by decide)
theorem v2_8_5_9 : Floor4 α 2 8 5 9 2510 :=
  floor4_step 2 8 5 9 2510 0 1910 2091 2081 2057 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_5_9) (fun _ => v2_8_4_9) (fun _ => v2_8_5_8) (fun _ => v1_9_5_9) (by decide)
theorem v2_8_6_8 : Floor4 α 2 8 6 8 2502 :=
  floor4_step 2 8 6 8 2502 0 1902 2081 2080 2049 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_6_8) (fun _ => v2_8_5_8) (fun _ => v2_8_6_7) (fun _ => v1_9_6_8) (by decide)
theorem v2_8_7_7 : Floor4 α 2 8 7 7 2501 :=
  floor4_step 2 8 7 7 2501 0 1900 2080 2080 2047 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_7_7) (fun _ => v2_8_6_7) (fun _ => v2_8_7_6) (fun _ => v1_9_7_7) (by decide)
theorem v2_8_8_6 : Floor4 α 2 8 8 6 2502 :=
  floor4_step 2 8 8 6 2502 0 1902 2080 2081 2049 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_8_6) (fun _ => v2_8_7_6) (fun _ => v2_8_8_5) (fun _ => v1_9_8_6) (by decide)
theorem v2_8_9_5 : Floor4 α 2 8 9 5 2510 :=
  floor4_step 2 8 9 5 2510 0 1910 2081 2091 2057 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_9_5) (fun _ => v2_8_8_5) (fun _ => v2_8_9_4) (fun _ => v1_9_9_5) (by decide)
theorem v2_8_10_4 : Floor4 α 2 8 10 4 2537 :=
  floor4_step 2 8 10 4 2537 0 1937 2091 2131 2083 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_10_4) (fun _ => v2_8_9_4) (fun _ => v2_8_10_3) (fun _ => v1_9_10_4) (by decide)
theorem v2_8_11_3 : Floor4 α 2 8 11 3 2607 :=
  floor4_step 2 8 11 3 2607 0 2002 2131 2230 2146 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_11_3) (fun _ => v2_8_10_3) (fun _ => v2_8_11_2) (fun _ => v1_9_11_3) (by decide)
theorem v2_8_12_2 : Floor4 α 2 8 12 2 2753 :=
  floor4_step 2 8 12 2 2753 0 2134 2230 2433 2277 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_12_2) (fun _ => v2_8_11_2) (fun _ => v2_8_12_1) (fun _ => v1_9_12_2) (by decide)
theorem v2_8_13_1 : Floor4 α 2 8 13 1 3028 :=
  floor4_step 2 8 13 1 3028 0 2381 2433 2816 2521 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_13_1) (fun _ => v2_8_12_1) (fun _ => v2_8_13_0) (fun _ => v1_9_13_1) (by decide)
theorem v2_8_14_0 : Floor4 α 2 8 14 0 3514 :=
  floor4_step 2 8 14 0 3514 0 2816 2816 0 2956 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_14_0) (fun _ => v2_8_13_0) (fun _ => floor_zero _) (fun _ => v1_9_14_0) (by decide)
theorem v3_2_0_18 : Floor4 α 3 2 0 18 3356 :=
  floor4_step 3 2 0 18 3356 0 2679 0 2679 2816 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_0_18) (fun _ => floor_zero _) (fun _ => v3_2_0_17) (fun _ => v2_3_0_18) (by decide)
theorem v3_2_1_17 : Floor4 α 3 2 1 17 2702 :=
  floor4_step 3 2 1 17 2702 0 2120 2679 2137 2247 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_1_17) (fun _ => v3_2_0_17) (fun _ => v3_2_1_16) (fun _ => v2_3_1_17) (by decide)
theorem v3_2_2_16 : Floor4 α 3 2 2 16 2282 :=
  floor4_step 3 2 2 16 2282 0 1767 2137 1798 1889 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_2_16) (fun _ => v3_2_1_16) (fun _ => v3_2_2_15) (fun _ => v2_3_2_16) (by decide)
theorem v3_2_3_15 : Floor4 α 3 2 3 15 2014 :=
  floor4_step 3 2 3 15 2014 0 1545 1798 1588 1662 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_3_15) (fun _ => v3_2_2_15) (fun _ => v3_2_3_14) (fun _ => v2_3_3_15) (by decide)
theorem v3_2_4_14 : Floor4 α 3 2 4 14 1842 :=
  floor4_step 3 2 4 14 1842 0 1403 1588 1458 1517 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_4_14) (fun _ => v3_2_3_14) (fun _ => v3_2_4_13) (fun _ => v2_3_4_14) (by decide)
theorem v3_2_5_13 : Floor4 α 3 2 5 13 1735 :=
  floor4_step 3 2 5 13 1735 0 1314 1458 1380 1427 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_5_13) (fun _ => v3_2_4_13) (fun _ => v3_2_5_12) (fun _ => v2_3_5_13) (by decide)
theorem v3_2_6_12 : Floor4 α 3 2 6 12 1669 :=
  floor4_step 3 2 6 12 1669 0 1259 1380 1335 1371 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_6_12) (fun _ => v3_2_5_12) (fun _ => v3_2_6_11) (fun _ => v2_3_6_12) (by decide)
theorem v3_2_7_11 : Floor4 α 3 2 7 11 1630 :=
  floor4_step 3 2 7 11 1630 0 1226 1335 1310 1337 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_7_11) (fun _ => v3_2_6_11) (fun _ => v3_2_7_10) (fun _ => v2_3_7_11) (by decide)
theorem v3_2_8_10 : Floor4 α 3 2 8 10 1610 :=
  floor4_step 3 2 8 10 1610 0 1209 1310 1299 1319 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_8_10) (fun _ => v3_2_7_10) (fun _ => v3_2_8_9) (fun _ => v2_3_8_10) (by decide)
theorem v3_2_9_9 : Floor4 α 3 2 9 9 1604 :=
  floor4_step 3 2 9 9 1604 0 1204 1299 1299 1313 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_9_9) (fun _ => v3_2_8_9) (fun _ => v3_2_9_8) (fun _ => v2_3_9_9) (by decide)
theorem v3_2_10_8 : Floor4 α 3 2 10 8 1610 :=
  floor4_step 3 2 10 8 1610 0 1209 1299 1310 1319 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_10_8) (fun _ => v3_2_9_8) (fun _ => v3_2_10_7) (fun _ => v2_3_10_8) (by decide)
theorem v3_2_11_7 : Floor4 α 3 2 11 7 1630 :=
  floor4_step 3 2 11 7 1630 0 1226 1310 1335 1337 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_11_7) (fun _ => v3_2_10_7) (fun _ => v3_2_11_6) (fun _ => v2_3_11_7) (by decide)
theorem v3_2_12_6 : Floor4 α 3 2 12 6 1669 :=
  floor4_step 3 2 12 6 1669 0 1259 1335 1380 1371 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_12_6) (fun _ => v3_2_11_6) (fun _ => v3_2_12_5) (fun _ => v2_3_12_6) (by decide)
theorem v3_2_13_5 : Floor4 α 3 2 13 5 1735 :=
  floor4_step 3 2 13 5 1735 0 1314 1380 1458 1427 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_13_5) (fun _ => v3_2_12_5) (fun _ => v3_2_13_4) (fun _ => v2_3_13_5) (by decide)
theorem v3_2_14_4 : Floor4 α 3 2 14 4 1842 :=
  floor4_step 3 2 14 4 1842 0 1403 1458 1588 1517 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_14_4) (fun _ => v3_2_13_4) (fun _ => v3_2_14_3) (fun _ => v2_3_14_4) (by decide)
theorem v3_2_15_3 : Floor4 α 3 2 15 3 2014 :=
  floor4_step 3 2 15 3 2014 0 1545 1588 1798 1662 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_15_3) (fun _ => v3_2_14_3) (fun _ => v3_2_15_2) (fun _ => v2_3_15_3) (by decide)
theorem v3_2_16_2 : Floor4 α 3 2 16 2 2282 :=
  floor4_step 3 2 16 2 2282 0 1767 1798 2137 1889 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_16_2) (fun _ => v3_2_15_2) (fun _ => v3_2_16_1) (fun _ => v2_3_16_2) (by decide)
theorem v3_2_17_1 : Floor4 α 3 2 17 1 2702 :=
  floor4_step 3 2 17 1 2702 0 2120 2137 2679 2247 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_17_1) (fun _ => v3_2_16_1) (fun _ => v3_2_17_0) (fun _ => v2_3_17_1) (by decide)
theorem v3_2_18_0 : Floor4 α 3 2 18 0 3356 :=
  floor4_step 3 2 18 0 3356 0 2679 2679 0 2816 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_18_0) (fun _ => v3_2_17_0) (fun _ => floor_zero _) (fun _ => v2_3_18_0) (by decide)
theorem v3_3_0_17 : Floor4 α 3 3 0 17 3356 :=
  floor4_step 3 3 0 17 3356 0 2679 0 2679 2816 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_0_17) (fun _ => floor_zero _) (fun _ => v3_3_0_16) (fun _ => v2_4_0_17) (by decide)
theorem v3_3_1_16 : Floor4 α 3 3 1 16 2730 :=
  floor4_step 3 3 1 16 2730 0 2137 2679 2164 2269 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_1_16) (fun _ => v3_3_0_16) (fun _ => v3_3_1_15) (fun _ => v2_4_1_16) (by decide)
theorem v3_3_2_15 : Floor4 α 3 3 2 15 2333 :=
  floor4_step 3 3 2 15 2333 0 1798 2164 1847 1927 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_2_15) (fun _ => v3_3_1_15) (fun _ => v3_3_2_14) (fun _ => v2_4_2_15) (by decide)
theorem v3_3_3_14 : Floor4 α 3 3 3 14 2084 :=
  floor4_step 3 3 3 14 2084 0 1588 1847 1655 1714 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_3_14) (fun _ => v3_3_2_14) (fun _ => v3_3_3_13) (fun _ => v2_4_3_14) (by decide)
theorem v3_3_4_13 : Floor4 α 3 3 4 13 1931 :=
  floor4_step 3 3 4 13 1931 0 1458 1655 1543 1583 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_4_13) (fun _ => v3_3_3_13) (fun _ => v3_3_4_12) (fun _ => v2_4_4_13) (by decide)
theorem v3_3_5_12 : Floor4 α 3 3 5 12 1840 :=
  floor4_step 3 3 5 12 1840 0 1380 1543 1480 1504 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_5_12) (fun _ => v3_3_4_12) (fun _ => v3_3_5_11) (fun _ => v2_4_5_12) (by decide)
theorem v3_3_6_11 : Floor4 α 3 3 6 11 1788 :=
  floor4_step 3 3 6 11 1788 0 1335 1480 1446 1457 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_6_11) (fun _ => v3_3_5_11) (fun _ => v3_3_6_10) (fun _ => v2_4_6_11) (by decide)
theorem v3_3_7_10 : Floor4 α 3 3 7 10 1760 :=
  floor4_step 3 3 7 10 1760 0 1310 1446 1430 1432 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_7_10) (fun _ => v3_3_6_10) (fun _ => v3_3_7_9) (fun _ => v2_4_7_10) (by decide)
theorem v3_3_8_9 : Floor4 α 3 3 8 9 1748 :=
  floor4_step 3 3 8 9 1748 0 1299 1430 1426 1421 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_8_9) (fun _ => v3_3_7_9) (fun _ => v3_3_8_8) (fun _ => v2_4_8_9) (by decide)
theorem v3_3_9_8 : Floor4 α 3 3 9 8 1748 :=
  floor4_step 3 3 9 8 1748 0 1299 1426 1430 1421 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_9_8) (fun _ => v3_3_8_8) (fun _ => v3_3_9_7) (fun _ => v2_4_9_8) (by decide)
theorem v3_3_10_7 : Floor4 α 3 3 10 7 1760 :=
  floor4_step 3 3 10 7 1760 0 1310 1430 1446 1432 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_10_7) (fun _ => v3_3_9_7) (fun _ => v3_3_10_6) (fun _ => v2_4_10_7) (by decide)
theorem v3_3_11_6 : Floor4 α 3 3 11 6 1788 :=
  floor4_step 3 3 11 6 1788 0 1335 1446 1480 1457 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_11_6) (fun _ => v3_3_10_6) (fun _ => v3_3_11_5) (fun _ => v2_4_11_6) (by decide)
theorem v3_3_12_5 : Floor4 α 3 3 12 5 1840 :=
  floor4_step 3 3 12 5 1840 0 1380 1480 1543 1504 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_12_5) (fun _ => v3_3_11_5) (fun _ => v3_3_12_4) (fun _ => v2_4_12_5) (by decide)
theorem v3_3_13_4 : Floor4 α 3 3 13 4 1931 :=
  floor4_step 3 3 13 4 1931 0 1458 1543 1655 1583 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_13_4) (fun _ => v3_3_12_4) (fun _ => v3_3_13_3) (fun _ => v2_4_13_4) (by decide)
theorem v3_3_14_3 : Floor4 α 3 3 14 3 2084 :=
  floor4_step 3 3 14 3 2084 0 1588 1655 1847 1714 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_14_3) (fun _ => v3_3_13_3) (fun _ => v3_3_14_2) (fun _ => v2_4_14_3) (by decide)
theorem v3_3_15_2 : Floor4 α 3 3 15 2 2333 :=
  floor4_step 3 3 15 2 2333 0 1798 1847 2164 1927 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_15_2) (fun _ => v3_3_14_2) (fun _ => v3_3_15_1) (fun _ => v2_4_15_2) (by decide)
theorem v3_3_16_1 : Floor4 α 3 3 16 1 2730 :=
  floor4_step 3 3 16 1 2730 0 2137 2164 2679 2269 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_16_1) (fun _ => v3_3_15_1) (fun _ => v3_3_16_0) (fun _ => v2_4_16_1) (by decide)
theorem v3_3_17_0 : Floor4 α 3 3 17 0 3356 :=
  floor4_step 3 3 17 0 3356 0 2679 2679 0 2816 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_17_0) (fun _ => v3_3_16_0) (fun _ => floor_zero _) (fun _ => v2_4_17_0) (by decide)
theorem v3_4_0_16 : Floor4 α 3 4 0 16 3356 :=
  floor4_step 3 4 0 16 3356 0 2679 0 2679 2816 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_0_16) (fun _ => floor_zero _) (fun _ => v3_4_0_15) (fun _ => v2_5_0_16) (by decide)
theorem v3_4_1_15 : Floor4 α 3 4 1 15 2768 :=
  floor4_step 3 4 1 15 2768 0 2164 2679 2200 2298 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_1_15) (fun _ => v3_4_0_15) (fun _ => v3_4_1_14) (fun _ => v2_5_1_15) (by decide)
theorem v3_4_2_14 : Floor4 α 3 4 2 14 2402 :=
  floor4_step 3 4 2 14 2402 0 1847 2200 1912 1980 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_2_14) (fun _ => v3_4_1_14) (fun _ => v3_4_2_13) (fun _ => v2_5_2_14) (by decide)
theorem v3_4_3_13 : Floor4 α 3 4 3 13 2181 :=
  floor4_step 3 4 3 13 2181 0 1655 1912 1747 1789 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_3_13) (fun _ => v3_4_2_13) (fun _ => v3_4_3_12) (fun _ => v2_5_3_13) (by decide)
theorem v3_4_4_12 : Floor4 α 3 4 4 12 2053 :=
  floor4_step 3 4 4 12 2053 0 1543 1747 1657 1677 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_4_12) (fun _ => v3_4_3_12) (fun _ => v3_4_4_11) (fun _ => v2_5_4_12) (by decide)
theorem v3_4_5_11 : Floor4 α 3 4 5 11 1982 :=
  floor4_step 3 4 5 11 1982 0 1480 1657 1612 1613 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_5_11) (fun _ => v3_4_4_11) (fun _ => v3_4_5_10) (fun _ => v2_5_5_11) (by decide)
theorem v3_4_6_10 : Floor4 α 3 4 6 10 1945 :=
  floor4_step 3 4 6 10 1945 0 1446 1612 1591 1579 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_6_10) (fun _ => v3_4_5_10) (fun _ => v3_4_6_9) (fun _ => v2_5_6_10) (by decide)
theorem v3_4_7_9 : Floor4 α 3 4 7 9 1928 :=
  floor4_step 3 4 7 9 1928 0 1430 1591 1583 1563 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_7_9) (fun _ => v3_4_6_9) (fun _ => v3_4_7_8) (fun _ => v2_5_7_9) (by decide)
theorem v3_4_8_8 : Floor4 α 3 4 8 8 1924 :=
  floor4_step 3 4 8 8 1924 0 1426 1583 1583 1559 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_8_8) (fun _ => v3_4_7_8) (fun _ => v3_4_8_7) (fun _ => v2_5_8_8) (by decide)
theorem v3_4_9_7 : Floor4 α 3 4 9 7 1928 :=
  floor4_step 3 4 9 7 1928 0 1430 1583 1591 1563 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_9_7) (fun _ => v3_4_8_7) (fun _ => v3_4_9_6) (fun _ => v2_5_9_7) (by decide)
theorem v3_4_10_6 : Floor4 α 3 4 10 6 1945 :=
  floor4_step 3 4 10 6 1945 0 1446 1591 1612 1579 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_10_6) (fun _ => v3_4_9_6) (fun _ => v3_4_10_5) (fun _ => v2_5_10_6) (by decide)
theorem v3_4_11_5 : Floor4 α 3 4 11 5 1982 :=
  floor4_step 3 4 11 5 1982 0 1480 1612 1657 1613 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_11_5) (fun _ => v3_4_10_5) (fun _ => v3_4_11_4) (fun _ => v2_5_11_5) (by decide)
theorem v3_4_12_4 : Floor4 α 3 4 12 4 2053 :=
  floor4_step 3 4 12 4 2053 0 1543 1657 1747 1677 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_12_4) (fun _ => v3_4_11_4) (fun _ => v3_4_12_3) (fun _ => v2_5_12_4) (by decide)
theorem v3_4_13_3 : Floor4 α 3 4 13 3 2181 :=
  floor4_step 3 4 13 3 2181 0 1655 1747 1912 1789 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_13_3) (fun _ => v3_4_12_3) (fun _ => v3_4_13_2) (fun _ => v2_5_13_3) (by decide)
theorem v3_4_14_2 : Floor4 α 3 4 14 2 2402 :=
  floor4_step 3 4 14 2 2402 0 1847 1912 2200 1980 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_14_2) (fun _ => v3_4_13_2) (fun _ => v3_4_14_1) (fun _ => v2_5_14_2) (by decide)
theorem v3_4_15_1 : Floor4 α 3 4 15 1 2768 :=
  floor4_step 3 4 15 1 2768 0 2164 2200 2679 2298 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_15_1) (fun _ => v3_4_14_1) (fun _ => v3_4_15_0) (fun _ => v2_5_15_1) (by decide)
theorem v3_4_16_0 : Floor4 α 3 4 16 0 3356 :=
  floor4_step 3 4 16 0 3356 0 2679 2679 0 2816 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_16_0) (fun _ => v3_4_15_0) (fun _ => floor_zero _) (fun _ => v2_5_16_0) (by decide)
theorem v3_5_0_15 : Floor4 α 3 5 0 15 3356 :=
  floor4_step 3 5 0 15 3356 0 2679 0 2679 2816 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_0_15) (fun _ => floor_zero _) (fun _ => v3_5_0_14) (fun _ => v2_6_0_15) (by decide)
theorem v3_5_1_14 : Floor4 α 3 5 1 14 2814 :=
  floor4_step 3 5 1 14 2814 0 2200 2679 2242 2336 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_1_14) (fun _ => v3_5_0_14) (fun _ => v3_5_1_13) (fun _ => v2_6_1_14) (by decide)
theorem v3_5_2_13 : Floor4 α 3 5 2 13 2489 :=
  floor4_step 3 5 2 13 2489 0 1912 2242 1993 2050 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_2_13) (fun _ => v3_5_1_13) (fun _ => v3_5_2_12) (fun _ => v2_6_2_13) (by decide)
theorem v3_5_3_12 : Floor4 α 3 5 3 12 2302 :=
  floor4_step 3 5 3 12 2302 0 1747 1993 1859 1886 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_3_12) (fun _ => v3_5_2_12) (fun _ => v3_5_3_11) (fun _ => v2_6_3_12) (by decide)
theorem v3_5_4_11 : Floor4 α 3 5 4 11 2202 :=
  floor4_step 3 5 4 11 2202 0 1657 1859 1794 1796 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_4_11) (fun _ => v3_5_3_11) (fun _ => v3_5_4_10) (fun _ => v2_6_4_11) (by decide)
theorem v3_5_5_10 : Floor4 α 3 5 5 10 2153 :=
  floor4_step 3 5 5 10 2153 0 1612 1794 1767 1751 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_5_10) (fun _ => v3_5_4_10) (fun _ => v3_5_5_9) (fun _ => v2_6_5_10) (by decide)
theorem v3_5_6_9 : Floor4 α 3 5 6 9 2131 :=
  floor4_step 3 5 6 9 2131 0 1591 1767 1757 1730 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_6_9) (fun _ => v3_5_5_9) (fun _ => v3_5_6_8) (fun _ => v2_6_6_9) (by decide)
theorem v3_5_7_8 : Floor4 α 3 5 7 8 2124 :=
  floor4_step 3 5 7 8 2124 0 1583 1757 1755 1723 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_7_8) (fun _ => v3_5_6_8) (fun _ => v3_5_7_7) (fun _ => v2_6_7_8) (by decide)
theorem v3_5_8_7 : Floor4 α 3 5 8 7 2124 :=
  floor4_step 3 5 8 7 2124 0 1583 1755 1757 1723 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_8_7) (fun _ => v3_5_7_7) (fun _ => v3_5_8_6) (fun _ => v2_6_8_7) (by decide)
theorem v3_5_9_6 : Floor4 α 3 5 9 6 2131 :=
  floor4_step 3 5 9 6 2131 0 1591 1757 1767 1730 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_9_6) (fun _ => v3_5_8_6) (fun _ => v3_5_9_5) (fun _ => v2_6_9_6) (by decide)
theorem v3_5_10_5 : Floor4 α 3 5 10 5 2153 :=
  floor4_step 3 5 10 5 2153 0 1612 1767 1794 1751 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_10_5) (fun _ => v3_5_9_5) (fun _ => v3_5_10_4) (fun _ => v2_6_10_5) (by decide)
theorem v3_5_11_4 : Floor4 α 3 5 11 4 2202 :=
  floor4_step 3 5 11 4 2202 0 1657 1794 1859 1796 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_11_4) (fun _ => v3_5_10_4) (fun _ => v3_5_11_3) (fun _ => v2_6_11_4) (by decide)
theorem v3_5_12_3 : Floor4 α 3 5 12 3 2302 :=
  floor4_step 3 5 12 3 2302 0 1747 1859 1993 1886 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_12_3) (fun _ => v3_5_11_3) (fun _ => v3_5_12_2) (fun _ => v2_6_12_3) (by decide)
theorem v3_5_13_2 : Floor4 α 3 5 13 2 2489 :=
  floor4_step 3 5 13 2 2489 0 1912 1993 2242 2050 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_13_2) (fun _ => v3_5_12_2) (fun _ => v3_5_13_1) (fun _ => v2_6_13_2) (by decide)
theorem v3_5_14_1 : Floor4 α 3 5 14 1 2814 :=
  floor4_step 3 5 14 1 2814 0 2200 2242 2679 2336 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_14_1) (fun _ => v3_5_13_1) (fun _ => v3_5_14_0) (fun _ => v2_6_14_1) (by decide)
theorem v3_5_15_0 : Floor4 α 3 5 15 0 3356 :=
  floor4_step 3 5 15 0 3356 0 2679 2679 0 2816 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_15_0) (fun _ => v3_5_14_0) (fun _ => floor_zero _) (fun _ => v2_6_15_0) (by decide)
theorem v3_6_0_14 : Floor4 α 3 6 0 14 3356 :=
  floor4_step 3 6 0 14 3356 0 2679 0 2679 2816 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_0_14) (fun _ => floor_zero _) (fun _ => v3_6_0_13) (fun _ => v2_7_0_14) (by decide)
theorem v3_6_1_13 : Floor4 α 3 6 1 13 2868 :=
  floor4_step 3 6 1 13 2868 0 2242 2679 2293 2381 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_1_13) (fun _ => v3_6_0_13) (fun _ => v3_6_1_12) (fun _ => v2_7_1_13) (by decide)
theorem v3_6_2_12 : Floor4 α 3 6 2 12 2590 :=
  floor4_step 3 6 2 12 2590 0 1993 2293 2086 2134 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_2_12) (fun _ => v3_6_1_12) (fun _ => v3_6_2_11) (fun _ => v2_7_2_12) (by decide)
theorem v3_6_3_11 : Floor4 α 3 6 3 11 2442 :=
  floor4_step 3 6 3 11 2442 0 1859 2086 1986 2002 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_3_11) (fun _ => v3_6_2_11) (fun _ => v3_6_3_10) (fun _ => v2_7_3_11) (by decide)
theorem v3_6_4_10 : Floor4 α 3 6 4 10 2371 :=
  floor4_step 3 6 4 10 2371 0 1794 1986 1945 1937 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_4_10) (fun _ => v3_6_3_10) (fun _ => v3_6_4_9) (fun _ => v2_7_4_10) (by decide)
theorem v3_6_5_9 : Floor4 α 3 6 5 9 2343 :=
  floor4_step 3 6 5 9 2343 0 1767 1945 1934 1910 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_5_9) (fun _ => v3_6_4_9) (fun _ => v3_6_5_8) (fun _ => v2_7_5_9) (by decide)
theorem v3_6_6_8 : Floor4 α 3 6 6 8 2335 :=
  floor4_step 3 6 6 8 2335 0 1757 1934 1933 1902 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_6_8) (fun _ => v3_6_5_8) (fun _ => v3_6_6_7) (fun _ => v2_7_6_8) (by decide)
theorem v3_6_7_7 : Floor4 α 3 6 7 7 2333 :=
  floor4_step 3 6 7 7 2333 0 1755 1933 1933 1900 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_7_7) (fun _ => v3_6_6_7) (fun _ => v3_6_7_6) (fun _ => v2_7_7_7) (by decide)
theorem v3_6_8_6 : Floor4 α 3 6 8 6 2335 :=
  floor4_step 3 6 8 6 2335 0 1757 1933 1934 1902 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_8_6) (fun _ => v3_6_7_6) (fun _ => v3_6_8_5) (fun _ => v2_7_8_6) (by decide)
theorem v3_6_9_5 : Floor4 α 3 6 9 5 2343 :=
  floor4_step 3 6 9 5 2343 0 1767 1934 1945 1910 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_9_5) (fun _ => v3_6_8_5) (fun _ => v3_6_9_4) (fun _ => v2_7_9_5) (by decide)
theorem v3_6_10_4 : Floor4 α 3 6 10 4 2371 :=
  floor4_step 3 6 10 4 2371 0 1794 1945 1986 1937 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_10_4) (fun _ => v3_6_9_4) (fun _ => v3_6_10_3) (fun _ => v2_7_10_4) (by decide)
theorem v3_6_11_3 : Floor4 α 3 6 11 3 2442 :=
  floor4_step 3 6 11 3 2442 0 1859 1986 2086 2002 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_11_3) (fun _ => v3_6_10_3) (fun _ => v3_6_11_2) (fun _ => v2_7_11_3) (by decide)
theorem v3_6_12_2 : Floor4 α 3 6 12 2 2590 :=
  floor4_step 3 6 12 2 2590 0 1993 2086 2293 2134 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_12_2) (fun _ => v3_6_11_2) (fun _ => v3_6_12_1) (fun _ => v2_7_12_2) (by decide)
theorem v3_6_13_1 : Floor4 α 3 6 13 1 2868 :=
  floor4_step 3 6 13 1 2868 0 2242 2293 2679 2381 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_13_1) (fun _ => v3_6_12_1) (fun _ => v3_6_13_0) (fun _ => v2_7_13_1) (by decide)
theorem v3_6_14_0 : Floor4 α 3 6 14 0 3356 :=
  floor4_step 3 6 14 0 3356 0 2679 2679 0 2816 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_14_0) (fun _ => v3_6_13_0) (fun _ => floor_zero _) (fun _ => v2_7_14_0) (by decide)
theorem v3_7_0_13 : Floor4 α 3 7 0 13 3356 :=
  floor4_step 3 7 0 13 3356 0 2679 0 2679 2816 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_0_13) (fun _ => floor_zero _) (fun _ => v3_7_0_12) (fun _ => v2_8_0_13) (by decide)
theorem v3_7_1_12 : Floor4 α 3 7 1 12 2929 :=
  floor4_step 3 7 1 12 2929 0 2293 2679 2348 2433 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_1_12) (fun _ => v3_7_0_12) (fun _ => v3_7_1_11) (fun _ => v2_8_1_12) (by decide)
theorem v3_7_2_11 : Floor4 α 3 7 2 11 2702 :=
  floor4_step 3 7 2 11 2702 0 2086 2348 2187 2230 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_2_11) (fun _ => v3_7_1_11) (fun _ => v3_7_2_10) (fun _ => v2_8_2_11) (by decide)
theorem v3_7_3_10 : Floor4 α 3 7 3 10 2593 :=
  floor4_step 3 7 3 10 2593 0 1986 2187 2120 2131 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_3_10) (fun _ => v3_7_2_10) (fun _ => v3_7_3_9) (fun _ => v2_8_3_10) (by decide)
theorem v3_7_4_9 : Floor4 α 3 7 4 9 2550 :=
  floor4_step 3 7 4 9 2550 0 1945 2120 2101 2091 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_4_9) (fun _ => v3_7_3_9) (fun _ => v3_7_4_8) (fun _ => v2_8_4_9) (by decide)
theorem v3_7_5_8 : Floor4 α 3 7 5 8 2541 :=
  floor4_step 3 7 5 8 2541 0 1934 2101 2102 2081 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_5_8) (fun _ => v3_7_4_8) (fun _ => v3_7_5_7) (fun _ => v2_8_5_8) (by decide)
theorem v3_7_6_7 : Floor4 α 3 7 6 7 2541 :=
  floor4_step 3 7 6 7 2541 0 1933 2102 2104 2080 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_6_7) (fun _ => v3_7_5_7) (fun _ => v3_7_6_6) (fun _ => v2_8_6_7) (by decide)
theorem v3_7_7_6 : Floor4 α 3 7 7 6 2541 :=
  floor4_step 3 7 7 6 2541 0 1933 2104 2102 2080 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_7_6) (fun _ => v3_7_6_6) (fun _ => v3_7_7_5) (fun _ => v2_8_7_6) (by decide)
theorem v3_7_8_5 : Floor4 α 3 7 8 5 2541 :=
  floor4_step 3 7 8 5 2541 0 1934 2102 2101 2081 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_8_5) (fun _ => v3_7_7_5) (fun _ => v3_7_8_4) (fun _ => v2_8_8_5) (by decide)
theorem v3_7_9_4 : Floor4 α 3 7 9 4 2550 :=
  floor4_step 3 7 9 4 2550 0 1945 2101 2120 2091 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_9_4) (fun _ => v3_7_8_4) (fun _ => v3_7_9_3) (fun _ => v2_8_9_4) (by decide)
theorem v3_7_10_3 : Floor4 α 3 7 10 3 2593 :=
  floor4_step 3 7 10 3 2593 0 1986 2120 2187 2131 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_10_3) (fun _ => v3_7_9_3) (fun _ => v3_7_10_2) (fun _ => v2_8_10_3) (by decide)
theorem v3_7_11_2 : Floor4 α 3 7 11 2 2702 :=
  floor4_step 3 7 11 2 2702 0 2086 2187 2348 2230 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_11_2) (fun _ => v3_7_10_2) (fun _ => v3_7_11_1) (fun _ => v2_8_11_2) (by decide)
theorem v3_7_12_1 : Floor4 α 3 7 12 1 2929 :=
  floor4_step 3 7 12 1 2929 0 2293 2348 2679 2433 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_12_1) (fun _ => v3_7_11_1) (fun _ => v3_7_12_0) (fun _ => v2_8_12_1) (by decide)
theorem v3_7_13_0 : Floor4 α 3 7 13 0 3356 :=
  floor4_step 3 7 13 0 3356 0 2679 2679 0 2816 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_13_0) (fun _ => v3_7_12_0) (fun _ => floor_zero _) (fun _ => v2_8_13_0) (by decide)
theorem v3_8_0_12 : Floor4 α 3 8 0 12 3356 :=
  floor4_step 3 8 0 12 3356 0 2679 0 2679 2816 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_0_12) (fun _ => floor_zero _) (fun _ => v3_8_0_11) (fun _ => v2_9_0_12) (by decide)
theorem v3_8_1_11 : Floor4 α 3 8 1 11 2995 :=
  floor4_step 3 8 1 11 2995 0 2348 2679 2407 2490 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_1_11) (fun _ => v3_8_0_11) (fun _ => v3_8_1_10) (fun _ => v2_9_1_11) (by decide)
theorem v3_8_2_10 : Floor4 α 3 8 2 10 2819 :=
  floor4_step 3 8 2 10 2819 0 2187 2407 2289 2331 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_2_10) (fun _ => v3_8_1_10) (fun _ => v3_8_2_9) (fun _ => v2_9_2_10) (by decide)
theorem v3_8_3_9 : Floor4 α 3 8 3 9 2747 :=
  floor4_step 3 8 3 9 2747 0 2120 2289 2252 2265 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_3_9) (fun _ => v3_8_2_9) (fun _ => v3_8_3_8) (fun _ => v2_9_3_9) (by decide)
theorem v3_8_4_8 : Floor4 α 3 8 4 8 2730 :=
  floor4_step 3 8 4 8 2730 0 2101 2252 2251 2248 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_4_8) (fun _ => v3_8_3_8) (fun _ => v3_8_4_7) (fun _ => v2_9_4_8) (by decide)
theorem v3_8_5_7 : Floor4 α 3 8 5 7 2732 :=
  floor4_step 3 8 5 7 2732 0 2102 2251 2258 2248 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_5_7) (fun _ => v3_8_4_7) (fun _ => v3_8_5_6) (fun _ => v2_9_5_7) (by decide)
theorem v3_8_6_6 : Floor4 α 3 8 6 6 2735 :=
  floor4_step 3 8 6 6 2735 0 2104 2258 2258 2250 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_6_6) (fun _ => v3_8_5_6) (fun _ => v3_8_6_5) (fun _ => v2_9_6_6) (by decide)
theorem v3_8_7_5 : Floor4 α 3 8 7 5 2732 :=
  floor4_step 3 8 7 5 2732 0 2102 2258 2251 2248 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_7_5) (fun _ => v3_8_6_5) (fun _ => v3_8_7_4) (fun _ => v2_9_7_5) (by decide)
theorem v3_8_8_4 : Floor4 α 3 8 8 4 2730 :=
  floor4_step 3 8 8 4 2730 0 2101 2251 2252 2248 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_8_4) (fun _ => v3_8_7_4) (fun _ => v3_8_8_3) (fun _ => v2_9_8_4) (by decide)
theorem v3_8_9_3 : Floor4 α 3 8 9 3 2747 :=
  floor4_step 3 8 9 3 2747 0 2120 2252 2289 2265 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_9_3) (fun _ => v3_8_8_3) (fun _ => v3_8_9_2) (fun _ => v2_9_9_3) (by decide)
theorem v3_8_10_2 : Floor4 α 3 8 10 2 2819 :=
  floor4_step 3 8 10 2 2819 0 2187 2289 2407 2331 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_10_2) (fun _ => v3_8_9_2) (fun _ => v3_8_10_1) (fun _ => v2_9_10_2) (by decide)
theorem v3_8_11_1 : Floor4 α 3 8 11 1 2995 :=
  floor4_step 3 8 11 1 2995 0 2348 2407 2679 2490 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_11_1) (fun _ => v3_8_10_1) (fun _ => v3_8_11_0) (fun _ => v2_9_11_1) (by decide)
theorem v3_8_12_0 : Floor4 α 3 8 12 0 3356 :=
  floor4_step 3 8 12 0 3356 0 2679 2679 0 2816 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_12_0) (fun _ => v3_8_11_0) (fun _ => floor_zero _) (fun _ => v2_9_12_0) (by decide)
theorem v4_2_0_16 : Floor4 α 4 2 0 16 3202 :=
  floor4_step 4 2 0 16 3202 0 2545 0 2545 2679 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_0_16) (fun _ => floor_zero _) (fun _ => v4_2_0_15) (fun _ => v3_3_0_16) (by decide)
theorem v4_2_1_15 : Floor4 α 4 2 1 15 2615 :=
  floor4_step 4 2 1 15 2615 0 2032 2545 2065 2164 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_1_15) (fun _ => v4_2_0_15) (fun _ => v4_2_1_14) (fun _ => v3_3_1_15) (by decide)
theorem v4_2_2_14 : Floor4 α 4 2 2 14 2249 :=
  floor4_step 4 2 2 14 2249 0 1717 2065 1777 1847 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_2_14) (fun _ => v4_2_1_14) (fun _ => v4_2_2_13) (fun _ => v3_3_2_14) (by decide)
theorem v4_2_3_13 : Floor4 α 4 2 3 13 2028 :=
  floor4_step 4 2 3 13 2028 0 1527 1777 1611 1655 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_3_13) (fun _ => v4_2_2_13) (fun _ => v4_2_3_12) (fun _ => v3_3_3_13) (by decide)
theorem v4_2_4_12 : Floor4 α 4 2 4 12 1898 :=
  floor4_step 4 2 4 12 1898 0 1414 1611 1520 1543 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_4_12) (fun _ => v4_2_3_12) (fun _ => v4_2_4_11) (fun _ => v3_3_4_12) (by decide)
theorem v4_2_5_11 : Floor4 α 4 2 5 11 1827 :=
  floor4_step 4 2 5 11 1827 0 1351 1520 1474 1480 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_5_11) (fun _ => v4_2_4_11) (fun _ => v4_2_5_10) (fun _ => v3_3_5_11) (by decide)
theorem v4_2_6_10 : Floor4 α 4 2 6 10 1790 :=
  floor4_step 4 2 6 10 1790 0 1318 1474 1453 1446 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_6_10) (fun _ => v4_2_5_10) (fun _ => v4_2_6_9) (fun _ => v3_3_6_10) (by decide)
theorem v4_2_7_9 : Floor4 α 4 2 7 9 1773 :=
  floor4_step 4 2 7 9 1773 0 1302 1453 1446 1430 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_7_9) (fun _ => v4_2_6_9) (fun _ => v4_2_7_8) (fun _ => v3_3_7_9) (by decide)
theorem v4_2_8_8 : Floor4 α 4 2 8 8 1769 :=
  floor4_step 4 2 8 8 1769 0 1298 1446 1446 1426 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_8_8) (fun _ => v4_2_7_8) (fun _ => v4_2_8_7) (fun _ => v3_3_8_8) (by decide)
theorem v4_2_9_7 : Floor4 α 4 2 9 7 1773 :=
  floor4_step 4 2 9 7 1773 0 1302 1446 1453 1430 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_9_7) (fun _ => v4_2_8_7) (fun _ => v4_2_9_6) (fun _ => v3_3_9_7) (by decide)
theorem v4_2_10_6 : Floor4 α 4 2 10 6 1790 :=
  floor4_step 4 2 10 6 1790 0 1318 1453 1474 1446 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_10_6) (fun _ => v4_2_9_6) (fun _ => v4_2_10_5) (fun _ => v3_3_10_6) (by decide)
theorem v4_2_11_5 : Floor4 α 4 2 11 5 1827 :=
  floor4_step 4 2 11 5 1827 0 1351 1474 1520 1480 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_11_5) (fun _ => v4_2_10_5) (fun _ => v4_2_11_4) (fun _ => v3_3_11_5) (by decide)
theorem v4_2_12_4 : Floor4 α 4 2 12 4 1898 :=
  floor4_step 4 2 12 4 1898 0 1414 1520 1611 1543 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_12_4) (fun _ => v4_2_11_4) (fun _ => v4_2_12_3) (fun _ => v3_3_12_4) (by decide)
theorem v4_2_13_3 : Floor4 α 4 2 13 3 2028 :=
  floor4_step 4 2 13 3 2028 0 1527 1611 1777 1655 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_13_3) (fun _ => v4_2_12_3) (fun _ => v4_2_13_2) (fun _ => v3_3_13_3) (by decide)
theorem v4_2_14_2 : Floor4 α 4 2 14 2 2249 :=
  floor4_step 4 2 14 2 2249 0 1717 1777 2065 1847 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_14_2) (fun _ => v4_2_13_2) (fun _ => v4_2_14_1) (fun _ => v3_3_14_2) (by decide)
theorem v4_2_15_1 : Floor4 α 4 2 15 1 2615 :=
  floor4_step 4 2 15 1 2615 0 2032 2065 2545 2164 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_15_1) (fun _ => v4_2_14_1) (fun _ => v4_2_15_0) (fun _ => v3_3_15_1) (by decide)
theorem v4_2_16_0 : Floor4 α 4 2 16 0 3202 :=
  floor4_step 4 2 16 0 3202 0 2545 2545 0 2679 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_16_0) (fun _ => v4_2_15_0) (fun _ => floor_zero _) (fun _ => v3_3_16_0) (by decide)
theorem v4_3_0_15 : Floor4 α 4 3 0 15 3202 :=
  floor4_step 4 3 0 15 3202 0 2545 0 2545 2679 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_0_15) (fun _ => floor_zero _) (fun _ => v4_3_0_14) (fun _ => v3_4_0_15) (by decide)
theorem v4_3_1_14 : Floor4 α 4 3 1 14 2659 :=
  floor4_step 4 3 1 14 2659 0 2065 2545 2106 2200 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_1_14) (fun _ => v4_3_0_14) (fun _ => v4_3_1_13) (fun _ => v3_4_1_14) (by decide)
theorem v4_3_2_13 : Floor4 α 4 3 2 13 2331 :=
  floor4_step 4 3 2 13 2331 0 1777 2106 1854 1912 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_2_13) (fun _ => v4_3_1_13) (fun _ => v4_3_2_12) (fun _ => v3_4_2_13) (by decide)
theorem v4_3_3_12 : Floor4 α 4 3 3 12 2143 :=
  floor4_step 4 3 3 12 2143 0 1611 1854 1719 1747 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_3_12) (fun _ => v4_3_2_12) (fun _ => v4_3_3_11) (fun _ => v3_4_3_12) (by decide)
theorem v4_3_4_11 : Floor4 α 4 3 4 11 2042 :=
  floor4_step 4 3 4 11 2042 0 1520 1719 1653 1657 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_4_11) (fun _ => v4_3_3_11) (fun _ => v4_3_4_10) (fun _ => v3_4_4_11) (by decide)
theorem v4_3_5_10 : Floor4 α 4 3 5 10 1993 :=
  floor4_step 4 3 5 10 1993 0 1474 1653 1625 1612 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_5_10) (fun _ => v4_3_4_10) (fun _ => v4_3_5_9) (fun _ => v3_4_5_10) (by decide)
theorem v4_3_6_9 : Floor4 α 4 3 6 9 1971 :=
  floor4_step 4 3 6 9 1971 0 1453 1625 1616 1591 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_6_9) (fun _ => v4_3_5_9) (fun _ => v4_3_6_8) (fun _ => v3_4_6_9) (by decide)
theorem v4_3_7_8 : Floor4 α 4 3 7 8 1964 :=
  floor4_step 4 3 7 8 1964 0 1446 1616 1614 1583 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_7_8) (fun _ => v4_3_6_8) (fun _ => v4_3_7_7) (fun _ => v3_4_7_8) (by decide)
theorem v4_3_8_7 : Floor4 α 4 3 8 7 1964 :=
  floor4_step 4 3 8 7 1964 0 1446 1614 1616 1583 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_8_7) (fun _ => v4_3_7_7) (fun _ => v4_3_8_6) (fun _ => v3_4_8_7) (by decide)
theorem v4_3_9_6 : Floor4 α 4 3 9 6 1971 :=
  floor4_step 4 3 9 6 1971 0 1453 1616 1625 1591 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_9_6) (fun _ => v4_3_8_6) (fun _ => v4_3_9_5) (fun _ => v3_4_9_6) (by decide)
theorem v4_3_10_5 : Floor4 α 4 3 10 5 1993 :=
  floor4_step 4 3 10 5 1993 0 1474 1625 1653 1612 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_10_5) (fun _ => v4_3_9_5) (fun _ => v4_3_10_4) (fun _ => v3_4_10_5) (by decide)
theorem v4_3_11_4 : Floor4 α 4 3 11 4 2042 :=
  floor4_step 4 3 11 4 2042 0 1520 1653 1719 1657 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_11_4) (fun _ => v4_3_10_4) (fun _ => v4_3_11_3) (fun _ => v3_4_11_4) (by decide)
theorem v4_3_12_3 : Floor4 α 4 3 12 3 2143 :=
  floor4_step 4 3 12 3 2143 0 1611 1719 1854 1747 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_12_3) (fun _ => v4_3_11_3) (fun _ => v4_3_12_2) (fun _ => v3_4_12_3) (by decide)
theorem v4_3_13_2 : Floor4 α 4 3 13 2 2331 :=
  floor4_step 4 3 13 2 2331 0 1777 1854 2106 1912 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_13_2) (fun _ => v4_3_12_2) (fun _ => v4_3_13_1) (fun _ => v3_4_13_2) (by decide)
theorem v4_3_14_1 : Floor4 α 4 3 14 1 2659 :=
  floor4_step 4 3 14 1 2659 0 2065 2106 2545 2200 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_14_1) (fun _ => v4_3_13_1) (fun _ => v4_3_14_0) (fun _ => v3_4_14_1) (by decide)
theorem v4_3_15_0 : Floor4 α 4 3 15 0 3202 :=
  floor4_step 4 3 15 0 3202 0 2545 2545 0 2679 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_15_0) (fun _ => v4_3_14_0) (fun _ => floor_zero _) (fun _ => v3_4_15_0) (by decide)
theorem v4_4_0_14 : Floor4 α 4 4 0 14 3202 :=
  floor4_step 4 4 0 14 3202 0 2545 0 2545 2679 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_0_14) (fun _ => floor_zero _) (fun _ => v4_4_0_13) (fun _ => v3_5_0_14) (by decide)
theorem v4_4_1_13 : Floor4 α 4 4 1 13 2710 :=
  floor4_step 4 4 1 13 2710 0 2106 2545 2153 2242 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_1_13) (fun _ => v4_4_0_13) (fun _ => v4_4_1_12) (fun _ => v3_5_1_13) (by decide)
theorem v4_4_2_12 : Floor4 α 4 4 2 12 2429 :=
  floor4_step 4 4 2 12 2429 0 1854 2153 1944 1993 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_2_12) (fun _ => v4_4_1_12) (fun _ => v4_4_2_11) (fun _ => v3_5_2_12) (by decide)
theorem v4_4_3_11 : Floor4 α 4 4 3 11 2279 :=
  floor4_step 4 4 3 11 2279 0 1719 1944 1843 1859 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_3_11) (fun _ => v4_4_2_11) (fun _ => v4_4_3_10) (fun _ => v3_5_3_11) (by decide)
theorem v4_4_4_10 : Floor4 α 4 4 4 10 2208 :=
  floor4_step 4 4 4 10 2208 0 1653 1843 1802 1794 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_4_10) (fun _ => v4_4_3_10) (fun _ => v4_4_4_9) (fun _ => v3_5_4_10) (by decide)
theorem v4_4_5_9 : Floor4 α 4 4 5 9 2179 :=
  floor4_step 4 4 5 9 2179 0 1625 1802 1790 1767 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_5_9) (fun _ => v4_4_4_9) (fun _ => v4_4_5_8) (fun _ => v3_5_5_9) (by decide)
theorem v4_4_6_8 : Floor4 α 4 4 6 8 2171 :=
  floor4_step 4 4 6 8 2171 0 1616 1790 1789 1757 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_6_8) (fun _ => v4_4_5_8) (fun _ => v4_4_6_7) (fun _ => v3_5_6_8) (by decide)
theorem v4_4_7_7 : Floor4 α 4 4 7 7 2169 :=
  floor4_step 4 4 7 7 2169 0 1614 1789 1789 1755 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_7_7) (fun _ => v4_4_6_7) (fun _ => v4_4_7_6) (fun _ => v3_5_7_7) (by decide)
theorem v4_4_8_6 : Floor4 α 4 4 8 6 2171 :=
  floor4_step 4 4 8 6 2171 0 1616 1789 1790 1757 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_8_6) (fun _ => v4_4_7_6) (fun _ => v4_4_8_5) (fun _ => v3_5_8_6) (by decide)
theorem v4_4_9_5 : Floor4 α 4 4 9 5 2179 :=
  floor4_step 4 4 9 5 2179 0 1625 1790 1802 1767 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_9_5) (fun _ => v4_4_8_5) (fun _ => v4_4_9_4) (fun _ => v3_5_9_5) (by decide)
theorem v4_4_10_4 : Floor4 α 4 4 10 4 2208 :=
  floor4_step 4 4 10 4 2208 0 1653 1802 1843 1794 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_10_4) (fun _ => v4_4_9_4) (fun _ => v4_4_10_3) (fun _ => v3_5_10_4) (by decide)
theorem v4_4_11_3 : Floor4 α 4 4 11 3 2279 :=
  floor4_step 4 4 11 3 2279 0 1719 1843 1944 1859 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_11_3) (fun _ => v4_4_10_3) (fun _ => v4_4_11_2) (fun _ => v3_5_11_3) (by decide)
theorem v4_4_12_2 : Floor4 α 4 4 12 2 2429 :=
  floor4_step 4 4 12 2 2429 0 1854 1944 2153 1993 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_12_2) (fun _ => v4_4_11_2) (fun _ => v4_4_12_1) (fun _ => v3_5_12_2) (by decide)
theorem v4_4_13_1 : Floor4 α 4 4 13 1 2710 :=
  floor4_step 4 4 13 1 2710 0 2106 2153 2545 2242 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_13_1) (fun _ => v4_4_12_1) (fun _ => v4_4_13_0) (fun _ => v3_5_13_1) (by decide)
theorem v4_4_14_0 : Floor4 α 4 4 14 0 3202 :=
  floor4_step 4 4 14 0 3202 0 2545 2545 0 2679 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_14_0) (fun _ => v4_4_13_0) (fun _ => floor_zero _) (fun _ => v3_5_14_0) (by decide)
theorem v4_5_0_13 : Floor4 α 4 5 0 13 3202 :=
  floor4_step 4 5 0 13 3202 0 2545 0 2545 2679 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_0_13) (fun _ => floor_zero _) (fun _ => v4_5_0_12) (fun _ => v3_6_0_13) (by decide)
theorem v4_5_1_12 : Floor4 α 4 5 1 12 2770 :=
  floor4_step 4 5 1 12 2770 0 2153 2545 2208 2293 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_1_12) (fun _ => v4_5_0_12) (fun _ => v4_5_1_11) (fun _ => v3_6_1_12) (by decide)
theorem v4_5_2_11 : Floor4 α 4 5 2 11 2539 :=
  floor4_step 4 5 2 11 2539 0 1944 2208 2044 2086 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_2_11) (fun _ => v4_5_1_11) (fun _ => v4_5_2_10) (fun _ => v3_6_2_11) (by decide)
theorem v4_5_3_10 : Floor4 α 4 5 3 10 2428 :=
  floor4_step 4 5 3 10 2428 0 1843 2044 1975 1986 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_3_10) (fun _ => v4_5_2_10) (fun _ => v4_5_3_9) (fun _ => v3_6_3_10) (by decide)
theorem v4_5_4_9 : Floor4 α 4 5 4 9 2385 :=
  floor4_step 4 5 4 9 2385 0 1802 1975 1957 1945 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_4_9) (fun _ => v4_5_3_9) (fun _ => v4_5_4_8) (fun _ => v3_6_4_9) (by decide)
theorem v4_5_5_8 : Floor4 α 4 5 5 8 2375 :=
  floor4_step 4 5 5 8 2375 0 1790 1957 1958 1934 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_5_8) (fun _ => v4_5_4_8) (fun _ => v4_5_5_7) (fun _ => v3_6_5_8) (by decide)
theorem v4_5_6_7 : Floor4 α 4 5 6 7 2376 :=
  floor4_step 4 5 6 7 2376 0 1789 1958 1960 1933 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_6_7) (fun _ => v4_5_5_7) (fun _ => v4_5_6_6) (fun _ => v3_6_6_7) (by decide)
theorem v4_5_7_6 : Floor4 α 4 5 7 6 2376 :=
  floor4_step 4 5 7 6 2376 0 1789 1960 1958 1933 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_7_6) (fun _ => v4_5_6_6) (fun _ => v4_5_7_5) (fun _ => v3_6_7_6) (by decide)
theorem v4_5_8_5 : Floor4 α 4 5 8 5 2375 :=
  floor4_step 4 5 8 5 2375 0 1790 1958 1957 1934 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_8_5) (fun _ => v4_5_7_5) (fun _ => v4_5_8_4) (fun _ => v3_6_8_5) (by decide)
theorem v4_5_9_4 : Floor4 α 4 5 9 4 2385 :=
  floor4_step 4 5 9 4 2385 0 1802 1957 1975 1945 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_9_4) (fun _ => v4_5_8_4) (fun _ => v4_5_9_3) (fun _ => v3_6_9_4) (by decide)
theorem v4_5_10_3 : Floor4 α 4 5 10 3 2428 :=
  floor4_step 4 5 10 3 2428 0 1843 1975 2044 1986 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_10_3) (fun _ => v4_5_9_3) (fun _ => v4_5_10_2) (fun _ => v3_6_10_3) (by decide)
theorem v4_5_11_2 : Floor4 α 4 5 11 2 2539 :=
  floor4_step 4 5 11 2 2539 0 1944 2044 2208 2086 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_11_2) (fun _ => v4_5_10_2) (fun _ => v4_5_11_1) (fun _ => v3_6_11_2) (by decide)
theorem v4_5_12_1 : Floor4 α 4 5 12 1 2770 :=
  floor4_step 4 5 12 1 2770 0 2153 2208 2545 2293 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_12_1) (fun _ => v4_5_11_1) (fun _ => v4_5_12_0) (fun _ => v3_6_12_1) (by decide)
theorem v4_5_13_0 : Floor4 α 4 5 13 0 3202 :=
  floor4_step 4 5 13 0 3202 0 2545 2545 0 2679 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_13_0) (fun _ => v4_5_12_0) (fun _ => floor_zero _) (fun _ => v3_6_13_0) (by decide)
theorem v4_6_0_12 : Floor4 α 4 6 0 12 3202 :=
  floor4_step 4 6 0 12 3202 0 2545 0 2545 2679 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_0_12) (fun _ => floor_zero _) (fun _ => v4_6_0_11) (fun _ => v3_7_0_12) (by decide)
theorem v4_6_1_11 : Floor4 α 4 6 1 11 2834 :=
  floor4_step 4 6 1 11 2834 0 2208 2545 2266 2348 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_1_11) (fun _ => v4_6_0_11) (fun _ => v4_6_1_10) (fun _ => v3_7_1_11) (by decide)
theorem v4_6_2_10 : Floor4 α 4 6 2 10 2655 :=
  floor4_step 4 6 2 10 2655 0 2044 2266 2146 2187 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_2_10) (fun _ => v4_6_1_10) (fun _ => v4_6_2_9) (fun _ => v3_7_2_10) (by decide)
theorem v4_6_3_9 : Floor4 α 4 6 3 9 2583 :=
  floor4_step 4 6 3 9 2583 0 1975 2146 2109 2120 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_3_9) (fun _ => v4_6_2_9) (fun _ => v4_6_3_8) (fun _ => v3_7_3_9) (by decide)
theorem v4_6_4_8 : Floor4 α 4 6 4 8 2565 :=
  floor4_step 4 6 4 8 2565 0 1957 2109 2108 2101 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_4_8) (fun _ => v4_6_3_8) (fun _ => v4_6_4_7) (fun _ => v3_7_4_8) (by decide)
theorem v4_6_5_7 : Floor4 α 4 6 5 7 2568 :=
  floor4_step 4 6 5 7 2568 0 1958 2108 2115 2102 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_5_7) (fun _ => v4_6_4_7) (fun _ => v4_6_5_6) (fun _ => v3_7_5_7) (by decide)
theorem v4_6_6_6 : Floor4 α 4 6 6 6 2571 :=
  floor4_step 4 6 6 6 2571 0 1960 2115 2115 2104 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_6_6) (fun _ => v4_6_5_6) (fun _ => v4_6_6_5) (fun _ => v3_7_6_6) (by decide)
theorem v4_6_7_5 : Floor4 α 4 6 7 5 2568 :=
  floor4_step 4 6 7 5 2568 0 1958 2115 2108 2102 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_7_5) (fun _ => v4_6_6_5) (fun _ => v4_6_7_4) (fun _ => v3_7_7_5) (by decide)
theorem v4_6_8_4 : Floor4 α 4 6 8 4 2565 :=
  floor4_step 4 6 8 4 2565 0 1957 2108 2109 2101 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_8_4) (fun _ => v4_6_7_4) (fun _ => v4_6_8_3) (fun _ => v3_7_8_4) (by decide)
theorem v4_6_9_3 : Floor4 α 4 6 9 3 2583 :=
  floor4_step 4 6 9 3 2583 0 1975 2109 2146 2120 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_9_3) (fun _ => v4_6_8_3) (fun _ => v4_6_9_2) (fun _ => v3_7_9_3) (by decide)
theorem v4_6_10_2 : Floor4 α 4 6 10 2 2655 :=
  floor4_step 4 6 10 2 2655 0 2044 2146 2266 2187 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_10_2) (fun _ => v4_6_9_2) (fun _ => v4_6_10_1) (fun _ => v3_7_10_2) (by decide)
theorem v4_6_11_1 : Floor4 α 4 6 11 1 2834 :=
  floor4_step 4 6 11 1 2834 0 2208 2266 2545 2348 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_11_1) (fun _ => v4_6_10_1) (fun _ => v4_6_11_0) (fun _ => v3_7_11_1) (by decide)
theorem v4_6_12_0 : Floor4 α 4 6 12 0 3202 :=
  floor4_step 4 6 12 0 3202 0 2545 2545 0 2679 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_12_0) (fun _ => v4_6_11_0) (fun _ => floor_zero _) (fun _ => v3_7_12_0) (by decide)
theorem v4_7_0_11 : Floor4 α 4 7 0 11 3202 :=
  floor4_step 4 7 0 11 3202 0 2545 0 2545 2679 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_6_0_11) (fun _ => floor_zero _) (fun _ => v4_7_0_10) (fun _ => v3_8_0_11) (by decide)
theorem v4_7_1_10 : Floor4 α 4 7 1 10 2901 :=
  floor4_step 4 7 1 10 2901 0 2266 2545 2325 2407 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_6_1_10) (fun _ => v4_7_0_10) (fun _ => v4_7_1_9) (fun _ => v3_8_1_10) (by decide)
theorem v4_7_2_9 : Floor4 α 4 7 2 9 2772 :=
  floor4_step 4 7 2 9 2772 0 2146 2325 2246 2289 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_6_2_9) (fun _ => v4_7_1_9) (fun _ => v4_7_2_8) (fun _ => v3_8_2_9) (by decide)
theorem v4_7_3_8 : Floor4 α 4 7 3 8 2733 :=
  floor4_step 4 7 3 8 2733 0 2109 2246 2234 2252 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_6_3_8) (fun _ => v4_7_2_8) (fun _ => v4_7_3_7) (fun _ => v3_8_3_8) (by decide)
theorem v4_7_4_7 : Floor4 α 4 7 4 7 2734 :=
  floor4_step 4 7 4 7 2734 0 2108 2234 2244 2251 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_6_4_7) (fun _ => v4_7_3_7) (fun _ => v4_7_4_6) (fun _ => v3_8_4_7) (by decide)
theorem v4_7_5_6 : Floor4 α 4 7 5 6 2743 :=
  floor4_step 4 7 5 6 2743 0 2115 2244 2250 2258 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_6_5_6) (fun _ => v4_7_4_6) (fun _ => v4_7_5_5) (fun _ => v3_8_5_6) (by decide)
theorem v4_7_6_5 : Floor4 α 4 7 6 5 2743 :=
  floor4_step 4 7 6 5 2743 0 2115 2250 2244 2258 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_6_6_5) (fun _ => v4_7_5_5) (fun _ => v4_7_6_4) (fun _ => v3_8_6_5) (by decide)
theorem v4_7_7_4 : Floor4 α 4 7 7 4 2734 :=
  floor4_step 4 7 7 4 2734 0 2108 2244 2234 2251 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_6_7_4) (fun _ => v4_7_6_4) (fun _ => v4_7_7_3) (fun _ => v3_8_7_4) (by decide)
theorem v4_7_8_3 : Floor4 α 4 7 8 3 2733 :=
  floor4_step 4 7 8 3 2733 0 2109 2234 2246 2252 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_6_8_3) (fun _ => v4_7_7_3) (fun _ => v4_7_8_2) (fun _ => v3_8_8_3) (by decide)
theorem v4_7_9_2 : Floor4 α 4 7 9 2 2772 :=
  floor4_step 4 7 9 2 2772 0 2146 2246 2325 2289 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_6_9_2) (fun _ => v4_7_8_2) (fun _ => v4_7_9_1) (fun _ => v3_8_9_2) (by decide)
theorem v4_7_10_1 : Floor4 α 4 7 10 1 2901 :=
  floor4_step 4 7 10 1 2901 0 2266 2325 2545 2407 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_6_10_1) (fun _ => v4_7_9_1) (fun _ => v4_7_10_0) (fun _ => v3_8_10_1) (by decide)
theorem v4_7_11_0 : Floor4 α 4 7 11 0 3202 :=
  floor4_step 4 7 11 0 3202 0 2545 2545 0 2679 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_6_11_0) (fun _ => v4_7_10_0) (fun _ => floor_zero _) (fun _ => v3_8_11_0) (by decide)
theorem v4_8_0_10 : Floor4 α 4 8 0 10 3202 :=
  floor4_step 4 8 0 10 3202 0 2545 0 2545 2679 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_7_0_10) (fun _ => floor_zero _) (fun _ => v4_8_0_9) (fun _ => v3_9_0_10) (by decide)
theorem v4_8_1_9 : Floor4 α 4 8 1 9 2966 :=
  floor4_step 4 8 1 9 2966 0 2325 2545 2380 2465 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_7_1_9) (fun _ => v4_8_0_9) (fun _ => v4_8_1_8) (fun _ => v3_9_1_9) (by decide)
theorem v4_8_2_8 : Floor4 α 4 8 2 8 2883 :=
  floor4_step 4 8 2 8 2883 0 2246 2380 2337 2388 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_7_2_8) (fun _ => v4_8_1_8) (fun _ => v4_8_2_7) (fun _ => v3_9_2_8) (by decide)
theorem v4_8_3_7 : Floor4 α 4 8 3 7 2871 :=
  floor4_step 4 8 3 7 2871 0 2234 2337 2343 2375 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_7_3_7) (fun _ => v4_8_2_7) (fun _ => v4_8_3_6) (fun _ => v3_9_3_7) (by decide)
theorem v4_8_4_6 : Floor4 α 4 8 4 6 2883 :=
  floor4_step 4 8 4 6 2883 0 2244 2343 2356 2385 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_7_4_6) (fun _ => v4_8_3_6) (fun _ => v4_8_4_5) (fun _ => v3_9_4_6) (by decide)
theorem v4_8_5_5 : Floor4 α 4 8 5 5 2890 :=
  floor4_step 4 8 5 5 2890 0 2250 2356 2356 2391 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_7_5_5) (fun _ => v4_8_4_5) (fun _ => v4_8_5_4) (fun _ => v3_9_5_5) (by decide)
theorem v4_8_6_4 : Floor4 α 4 8 6 4 2883 :=
  floor4_step 4 8 6 4 2883 0 2244 2356 2343 2385 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_7_6_4) (fun _ => v4_8_5_4) (fun _ => v4_8_6_3) (fun _ => v3_9_6_4) (by decide)
theorem v4_8_7_3 : Floor4 α 4 8 7 3 2871 :=
  floor4_step 4 8 7 3 2871 0 2234 2343 2337 2375 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_7_7_3) (fun _ => v4_8_6_3) (fun _ => v4_8_7_2) (fun _ => v3_9_7_3) (by decide)
theorem v4_8_8_2 : Floor4 α 4 8 8 2 2883 :=
  floor4_step 4 8 8 2 2883 0 2246 2337 2380 2388 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_7_8_2) (fun _ => v4_8_7_2) (fun _ => v4_8_8_1) (fun _ => v3_9_8_2) (by decide)
theorem v4_8_9_1 : Floor4 α 4 8 9 1 2966 :=
  floor4_step 4 8 9 1 2966 0 2325 2380 2545 2465 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_7_9_1) (fun _ => v4_8_8_1) (fun _ => v4_8_9_0) (fun _ => v3_9_9_1) (by decide)
theorem v4_8_10_0 : Floor4 α 4 8 10 0 3202 :=
  floor4_step 4 8 10 0 3202 0 2545 2545 0 2679 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_7_10_0) (fun _ => v4_8_9_0) (fun _ => floor_zero _) (fun _ => v3_9_10_0) (by decide)
theorem v5_2_0_14 : Floor4 α 5 2 0 14 3050 :=
  floor4_step 5 2 0 14 3050 0 2412 0 2412 2545 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_0_14) (fun _ => floor_zero _) (fun _ => v5_2_0_13) (fun _ => v4_3_0_14) (by decide)
theorem v5_2_1_13 : Floor4 α 5 2 1 13 2555 :=
  floor4_step 5 2 1 13 2555 0 1972 2412 2017 2106 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_1_13) (fun _ => v5_2_0_13) (fun _ => v5_2_1_12) (fun _ => v4_3_1_13) (by decide)
theorem v5_2_2_12 : Floor4 α 5 2 2 12 2270 :=
  floor4_step 5 2 2 12 2270 0 1717 2017 1804 1854 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_2_12) (fun _ => v5_2_1_12) (fun _ => v5_2_2_11) (fun _ => v4_3_2_12) (by decide)
theorem v5_2_3_11 : Floor4 α 5 2 3 11 2118 :=
  floor4_step 5 2 3 11 2118 0 1580 1804 1701 1719 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_3_11) (fun _ => v5_2_2_11) (fun _ => v5_2_3_10) (fun _ => v4_3_3_11) (by decide)
theorem v5_2_4_10 : Floor4 α 5 2 4 10 2046 :=
  floor4_step 5 2 4 10 2046 0 1513 1701 1660 1653 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_4_10) (fun _ => v5_2_3_10) (fun _ => v5_2_4_9) (fun _ => v4_3_4_10) (by decide)
theorem v5_2_5_9 : Floor4 α 5 2 5 9 2017 :=
  floor4_step 5 2 5 9 2017 0 1485 1660 1648 1625 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_5_9) (fun _ => v5_2_4_9) (fun _ => v5_2_5_8) (fun _ => v4_3_5_9) (by decide)
theorem v5_2_6_8 : Floor4 α 5 2 6 8 2009 :=
  floor4_step 5 2 6 8 2009 0 1476 1648 1647 1616 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_6_8) (fun _ => v5_2_5_8) (fun _ => v5_2_6_7) (fun _ => v4_3_6_8) (by decide)
theorem v5_2_7_7 : Floor4 α 5 2 7 7 2007 :=
  floor4_step 5 2 7 7 2007 0 1474 1647 1647 1614 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_7_7) (fun _ => v5_2_6_7) (fun _ => v5_2_7_6) (fun _ => v4_3_7_7) (by decide)
theorem v5_2_8_6 : Floor4 α 5 2 8 6 2009 :=
  floor4_step 5 2 8 6 2009 0 1476 1647 1648 1616 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_8_6) (fun _ => v5_2_7_6) (fun _ => v5_2_8_5) (fun _ => v4_3_8_6) (by decide)
theorem v5_2_9_5 : Floor4 α 5 2 9 5 2017 :=
  floor4_step 5 2 9 5 2017 0 1485 1648 1660 1625 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_9_5) (fun _ => v5_2_8_5) (fun _ => v5_2_9_4) (fun _ => v4_3_9_5) (by decide)
theorem v5_2_10_4 : Floor4 α 5 2 10 4 2046 :=
  floor4_step 5 2 10 4 2046 0 1513 1660 1701 1653 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_10_4) (fun _ => v5_2_9_4) (fun _ => v5_2_10_3) (fun _ => v4_3_10_4) (by decide)
theorem v5_2_11_3 : Floor4 α 5 2 11 3 2118 :=
  floor4_step 5 2 11 3 2118 0 1580 1701 1804 1719 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_11_3) (fun _ => v5_2_10_3) (fun _ => v5_2_11_2) (fun _ => v4_3_11_3) (by decide)
theorem v5_2_12_2 : Floor4 α 5 2 12 2 2270 :=
  floor4_step 5 2 12 2 2270 0 1717 1804 2017 1854 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_12_2) (fun _ => v5_2_11_2) (fun _ => v5_2_12_1) (fun _ => v4_3_12_2) (by decide)
theorem v5_2_13_1 : Floor4 α 5 2 13 1 2555 :=
  floor4_step 5 2 13 1 2555 0 1972 2017 2412 2106 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_13_1) (fun _ => v5_2_12_1) (fun _ => v5_2_13_0) (fun _ => v4_3_13_1) (by decide)
theorem v5_2_14_0 : Floor4 α 5 2 14 0 3050 :=
  floor4_step 5 2 14 0 3050 0 2412 2412 0 2545 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_14_0) (fun _ => v5_2_13_0) (fun _ => floor_zero _) (fun _ => v4_3_14_0) (by decide)
theorem v5_3_0_13 : Floor4 α 5 3 0 13 3050 :=
  floor4_step 5 3 0 13 3050 0 2412 0 2412 2545 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_0_13) (fun _ => floor_zero _) (fun _ => v5_3_0_12) (fun _ => v4_4_0_13) (by decide)
theorem v5_3_1_12 : Floor4 α 5 3 1 12 2611 :=
  floor4_step 5 3 1 12 2611 0 2017 2412 2069 2153 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_1_12) (fun _ => v5_3_0_12) (fun _ => v5_3_1_11) (fun _ => v4_4_1_12) (by decide)
theorem v5_3_2_11 : Floor4 α 5 3 2 11 2377 :=
  floor4_step 5 3 2 11 2377 0 1804 2069 1902 1944 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_2_11) (fun _ => v5_3_1_11) (fun _ => v5_3_2_10) (fun _ => v4_4_2_11) (by decide)
theorem v5_3_3_10 : Floor4 α 5 3 3 10 2266 :=
  floor4_step 5 3 3 10 2266 0 1701 1902 1833 1843 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_3_10) (fun _ => v5_3_2_10) (fun _ => v5_3_3_9) (fun _ => v4_4_3_10) (by decide)
theorem v5_3_4_9 : Floor4 α 5 3 4 9 2223 :=
  floor4_step 5 3 4 9 2223 0 1660 1833 1815 1802 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_4_9) (fun _ => v5_3_3_9) (fun _ => v5_3_4_8) (fun _ => v4_4_4_9) (by decide)
theorem v5_3_5_8 : Floor4 α 5 3 5 8 2211 :=
  floor4_step 5 3 5 8 2211 0 1648 1815 1814 1790 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_5_8) (fun _ => v5_3_4_8) (fun _ => v5_3_5_7) (fun _ => v4_4_5_8) (by decide)
theorem v5_3_6_7 : Floor4 α 5 3 6 7 2212 :=
  floor4_step 5 3 6 7 2212 0 1647 1814 1817 1789 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_6_7) (fun _ => v5_3_5_7) (fun _ => v5_3_6_6) (fun _ => v4_4_6_7) (by decide)
theorem v5_3_7_6 : Floor4 α 5 3 7 6 2212 :=
  floor4_step 5 3 7 6 2212 0 1647 1817 1814 1789 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_7_6) (fun _ => v5_3_6_6) (fun _ => v5_3_7_5) (fun _ => v4_4_7_6) (by decide)
theorem v5_3_8_5 : Floor4 α 5 3 8 5 2211 :=
  floor4_step 5 3 8 5 2211 0 1648 1814 1815 1790 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_8_5) (fun _ => v5_3_7_5) (fun _ => v5_3_8_4) (fun _ => v4_4_8_5) (by decide)
theorem v5_3_9_4 : Floor4 α 5 3 9 4 2223 :=
  floor4_step 5 3 9 4 2223 0 1660 1815 1833 1802 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_9_4) (fun _ => v5_3_8_4) (fun _ => v5_3_9_3) (fun _ => v4_4_9_4) (by decide)
theorem v5_3_10_3 : Floor4 α 5 3 10 3 2266 :=
  floor4_step 5 3 10 3 2266 0 1701 1833 1902 1843 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_10_3) (fun _ => v5_3_9_3) (fun _ => v5_3_10_2) (fun _ => v4_4_10_3) (by decide)
theorem v5_3_11_2 : Floor4 α 5 3 11 2 2377 :=
  floor4_step 5 3 11 2 2377 0 1804 1902 2069 1944 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_11_2) (fun _ => v5_3_10_2) (fun _ => v5_3_11_1) (fun _ => v4_4_11_2) (by decide)
theorem v5_3_12_1 : Floor4 α 5 3 12 1 2611 :=
  floor4_step 5 3 12 1 2611 0 2017 2069 2412 2153 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_12_1) (fun _ => v5_3_11_1) (fun _ => v5_3_12_0) (fun _ => v4_4_12_1) (by decide)
theorem v5_3_13_0 : Floor4 α 5 3 13 0 3050 :=
  floor4_step 5 3 13 0 3050 0 2412 2412 0 2545 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_13_0) (fun _ => v5_3_12_0) (fun _ => floor_zero _) (fun _ => v4_4_13_0) (by decide)
theorem v5_4_0_12 : Floor4 α 5 4 0 12 3050 :=
  floor4_step 5 4 0 12 3050 0 2412 0 2412 2545 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_0_12) (fun _ => floor_zero _) (fun _ => v5_4_0_11) (fun _ => v4_5_0_12) (by decide)
theorem v5_4_1_11 : Floor4 α 5 4 1 11 2675 :=
  floor4_step 5 4 1 11 2675 0 2069 2412 2127 2208 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_1_11) (fun _ => v5_4_0_11) (fun _ => v5_4_1_10) (fun _ => v4_5_1_11) (by decide)
theorem v5_4_2_10 : Floor4 α 5 4 2 10 2493 :=
  floor4_step 5 4 2 10 2493 0 1902 2127 2004 2044 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_2_10) (fun _ => v5_4_1_10) (fun _ => v5_4_2_9) (fun _ => v4_5_2_10) (by decide)
theorem v5_4_3_9 : Floor4 α 5 4 3 9 2419 :=
  floor4_step 5 4 3 9 2419 0 1833 2004 1966 1975 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_3_9) (fun _ => v5_4_2_9) (fun _ => v5_4_3_8) (fun _ => v4_5_3_9) (by decide)
theorem v5_4_4_8 : Floor4 α 5 4 4 8 2402 :=
  floor4_step 5 4 4 8 2402 0 1815 1966 1966 1957 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_4_8) (fun _ => v5_4_3_8) (fun _ => v5_4_4_7) (fun _ => v4_5_4_8) (by decide)
theorem v5_4_5_7 : Floor4 α 5 4 5 7 2404 :=
  floor4_step 5 4 5 7 2404 0 1814 1966 1973 1958 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_5_7) (fun _ => v5_4_4_7) (fun _ => v5_4_5_6) (fun _ => v4_5_5_7) (by decide)
theorem v5_4_6_6 : Floor4 α 5 4 6 6 2407 :=
  floor4_step 5 4 6 6 2407 0 1817 1973 1973 1960 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_6_6) (fun _ => v5_4_5_6) (fun _ => v5_4_6_5) (fun _ => v4_5_6_6) (by decide)
theorem v5_4_7_5 : Floor4 α 5 4 7 5 2404 :=
  floor4_step 5 4 7 5 2404 0 1814 1973 1966 1958 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_7_5) (fun _ => v5_4_6_5) (fun _ => v5_4_7_4) (fun _ => v4_5_7_5) (by decide)
theorem v5_4_8_4 : Floor4 α 5 4 8 4 2402 :=
  floor4_step 5 4 8 4 2402 0 1815 1966 1966 1957 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_8_4) (fun _ => v5_4_7_4) (fun _ => v5_4_8_3) (fun _ => v4_5_8_4) (by decide)
theorem v5_4_9_3 : Floor4 α 5 4 9 3 2419 :=
  floor4_step 5 4 9 3 2419 0 1833 1966 2004 1975 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_9_3) (fun _ => v5_4_8_3) (fun _ => v5_4_9_2) (fun _ => v4_5_9_3) (by decide)
theorem v5_4_10_2 : Floor4 α 5 4 10 2 2493 :=
  floor4_step 5 4 10 2 2493 0 1902 2004 2127 2044 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_10_2) (fun _ => v5_4_9_2) (fun _ => v5_4_10_1) (fun _ => v4_5_10_2) (by decide)
theorem v5_4_11_1 : Floor4 α 5 4 11 1 2675 :=
  floor4_step 5 4 11 1 2675 0 2069 2127 2412 2208 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_11_1) (fun _ => v5_4_10_1) (fun _ => v5_4_11_0) (fun _ => v4_5_11_1) (by decide)
theorem v5_4_12_0 : Floor4 α 5 4 12 0 3050 :=
  floor4_step 5 4 12 0 3050 0 2412 2412 0 2545 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_12_0) (fun _ => v5_4_11_0) (fun _ => floor_zero _) (fun _ => v4_5_12_0) (by decide)
theorem v5_5_0_11 : Floor4 α 5 5 0 11 3050 :=
  floor4_step 5 5 0 11 3050 0 2412 0 2412 2545 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_0_11) (fun _ => floor_zero _) (fun _ => v5_5_0_10) (fun _ => v4_6_0_11) (by decide)
theorem v5_5_1_10 : Floor4 α 5 5 1 10 2741 :=
  floor4_step 5 5 1 10 2741 0 2127 2412 2185 2266 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_1_10) (fun _ => v5_5_0_10) (fun _ => v5_5_1_9) (fun _ => v4_6_1_10) (by decide)
theorem v5_5_2_9 : Floor4 α 5 5 2 9 2610 :=
  floor4_step 5 5 2 9 2610 0 2004 2185 2105 2146 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_2_9) (fun _ => v5_5_1_9) (fun _ => v5_5_2_8) (fun _ => v4_6_2_9) (by decide)
theorem v5_5_3_8 : Floor4 α 5 5 3 8 2571 :=
  floor4_step 5 5 3 8 2571 0 1966 2105 2093 2109 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_3_8) (fun _ => v5_5_2_8) (fun _ => v5_5_3_7) (fun _ => v4_6_3_8) (by decide)
theorem v5_5_4_7 : Floor4 α 5 5 4 7 2572 :=
  floor4_step 5 5 4 7 2572 0 1966 2093 2103 2108 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_4_7) (fun _ => v5_5_3_7) (fun _ => v5_5_4_6) (fun _ => v4_6_4_7) (by decide)
theorem v5_5_5_6 : Floor4 α 5 5 5 6 2581 :=
  floor4_step 5 5 5 6 2581 0 1973 2103 2110 2115 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_5_6) (fun _ => v5_5_4_6) (fun _ => v5_5_5_5) (fun _ => v4_6_5_6) (by decide)
theorem v5_5_6_5 : Floor4 α 5 5 6 5 2581 :=
  floor4_step 5 5 6 5 2581 0 1973 2110 2103 2115 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_6_5) (fun _ => v5_5_5_5) (fun _ => v5_5_6_4) (fun _ => v4_6_6_5) (by decide)
theorem v5_5_7_4 : Floor4 α 5 5 7 4 2572 :=
  floor4_step 5 5 7 4 2572 0 1966 2103 2093 2108 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_7_4) (fun _ => v5_5_6_4) (fun _ => v5_5_7_3) (fun _ => v4_6_7_4) (by decide)
theorem v5_5_8_3 : Floor4 α 5 5 8 3 2571 :=
  floor4_step 5 5 8 3 2571 0 1966 2093 2105 2109 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_8_3) (fun _ => v5_5_7_3) (fun _ => v5_5_8_2) (fun _ => v4_6_8_3) (by decide)
theorem v5_5_9_2 : Floor4 α 5 5 9 2 2610 :=
  floor4_step 5 5 9 2 2610 0 2004 2105 2185 2146 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_9_2) (fun _ => v5_5_8_2) (fun _ => v5_5_9_1) (fun _ => v4_6_9_2) (by decide)
theorem v5_5_10_1 : Floor4 α 5 5 10 1 2741 :=
  floor4_step 5 5 10 1 2741 0 2127 2185 2412 2266 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_10_1) (fun _ => v5_5_9_1) (fun _ => v5_5_10_0) (fun _ => v4_6_10_1) (by decide)
theorem v5_5_11_0 : Floor4 α 5 5 11 0 3050 :=
  floor4_step 5 5 11 0 3050 0 2412 2412 0 2545 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_11_0) (fun _ => v5_5_10_0) (fun _ => floor_zero _) (fun _ => v4_6_11_0) (by decide)
theorem v5_6_0_10 : Floor4 α 5 6 0 10 3050 :=
  floor4_step 5 6 0 10 3050 0 2412 0 2412 2545 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_0_10) (fun _ => floor_zero _) (fun _ => v5_6_0_9) (fun _ => v4_7_0_10) (by decide)
theorem v5_6_1_9 : Floor4 α 5 6 1 9 2808 :=
  floor4_step 5 6 1 9 2808 0 2185 2412 2242 2325 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_1_9) (fun _ => v5_6_0_9) (fun _ => v5_6_1_8) (fun _ => v4_7_1_9) (by decide)
theorem v5_6_2_8 : Floor4 α 5 6 2 8 2722 :=
  floor4_step 5 6 2 8 2722 0 2105 2242 2198 2246 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_2_8) (fun _ => v5_6_1_8) (fun _ => v5_6_2_7) (fun _ => v4_7_2_8) (by decide)
theorem v5_6_3_7 : Floor4 α 5 6 3 7 2711 :=
  floor4_step 5 6 3 7 2711 0 2093 2198 2204 2234 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_3_7) (fun _ => v5_6_2_7) (fun _ => v5_6_3_6) (fun _ => v4_7_3_7) (by decide)
theorem v5_6_4_6 : Floor4 α 5 6 4 6 2723 :=
  floor4_step 5 6 4 6 2723 0 2103 2204 2217 2244 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_4_6) (fun _ => v5_6_3_6) (fun _ => v5_6_4_5) (fun _ => v4_7_4_6) (by decide)
theorem v5_6_5_5 : Floor4 α 5 6 5 5 2730 :=
  floor4_step 5 6 5 5 2730 0 2110 2217 2217 2250 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_5_5) (fun _ => v5_6_4_5) (fun _ => v5_6_5_4) (fun _ => v4_7_5_5) (by decide)
theorem v5_6_6_4 : Floor4 α 5 6 6 4 2723 :=
  floor4_step 5 6 6 4 2723 0 2103 2217 2204 2244 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_6_4) (fun _ => v5_6_5_4) (fun _ => v5_6_6_3) (fun _ => v4_7_6_4) (by decide)
theorem v5_6_7_3 : Floor4 α 5 6 7 3 2711 :=
  floor4_step 5 6 7 3 2711 0 2093 2204 2198 2234 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_7_3) (fun _ => v5_6_6_3) (fun _ => v5_6_7_2) (fun _ => v4_7_7_3) (by decide)
theorem v5_6_8_2 : Floor4 α 5 6 8 2 2722 :=
  floor4_step 5 6 8 2 2722 0 2105 2198 2242 2246 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_8_2) (fun _ => v5_6_7_2) (fun _ => v5_6_8_1) (fun _ => v4_7_8_2) (by decide)
theorem v5_6_9_1 : Floor4 α 5 6 9 1 2808 :=
  floor4_step 5 6 9 1 2808 0 2185 2242 2412 2325 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_9_1) (fun _ => v5_6_8_1) (fun _ => v5_6_9_0) (fun _ => v4_7_9_1) (by decide)
theorem v5_6_10_0 : Floor4 α 5 6 10 0 3050 :=
  floor4_step 5 6 10 0 3050 0 2412 2412 0 2545 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_10_0) (fun _ => v5_6_9_0) (fun _ => floor_zero _) (fun _ => v4_7_10_0) (by decide)
theorem v5_7_0_9 : Floor4 α 5 7 0 9 3050 :=
  floor4_step 5 7 0 9 3050 0 2412 0 2412 2545 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_6_0_9) (fun _ => floor_zero _) (fun _ => v5_7_0_8) (fun _ => v4_8_0_9) (by decide)
theorem v5_7_1_8 : Floor4 α 5 7 1 8 2870 :=
  floor4_step 5 7 1 8 2870 0 2242 2412 2293 2380 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_6_1_8) (fun _ => v5_7_0_8) (fun _ => v5_7_1_7) (fun _ => v4_8_1_8) (by decide)
theorem v5_7_2_7 : Floor4 α 5 7 2 7 2823 :=
  floor4_step 5 7 2 7 2823 0 2198 2293 2277 2337 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_6_2_7) (fun _ => v5_7_1_7) (fun _ => v5_7_2_6) (fun _ => v4_8_2_7) (by decide)
theorem v5_7_3_6 : Floor4 α 5 7 3 6 2831 :=
  floor4_step 5 7 3 6 2831 0 2204 2277 2292 2343 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_6_3_6) (fun _ => v5_7_2_6) (fun _ => v5_7_3_5) (fun _ => v4_8_3_6) (by decide)
theorem v5_7_4_5 : Floor4 α 5 7 4 5 2846 :=
  floor4_step 5 7 4 5 2846 0 2217 2292 2301 2356 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_6_4_5) (fun _ => v5_7_3_5) (fun _ => v5_7_4_4) (fun _ => v4_8_4_5) (by decide)
theorem v5_7_5_4 : Floor4 α 5 7 5 4 2846 :=
  floor4_step 5 7 5 4 2846 0 2217 2301 2292 2356 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_6_5_4) (fun _ => v5_7_4_4) (fun _ => v5_7_5_3) (fun _ => v4_8_5_4) (by decide)
theorem v5_7_6_3 : Floor4 α 5 7 6 3 2831 :=
  floor4_step 5 7 6 3 2831 0 2204 2292 2277 2343 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_6_6_3) (fun _ => v5_7_5_3) (fun _ => v5_7_6_2) (fun _ => v4_8_6_3) (by decide)
theorem v5_7_7_2 : Floor4 α 5 7 7 2 2823 :=
  floor4_step 5 7 7 2 2823 0 2198 2277 2293 2337 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_6_7_2) (fun _ => v5_7_6_2) (fun _ => v5_7_7_1) (fun _ => v4_8_7_2) (by decide)
theorem v5_7_8_1 : Floor4 α 5 7 8 1 2870 :=
  floor4_step 5 7 8 1 2870 0 2242 2293 2412 2380 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_6_8_1) (fun _ => v5_7_7_1) (fun _ => v5_7_8_0) (fun _ => v4_8_8_1) (by decide)
theorem v5_7_9_0 : Floor4 α 5 7 9 0 3050 :=
  floor4_step 5 7 9 0 3050 0 2412 2412 0 2545 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_6_9_0) (fun _ => v5_7_8_0) (fun _ => floor_zero _) (fun _ => v4_8_9_0) (by decide)
theorem v5_8_0_8 : Floor4 α 5 8 0 8 3050 :=
  floor4_step 5 8 0 8 3050 0 2412 0 2412 2545 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_7_0_8) (fun _ => floor_zero _) (fun _ => v5_8_0_7) (fun _ => v4_9_0_8) (by decide)
theorem v5_8_1_7 : Floor4 α 5 8 1 7 2925 :=
  floor4_step 5 8 1 7 2925 0 2293 2412 2336 2430 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_7_1_7) (fun _ => v5_8_0_7) (fun _ => v5_8_1_6) (fun _ => v4_9_1_7) (by decide)
theorem v5_8_2_6 : Floor4 α 5 8 2 6 2909 :=
  floor4_step 5 8 2 6 2909 0 2277 2336 2339 2415 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_7_2_6) (fun _ => v5_8_1_6) (fun _ => v5_8_2_5) (fun _ => v4_9_2_6) (by decide)
theorem v5_8_3_5 : Floor4 α 5 8 3 5 2925 :=
  floor4_step 5 8 3 5 2925 0 2292 2339 2354 2429 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_7_3_5) (fun _ => v5_8_2_5) (fun _ => v5_8_3_4) (fun _ => v4_9_3_5) (by decide)
theorem v5_8_4_4 : Floor4 α 5 8 4 4 2935 :=
  floor4_step 5 8 4 4 2935 0 2301 2354 2354 2438 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_7_4_4) (fun _ => v5_8_3_4) (fun _ => v5_8_4_3) (fun _ => v4_9_4_4) (by decide)
theorem v5_8_5_3 : Floor4 α 5 8 5 3 2925 :=
  floor4_step 5 8 5 3 2925 0 2292 2354 2339 2429 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_7_5_3) (fun _ => v5_8_4_3) (fun _ => v5_8_5_2) (fun _ => v4_9_5_3) (by decide)
theorem v5_8_6_2 : Floor4 α 5 8 6 2 2909 :=
  floor4_step 5 8 6 2 2909 0 2277 2339 2336 2415 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_7_6_2) (fun _ => v5_8_5_2) (fun _ => v5_8_6_1) (fun _ => v4_9_6_2) (by decide)
theorem v5_8_7_1 : Floor4 α 5 8 7 1 2925 :=
  floor4_step 5 8 7 1 2925 0 2293 2336 2412 2430 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_7_7_1) (fun _ => v5_8_6_1) (fun _ => v5_8_7_0) (fun _ => v4_9_7_1) (by decide)
theorem v5_8_8_0 : Floor4 α 5 8 8 0 3050 :=
  floor4_step 5 8 8 0 3050 0 2412 2412 0 2545 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_7_8_0) (fun _ => v5_8_7_0) (fun _ => floor_zero _) (fun _ => v4_9_8_0) (by decide)
theorem v6_2_0_12 : Floor4 α 6 2 0 12 2898 :=
  floor4_step 6 2 0 12 2898 0 2279 0 2279 2412 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_0_12) (fun _ => floor_zero _) (fun _ => v6_2_0_11) (fun _ => v5_3_0_12) (by decide)
theorem v6_2_1_11 : Floor4 α 6 2 1 11 2517 :=
  floor4_step 6 2 1 11 2517 0 1932 2279 1989 2069 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_1_11) (fun _ => v6_2_0_11) (fun _ => v6_2_1_10) (fun _ => v5_3_1_11) (by decide)
theorem v6_2_2_10 : Floor4 α 6 2 2 10 2332 :=
  floor4_step 6 2 2 10 2332 0 1762 1989 1864 1902 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_2_10) (fun _ => v6_2_1_10) (fun _ => v6_2_2_9) (fun _ => v5_3_2_10) (by decide)
theorem v6_2_3_9 : Floor4 α 6 2 3 9 2257 :=
  floor4_step 6 2 3 9 2257 0 1691 1864 1825 1833 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_3_9) (fun _ => v6_2_2_9) (fun _ => v6_2_3_8) (fun _ => v5_3_3_9) (by decide)
theorem v6_2_4_8 : Floor4 α 6 2 4 8 2239 :=
  floor4_step 6 2 4 8 2239 0 1673 1825 1824 1815 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_4_8) (fun _ => v6_2_3_8) (fun _ => v6_2_4_7) (fun _ => v5_3_4_8) (by decide)
theorem v6_2_5_7 : Floor4 α 6 2 5 7 2241 :=
  floor4_step 6 2 5 7 2241 0 1673 1824 1830 1814 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_5_7) (fun _ => v6_2_4_7) (fun _ => v6_2_5_6) (fun _ => v5_3_5_7) (by decide)
theorem v6_2_6_6 : Floor4 α 6 2 6 6 2244 :=
  floor4_step 6 2 6 6 2244 0 1675 1830 1830 1817 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_6_6) (fun _ => v6_2_5_6) (fun _ => v6_2_6_5) (fun _ => v5_3_6_6) (by decide)
theorem v6_2_7_5 : Floor4 α 6 2 7 5 2241 :=
  floor4_step 6 2 7 5 2241 0 1673 1830 1824 1814 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_7_5) (fun _ => v6_2_6_5) (fun _ => v6_2_7_4) (fun _ => v5_3_7_5) (by decide)
theorem v6_2_8_4 : Floor4 α 6 2 8 4 2239 :=
  floor4_step 6 2 8 4 2239 0 1673 1824 1825 1815 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_8_4) (fun _ => v6_2_7_4) (fun _ => v6_2_8_3) (fun _ => v5_3_8_4) (by decide)
theorem v6_2_9_3 : Floor4 α 6 2 9 3 2257 :=
  floor4_step 6 2 9 3 2257 0 1691 1825 1864 1833 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_9_3) (fun _ => v6_2_8_3) (fun _ => v6_2_9_2) (fun _ => v5_3_9_3) (by decide)
theorem v6_2_10_2 : Floor4 α 6 2 10 2 2332 :=
  floor4_step 6 2 10 2 2332 0 1762 1864 1989 1902 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_10_2) (fun _ => v6_2_9_2) (fun _ => v6_2_10_1) (fun _ => v5_3_10_2) (by decide)
theorem v6_2_11_1 : Floor4 α 6 2 11 1 2517 :=
  floor4_step 6 2 11 1 2517 0 1932 1989 2279 2069 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_11_1) (fun _ => v6_2_10_1) (fun _ => v6_2_11_0) (fun _ => v5_3_11_1) (by decide)
theorem v6_2_12_0 : Floor4 α 6 2 12 0 2898 :=
  floor4_step 6 2 12 0 2898 0 2279 2279 0 2412 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_12_0) (fun _ => v6_2_11_0) (fun _ => floor_zero _) (fun _ => v5_3_12_0) (by decide)
theorem v6_3_0_11 : Floor4 α 6 3 0 11 2898 :=
  floor4_step 6 3 0 11 2898 0 2279 0 2279 2412 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_0_11) (fun _ => floor_zero _) (fun _ => v6_3_0_10) (fun _ => v5_4_0_11) (by decide)
theorem v6_3_1_10 : Floor4 α 6 3 1 10 2583 :=
  floor4_step 6 3 1 10 2583 0 1989 2279 2047 2127 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_1_10) (fun _ => v6_3_0_10) (fun _ => v6_3_1_9) (fun _ => v5_4_1_10) (by decide)
theorem v6_3_2_9 : Floor4 α 6 3 2 9 2449 :=
  floor4_step 6 3 2 9 2449 0 1864 2047 1964 2004 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_2_9) (fun _ => v6_3_1_9) (fun _ => v6_3_2_8) (fun _ => v5_4_2_9) (by decide)
theorem v6_3_3_8 : Floor4 α 6 3 3 8 2409 :=
  floor4_step 6 3 3 8 2409 0 1825 1964 1953 1966 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_3_8) (fun _ => v6_3_2_8) (fun _ => v6_3_3_7) (fun _ => v5_4_3_8) (by decide)
theorem v6_3_4_7 : Floor4 α 6 3 4 7 2411 :=
  floor4_step 6 3 4 7 2411 0 1824 1953 1963 1966 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_4_7) (fun _ => v6_3_3_7) (fun _ => v6_3_4_6) (fun _ => v5_4_4_7) (by decide)
theorem v6_3_5_6 : Floor4 α 6 3 5 6 2420 :=
  floor4_step 6 3 5 6 2420 0 1830 1963 1970 1973 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_5_6) (fun _ => v6_3_4_6) (fun _ => v6_3_5_5) (fun _ => v5_4_5_6) (by decide)
theorem v6_3_6_5 : Floor4 α 6 3 6 5 2420 :=
  floor4_step 6 3 6 5 2420 0 1830 1970 1963 1973 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_6_5) (fun _ => v6_3_5_5) (fun _ => v6_3_6_4) (fun _ => v5_4_6_5) (by decide)
theorem v6_3_7_4 : Floor4 α 6 3 7 4 2411 :=
  floor4_step 6 3 7 4 2411 0 1824 1963 1953 1966 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_7_4) (fun _ => v6_3_6_4) (fun _ => v6_3_7_3) (fun _ => v5_4_7_4) (by decide)
theorem v6_3_8_3 : Floor4 α 6 3 8 3 2409 :=
  floor4_step 6 3 8 3 2409 0 1825 1953 1964 1966 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_8_3) (fun _ => v6_3_7_3) (fun _ => v6_3_8_2) (fun _ => v5_4_8_3) (by decide)
theorem v6_3_9_2 : Floor4 α 6 3 9 2 2449 :=
  floor4_step 6 3 9 2 2449 0 1864 1964 2047 2004 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_9_2) (fun _ => v6_3_8_2) (fun _ => v6_3_9_1) (fun _ => v5_4_9_2) (by decide)
theorem v6_3_10_1 : Floor4 α 6 3 10 1 2583 :=
  floor4_step 6 3 10 1 2583 0 1989 2047 2279 2127 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_10_1) (fun _ => v6_3_9_1) (fun _ => v6_3_10_0) (fun _ => v5_4_10_1) (by decide)
theorem v6_3_11_0 : Floor4 α 6 3 11 0 2898 :=
  floor4_step 6 3 11 0 2898 0 2279 2279 0 2412 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_11_0) (fun _ => v6_3_10_0) (fun _ => floor_zero _) (fun _ => v5_4_11_0) (by decide)
theorem v6_4_0_10 : Floor4 α 6 4 0 10 2898 :=
  floor4_step 6 4 0 10 2898 0 2279 0 2279 2412 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_3_0_10) (fun _ => floor_zero _) (fun _ => v6_4_0_9) (fun _ => v5_5_0_10) (by decide)
theorem v6_4_1_9 : Floor4 α 6 4 1 9 2649 :=
  floor4_step 6 4 1 9 2649 0 2047 2279 2104 2185 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_3_1_9) (fun _ => v6_4_0_9) (fun _ => v6_4_1_8) (fun _ => v5_5_1_9) (by decide)
theorem v6_4_2_8 : Floor4 α 6 4 2 8 2562 :=
  floor4_step 6 4 2 8 2562 0 1964 2104 2059 2105 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_3_2_8) (fun _ => v6_4_1_8) (fun _ => v6_4_2_7) (fun _ => v5_5_2_8) (by decide)
theorem v6_4_3_7 : Floor4 α 6 4 3 7 2551 :=
  floor4_step 6 4 3 7 2551 0 1953 2059 2065 2093 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_3_3_7) (fun _ => v6_4_2_7) (fun _ => v6_4_3_6) (fun _ => v5_5_3_7) (by decide)
theorem v6_4_4_6 : Floor4 α 6 4 4 6 2563 :=
  floor4_step 6 4 4 6 2563 0 1963 2065 2079 2103 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_3_4_6) (fun _ => v6_4_3_6) (fun _ => v6_4_4_5) (fun _ => v5_5_4_6) (by decide)
theorem v6_4_5_5 : Floor4 α 6 4 5 5 2571 :=
  floor4_step 6 4 5 5 2571 0 1970 2079 2079 2110 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_3_5_5) (fun _ => v6_4_4_5) (fun _ => v6_4_5_4) (fun _ => v5_5_5_5) (by decide)
theorem v6_4_6_4 : Floor4 α 6 4 6 4 2563 :=
  floor4_step 6 4 6 4 2563 0 1963 2079 2065 2103 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_3_6_4) (fun _ => v6_4_5_4) (fun _ => v6_4_6_3) (fun _ => v5_5_6_4) (by decide)
theorem v6_4_7_3 : Floor4 α 6 4 7 3 2551 :=
  floor4_step 6 4 7 3 2551 0 1953 2065 2059 2093 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_3_7_3) (fun _ => v6_4_6_3) (fun _ => v6_4_7_2) (fun _ => v5_5_7_3) (by decide)
theorem v6_4_8_2 : Floor4 α 6 4 8 2 2562 :=
  floor4_step 6 4 8 2 2562 0 1964 2059 2104 2105 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_3_8_2) (fun _ => v6_4_7_2) (fun _ => v6_4_8_1) (fun _ => v5_5_8_2) (by decide)
theorem v6_4_9_1 : Floor4 α 6 4 9 1 2649 :=
  floor4_step 6 4 9 1 2649 0 2047 2104 2279 2185 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_3_9_1) (fun _ => v6_4_8_1) (fun _ => v6_4_9_0) (fun _ => v5_5_9_1) (by decide)
theorem v6_4_10_0 : Floor4 α 6 4 10 0 2898 :=
  floor4_step 6 4 10 0 2898 0 2279 2279 0 2412 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_3_10_0) (fun _ => v6_4_9_0) (fun _ => floor_zero _) (fun _ => v5_5_10_0) (by decide)
theorem v6_5_0_9 : Floor4 α 6 5 0 9 2898 :=
  floor4_step 6 5 0 9 2898 0 2279 0 2279 2412 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_0_9) (fun _ => floor_zero _) (fun _ => v6_5_0_8) (fun _ => v5_6_0_9) (by decide)
theorem v6_5_1_8 : Floor4 α 6 5 1 8 2712 :=
  floor4_step 6 5 1 8 2712 0 2104 2279 2156 2242 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_1_8) (fun _ => v6_5_0_8) (fun _ => v6_5_1_7) (fun _ => v5_6_1_8) (by decide)
theorem v6_5_2_7 : Floor4 α 6 5 2 7 2665 :=
  floor4_step 6 5 2 7 2665 0 2059 2156 2140 2198 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_2_7) (fun _ => v6_5_1_7) (fun _ => v6_5_2_6) (fun _ => v5_6_2_7) (by decide)
theorem v6_5_3_6 : Floor4 α 6 5 3 6 2673 :=
  floor4_step 6 5 3 6 2673 0 2065 2140 2156 2204 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_3_6) (fun _ => v6_5_2_6) (fun _ => v6_5_3_5) (fun _ => v5_6_3_6) (by decide)
theorem v6_5_4_5 : Floor4 α 6 5 4 5 2688 :=
  floor4_step 6 5 4 5 2688 0 2079 2156 2165 2217 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_4_5) (fun _ => v6_5_3_5) (fun _ => v6_5_4_4) (fun _ => v5_6_4_5) (by decide)
theorem v6_5_5_4 : Floor4 α 6 5 5 4 2688 :=
  floor4_step 6 5 5 4 2688 0 2079 2165 2156 2217 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_5_4) (fun _ => v6_5_4_4) (fun _ => v6_5_5_3) (fun _ => v5_6_5_4) (by decide)
theorem v6_5_6_3 : Floor4 α 6 5 6 3 2673 :=
  floor4_step 6 5 6 3 2673 0 2065 2156 2140 2204 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_6_3) (fun _ => v6_5_5_3) (fun _ => v6_5_6_2) (fun _ => v5_6_6_3) (by decide)
theorem v6_5_7_2 : Floor4 α 6 5 7 2 2665 :=
  floor4_step 6 5 7 2 2665 0 2059 2140 2156 2198 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_7_2) (fun _ => v6_5_6_2) (fun _ => v6_5_7_1) (fun _ => v5_6_7_2) (by decide)
theorem v6_5_8_1 : Floor4 α 6 5 8 1 2712 :=
  floor4_step 6 5 8 1 2712 0 2104 2156 2279 2242 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_8_1) (fun _ => v6_5_7_1) (fun _ => v6_5_8_0) (fun _ => v5_6_8_1) (by decide)
theorem v6_5_9_0 : Floor4 α 6 5 9 0 2898 :=
  floor4_step 6 5 9 0 2898 0 2279 2279 0 2412 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_9_0) (fun _ => v6_5_8_0) (fun _ => floor_zero _) (fun _ => v5_6_9_0) (by decide)
theorem v6_6_0_8 : Floor4 α 6 6 0 8 2898 :=
  floor4_step 6 6 0 8 2898 0 2279 0 2279 2412 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_5_0_8) (fun _ => floor_zero _) (fun _ => v6_6_0_7) (fun _ => v5_7_0_8) (by decide)
theorem v6_6_1_7 : Floor4 α 6 6 1 7 2769 :=
  floor4_step 6 6 1 7 2769 0 2156 2279 2200 2293 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_5_1_7) (fun _ => v6_6_0_7) (fun _ => v6_6_1_6) (fun _ => v5_7_1_7) (by decide)
theorem v6_6_2_6 : Floor4 α 6 6 2 6 2752 :=
  floor4_step 6 6 2 6 2752 0 2140 2200 2203 2277 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_5_2_6) (fun _ => v6_6_1_6) (fun _ => v6_6_2_5) (fun _ => v5_7_2_6) (by decide)
theorem v6_6_3_5 : Floor4 α 6 6 3 5 2769 :=
  floor4_step 6 6 3 5 2769 0 2156 2203 2219 2292 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_5_3_5) (fun _ => v6_6_2_5) (fun _ => v6_6_3_4) (fun _ => v5_7_3_5) (by decide)
theorem v6_6_4_4 : Floor4 α 6 6 4 4 2779 :=
  floor4_step 6 6 4 4 2779 0 2165 2219 2219 2301 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_5_4_4) (fun _ => v6_6_3_4) (fun _ => v6_6_4_3) (fun _ => v5_7_4_4) (by decide)
theorem v6_6_5_3 : Floor4 α 6 6 5 3 2769 :=
  floor4_step 6 6 5 3 2769 0 2156 2219 2203 2292 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_5_5_3) (fun _ => v6_6_4_3) (fun _ => v6_6_5_2) (fun _ => v5_7_5_3) (by decide)
theorem v6_6_6_2 : Floor4 α 6 6 6 2 2752 :=
  floor4_step 6 6 6 2 2752 0 2140 2203 2200 2277 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_5_6_2) (fun _ => v6_6_5_2) (fun _ => v6_6_6_1) (fun _ => v5_7_6_2) (by decide)
theorem v6_6_7_1 : Floor4 α 6 6 7 1 2769 :=
  floor4_step 6 6 7 1 2769 0 2156 2200 2279 2293 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_5_7_1) (fun _ => v6_6_6_1) (fun _ => v6_6_7_0) (fun _ => v5_7_7_1) (by decide)
theorem v6_6_8_0 : Floor4 α 6 6 8 0 2898 :=
  floor4_step 6 6 8 0 2898 0 2279 2279 0 2412 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_5_8_0) (fun _ => v6_6_7_0) (fun _ => floor_zero _) (fun _ => v5_7_8_0) (by decide)
theorem v6_7_0_7 : Floor4 α 6 7 0 7 2898 :=
  floor4_step 6 7 0 7 2898 0 2279 0 2279 2412 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_6_0_7) (fun _ => floor_zero _) (fun _ => v6_7_0_6) (fun _ => v5_8_0_7) (by decide)
theorem v6_7_1_6 : Floor4 α 6 7 1 6 2815 :=
  floor4_step 6 7 1 6 2815 0 2200 2279 2234 2336 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_6_1_6) (fun _ => v6_7_0_6) (fun _ => v6_7_1_5) (fun _ => v5_8_1_6) (by decide)
theorem v6_7_2_5 : Floor4 α 6 7 2 5 2819 :=
  floor4_step 6 7 2 5 2819 0 2203 2234 2246 2339 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_6_2_5) (fun _ => v6_7_1_5) (fun _ => v6_7_2_4) (fun _ => v5_8_2_5) (by decide)
theorem v6_7_3_4 : Floor4 α 6 7 3 4 2836 :=
  floor4_step 6 7 3 4 2836 0 2219 2246 2255 2354 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_6_3_4) (fun _ => v6_7_2_4) (fun _ => v6_7_3_3) (fun _ => v5_8_3_4) (by decide)
theorem v6_7_4_3 : Floor4 α 6 7 4 3 2836 :=
  floor4_step 6 7 4 3 2836 0 2219 2255 2246 2354 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_6_4_3) (fun _ => v6_7_3_3) (fun _ => v6_7_4_2) (fun _ => v5_8_4_3) (by decide)
theorem v6_7_5_2 : Floor4 α 6 7 5 2 2819 :=
  floor4_step 6 7 5 2 2819 0 2203 2246 2234 2339 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_6_5_2) (fun _ => v6_7_4_2) (fun _ => v6_7_5_1) (fun _ => v5_8_5_2) (by decide)
theorem v6_7_6_1 : Floor4 α 6 7 6 1 2815 :=
  floor4_step 6 7 6 1 2815 0 2200 2234 2279 2336 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_6_6_1) (fun _ => v6_7_5_1) (fun _ => v6_7_6_0) (fun _ => v5_8_6_1) (by decide)
theorem v6_7_7_0 : Floor4 α 6 7 7 0 2898 :=
  floor4_step 6 7 7 0 2898 0 2279 2279 0 2412 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_6_7_0) (fun _ => v6_7_6_0) (fun _ => floor_zero _) (fun _ => v5_8_7_0) (by decide)
theorem v6_8_0_6 : Floor4 α 6 8 0 6 2898 :=
  floor4_step 6 8 0 6 2898 0 2279 0 2279 2412 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_7_0_6) (fun _ => floor_zero _) (fun _ => v6_8_0_5) (fun _ => v5_9_0_6) (by decide)
theorem v6_8_1_5 : Floor4 α 6 8 1 5 2852 :=
  floor4_step 6 8 1 5 2852 0 2234 2279 2259 2370 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_7_1_5) (fun _ => v6_8_0_5) (fun _ => v6_8_1_4) (fun _ => v5_9_1_5) (by decide)
theorem v6_8_2_4 : Floor4 α 6 8 2 4 2864 :=
  floor4_step 6 8 2 4 2864 0 2246 2259 2270 2381 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_7_2_4) (fun _ => v6_8_1_4) (fun _ => v6_8_2_3) (fun _ => v5_9_2_4) (by decide)
theorem v6_8_3_3 : Floor4 α 6 8 3 3 2873 :=
  floor4_step 6 8 3 3 2873 0 2255 2270 2270 2389 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_7_3_3) (fun _ => v6_8_2_3) (fun _ => v6_8_3_2) (fun _ => v5_9_3_3) (by decide)
theorem v6_8_4_2 : Floor4 α 6 8 4 2 2864 :=
  floor4_step 6 8 4 2 2864 0 2246 2270 2259 2381 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_7_4_2) (fun _ => v6_8_3_2) (fun _ => v6_8_4_1) (fun _ => v5_9_4_2) (by decide)
theorem v6_8_5_1 : Floor4 α 6 8 5 1 2852 :=
  floor4_step 6 8 5 1 2852 0 2234 2259 2279 2370 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_7_5_1) (fun _ => v6_8_4_1) (fun _ => v6_8_5_0) (fun _ => v5_9_5_1) (by decide)
theorem v6_8_6_0 : Floor4 α 6 8 6 0 2898 :=
  floor4_step 6 8 6 0 2898 0 2279 2279 0 2412 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_7_6_0) (fun _ => v6_8_5_0) (fun _ => floor_zero _) (fun _ => v5_9_6_0) (by decide)
theorem v7_2_0_10 : Floor4 α 7 2 0 10 2747 :=
  floor4_step 7 2 0 10 2747 0 2147 0 2147 2279 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_0_10) (fun _ => floor_zero _) (fun _ => v7_2_0_9) (fun _ => v6_3_0_10) (by decide)
theorem v7_2_1_9 : Floor4 α 7 2 1 9 2493 :=
  floor4_step 7 2 1 9 2493 0 1910 2147 1968 2047 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_1_9) (fun _ => v7_2_0_9) (fun _ => v7_2_1_8) (fun _ => v6_3_1_9) (by decide)
theorem v7_2_2_8 : Floor4 α 7 2 2 8 2402 :=
  floor4_step 7 2 2 8 2402 0 1825 1968 1920 1964 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_2_8) (fun _ => v7_2_1_8) (fun _ => v7_2_2_7) (fun _ => v6_3_2_8) (by decide)
theorem v7_2_3_7 : Floor4 α 7 2 3 7 2392 :=
  floor4_step 7 2 3 7 2392 0 1813 1920 1927 1953 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_3_7) (fun _ => v7_2_2_7) (fun _ => v7_2_3_6) (fun _ => v6_3_3_7) (by decide)
theorem v7_2_4_6 : Floor4 α 7 2 4 6 2404 :=
  floor4_step 7 2 4 6 2404 0 1823 1927 1940 1963 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_4_6) (fun _ => v7_2_3_6) (fun _ => v7_2_4_5) (fun _ => v6_3_4_6) (by decide)
theorem v7_2_5_5 : Floor4 α 7 2 5 5 2412 :=
  floor4_step 7 2 5 5 2412 0 1829 1940 1940 1970 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_5_5) (fun _ => v7_2_4_5) (fun _ => v7_2_5_4) (fun _ => v6_3_5_5) (by decide)
theorem v7_2_6_4 : Floor4 α 7 2 6 4 2404 :=
  floor4_step 7 2 6 4 2404 0 1823 1940 1927 1963 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_6_4) (fun _ => v7_2_5_4) (fun _ => v7_2_6_3) (fun _ => v6_3_6_4) (by decide)
theorem v7_2_7_3 : Floor4 α 7 2 7 3 2392 :=
  floor4_step 7 2 7 3 2392 0 1813 1927 1920 1953 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_7_3) (fun _ => v7_2_6_3) (fun _ => v7_2_7_2) (fun _ => v6_3_7_3) (by decide)
theorem v7_2_8_2 : Floor4 α 7 2 8 2 2402 :=
  floor4_step 7 2 8 2 2402 0 1825 1920 1968 1964 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_8_2) (fun _ => v7_2_7_2) (fun _ => v7_2_8_1) (fun _ => v6_3_8_2) (by decide)
theorem v7_2_9_1 : Floor4 α 7 2 9 1 2493 :=
  floor4_step 7 2 9 1 2493 0 1910 1968 2147 2047 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_9_1) (fun _ => v7_2_8_1) (fun _ => v7_2_9_0) (fun _ => v6_3_9_1) (by decide)
theorem v7_2_10_0 : Floor4 α 7 2 10 0 2747 :=
  floor4_step 7 2 10 0 2747 0 2147 2147 0 2279 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_10_0) (fun _ => v7_2_9_0) (fun _ => floor_zero _) (fun _ => v6_3_10_0) (by decide)
theorem v7_3_0_9 : Floor4 α 7 3 0 9 2747 :=
  floor4_step 7 3 0 9 2747 0 2147 0 2147 2279 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_2_0_9) (fun _ => floor_zero _) (fun _ => v7_3_0_8) (fun _ => v6_4_0_9) (by decide)
theorem v7_3_1_8 : Floor4 α 7 3 1 8 2556 :=
  floor4_step 7 3 1 8 2556 0 1968 2147 2021 2104 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_2_1_8) (fun _ => v7_3_0_8) (fun _ => v7_3_1_7) (fun _ => v6_4_1_8) (by decide)
theorem v7_3_2_7 : Floor4 α 7 3 2 7 2508 :=
  floor4_step 7 3 2 7 2508 0 1920 2021 2003 2059 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_2_2_7) (fun _ => v7_3_1_7) (fun _ => v7_3_2_6) (fun _ => v6_4_2_7) (by decide)
theorem v7_3_3_6 : Floor4 α 7 3 3 6 2515 :=
  floor4_step 7 3 3 6 2515 0 1927 2003 2019 2065 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_2_3_6) (fun _ => v7_3_2_6) (fun _ => v7_3_3_5) (fun _ => v6_4_3_6) (by decide)
theorem v7_3_4_5 : Floor4 α 7 3 4 5 2531 :=
  floor4_step 7 3 4 5 2531 0 1940 2019 2028 2079 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_2_4_5) (fun _ => v7_3_3_5) (fun _ => v7_3_4_4) (fun _ => v6_4_4_5) (by decide)
theorem v7_3_5_4 : Floor4 α 7 3 5 4 2531 :=
  floor4_step 7 3 5 4 2531 0 1940 2028 2019 2079 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_2_5_4) (fun _ => v7_3_4_4) (fun _ => v7_3_5_3) (fun _ => v6_4_5_4) (by decide)
theorem v7_3_6_3 : Floor4 α 7 3 6 3 2515 :=
  floor4_step 7 3 6 3 2515 0 1927 2019 2003 2065 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_2_6_3) (fun _ => v7_3_5_3) (fun _ => v7_3_6_2) (fun _ => v6_4_6_3) (by decide)
theorem v7_3_7_2 : Floor4 α 7 3 7 2 2508 :=
  floor4_step 7 3 7 2 2508 0 1920 2003 2021 2059 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_2_7_2) (fun _ => v7_3_6_2) (fun _ => v7_3_7_1) (fun _ => v6_4_7_2) (by decide)
theorem v7_3_8_1 : Floor4 α 7 3 8 1 2556 :=
  floor4_step 7 3 8 1 2556 0 1968 2021 2147 2104 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_2_8_1) (fun _ => v7_3_7_1) (fun _ => v7_3_8_0) (fun _ => v6_4_8_1) (by decide)
theorem v7_3_9_0 : Floor4 α 7 3 9 0 2747 :=
  floor4_step 7 3 9 0 2747 0 2147 2147 0 2279 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_2_9_0) (fun _ => v7_3_8_0) (fun _ => floor_zero _) (fun _ => v6_4_9_0) (by decide)
theorem v7_4_0_8 : Floor4 α 7 4 0 8 2747 :=
  floor4_step 7 4 0 8 2747 0 2147 0 2147 2279 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_3_0_8) (fun _ => floor_zero _) (fun _ => v7_4_0_7) (fun _ => v6_5_0_8) (by decide)
theorem v7_4_1_7 : Floor4 α 7 4 1 7 2613 :=
  floor4_step 7 4 1 7 2613 0 2021 2147 2065 2156 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_3_1_7) (fun _ => v7_4_0_7) (fun _ => v7_4_1_6) (fun _ => v6_5_1_7) (by decide)
theorem v7_4_2_6 : Floor4 α 7 4 2 6 2596 :=
  floor4_step 7 4 2 6 2596 0 2003 2065 2068 2140 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_3_2_6) (fun _ => v7_4_1_6) (fun _ => v7_4_2_5) (fun _ => v6_5_2_6) (by decide)
theorem v7_4_3_5 : Floor4 α 7 4 3 5 2614 :=
  floor4_step 7 4 3 5 2614 0 2019 2068 2084 2156 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_3_3_5) (fun _ => v7_4_2_5) (fun _ => v7_4_3_4) (fun _ => v6_5_3_5) (by decide)
theorem v7_4_4_4 : Floor4 α 7 4 4 4 2624 :=
  floor4_step 7 4 4 4 2624 0 2028 2084 2084 2165 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_3_4_4) (fun _ => v7_4_3_4) (fun _ => v7_4_4_3) (fun _ => v6_5_4_4) (by decide)
theorem v7_4_5_3 : Floor4 α 7 4 5 3 2614 :=
  floor4_step 7 4 5 3 2614 0 2019 2084 2068 2156 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_3_5_3) (fun _ => v7_4_4_3) (fun _ => v7_4_5_2) (fun _ => v6_5_5_3) (by decide)
theorem v7_4_6_2 : Floor4 α 7 4 6 2 2596 :=
  floor4_step 7 4 6 2 2596 0 2003 2068 2065 2140 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_3_6_2) (fun _ => v7_4_5_2) (fun _ => v7_4_6_1) (fun _ => v6_5_6_2) (by decide)
theorem v7_4_7_1 : Floor4 α 7 4 7 1 2613 :=
  floor4_step 7 4 7 1 2613 0 2021 2065 2147 2156 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_3_7_1) (fun _ => v7_4_6_1) (fun _ => v7_4_7_0) (fun _ => v6_5_7_1) (by decide)
theorem v7_4_8_0 : Floor4 α 7 4 8 0 2747 :=
  floor4_step 7 4 8 0 2747 0 2147 2147 0 2279 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_3_8_0) (fun _ => v7_4_7_0) (fun _ => floor_zero _) (fun _ => v6_5_8_0) (by decide)
theorem v7_5_0_7 : Floor4 α 7 5 0 7 2747 :=
  floor4_step 7 5 0 7 2747 0 2147 0 2147 2279 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_4_0_7) (fun _ => floor_zero _) (fun _ => v7_5_0_6) (fun _ => v6_6_0_7) (by decide)
theorem v7_5_1_6 : Floor4 α 7 5 1 6 2661 :=
  floor4_step 7 5 1 6 2661 0 2065 2147 2100 2200 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_4_1_6) (fun _ => v7_5_0_6) (fun _ => v7_5_1_5) (fun _ => v6_6_1_6) (by decide)
theorem v7_5_2_5 : Floor4 α 7 5 2 5 2664 :=
  floor4_step 7 5 2 5 2664 0 2068 2100 2112 2203 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_4_2_5) (fun _ => v7_5_1_5) (fun _ => v7_5_2_4) (fun _ => v6_6_2_5) (by decide)
theorem v7_5_3_4 : Floor4 α 7 5 3 4 2682 :=
  floor4_step 7 5 3 4 2682 0 2084 2112 2121 2219 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_4_3_4) (fun _ => v7_5_2_4) (fun _ => v7_5_3_3) (fun _ => v6_6_3_4) (by decide)
theorem v7_5_4_3 : Floor4 α 7 5 4 3 2682 :=
  floor4_step 7 5 4 3 2682 0 2084 2121 2112 2219 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_4_4_3) (fun _ => v7_5_3_3) (fun _ => v7_5_4_2) (fun _ => v6_6_4_3) (by decide)
theorem v7_5_5_2 : Floor4 α 7 5 5 2 2664 :=
  floor4_step 7 5 5 2 2664 0 2068 2112 2100 2203 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_4_5_2) (fun _ => v7_5_4_2) (fun _ => v7_5_5_1) (fun _ => v6_6_5_2) (by decide)
theorem v7_5_6_1 : Floor4 α 7 5 6 1 2661 :=
  floor4_step 7 5 6 1 2661 0 2065 2100 2147 2200 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_4_6_1) (fun _ => v7_5_5_1) (fun _ => v7_5_6_0) (fun _ => v6_6_6_1) (by decide)
theorem v7_5_7_0 : Floor4 α 7 5 7 0 2747 :=
  floor4_step 7 5 7 0 2747 0 2147 2147 0 2279 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_4_7_0) (fun _ => v7_5_6_0) (fun _ => floor_zero _) (fun _ => v6_6_7_0) (by decide)
theorem v7_6_0_6 : Floor4 α 7 6 0 6 2747 :=
  floor4_step 7 6 0 6 2747 0 2147 0 2147 2279 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_5_0_6) (fun _ => floor_zero _) (fun _ => v7_6_0_5) (fun _ => v6_7_0_6) (by decide)
theorem v7_6_1_5 : Floor4 α 7 6 1 5 2698 :=
  floor4_step 7 6 1 5 2698 0 2100 2147 2125 2234 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_5_1_5) (fun _ => v7_6_0_5) (fun _ => v7_6_1_4) (fun _ => v6_7_1_5) (by decide)
theorem v7_6_2_4 : Floor4 α 7 6 2 4 2711 :=
  floor4_step 7 6 2 4 2711 0 2112 2125 2137 2246 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_5_2_4) (fun _ => v7_6_1_4) (fun _ => v7_6_2_3) (fun _ => v6_7_2_4) (by decide)
theorem v7_6_3_3 : Floor4 α 7 6 3 3 2720 :=
  floor4_step 7 6 3 3 2720 0 2121 2137 2137 2255 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_5_3_3) (fun _ => v7_6_2_3) (fun _ => v7_6_3_2) (fun _ => v6_7_3_3) (by decide)
theorem v7_6_4_2 : Floor4 α 7 6 4 2 2711 :=
  floor4_step 7 6 4 2 2711 0 2112 2137 2125 2246 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_5_4_2) (fun _ => v7_6_3_2) (fun _ => v7_6_4_1) (fun _ => v6_7_4_2) (by decide)
theorem v7_6_5_1 : Floor4 α 7 6 5 1 2698 :=
  floor4_step 7 6 5 1 2698 0 2100 2125 2147 2234 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_5_5_1) (fun _ => v7_6_4_1) (fun _ => v7_6_5_0) (fun _ => v6_7_5_1) (by decide)
theorem v7_6_6_0 : Floor4 α 7 6 6 0 2747 :=
  floor4_step 7 6 6 0 2747 0 2147 2147 0 2279 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_5_6_0) (fun _ => v7_6_5_0) (fun _ => floor_zero _) (fun _ => v6_7_6_0) (by decide)
theorem v7_7_0_5 : Floor4 α 7 7 0 5 2747 :=
  floor4_step 7 7 0 5 2747 0 2147 0 2147 2279 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_6_0_5) (fun _ => floor_zero _) (fun _ => v7_7_0_4) (fun _ => v6_8_0_5) (by decide)
theorem v7_7_1_4 : Floor4 α 7 7 1 4 2725 :=
  floor4_step 7 7 1 4 2725 0 2125 2147 2141 2259 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_6_1_4) (fun _ => v7_7_0_4) (fun _ => v7_7_1_3) (fun _ => v6_8_1_4) (by decide)
theorem v7_7_2_3 : Floor4 α 7 7 2 3 2737 :=
  floor4_step 7 7 2 3 2737 0 2137 2141 2147 2270 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_6_2_3) (fun _ => v7_7_1_3) (fun _ => v7_7_2_2) (fun _ => v6_8_2_3) (by decide)
theorem v7_7_3_2 : Floor4 α 7 7 3 2 2737 :=
  floor4_step 7 7 3 2 2737 0 2137 2147 2141 2270 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_6_3_2) (fun _ => v7_7_2_2) (fun _ => v7_7_3_1) (fun _ => v6_8_3_2) (by decide)
theorem v7_7_4_1 : Floor4 α 7 7 4 1 2725 :=
  floor4_step 7 7 4 1 2725 0 2125 2141 2147 2259 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_6_4_1) (fun _ => v7_7_3_1) (fun _ => v7_7_4_0) (fun _ => v6_8_4_1) (by decide)
theorem v7_7_5_0 : Floor4 α 7 7 5 0 2747 :=
  floor4_step 7 7 5 0 2747 0 2147 2147 0 2279 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_6_5_0) (fun _ => v7_7_4_0) (fun _ => floor_zero _) (fun _ => v6_8_5_0) (by decide)
theorem v7_8_0_4 : Floor4 α 7 8 0 4 2747 :=
  floor4_step 7 8 0 4 2747 0 2147 0 2147 2279 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_7_0_4) (fun _ => floor_zero _) (fun _ => v7_8_0_3) (fun _ => v6_9_0_4) (by decide)
theorem v7_8_1_3 : Floor4 α 7 8 1 3 2741 :=
  floor4_step 7 8 1 3 2741 0 2141 2147 2147 2274 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_7_1_3) (fun _ => v7_8_0_3) (fun _ => v7_8_1_2) (fun _ => v6_9_1_3) (by decide)
theorem v7_8_2_2 : Floor4 α 7 8 2 2 2747 :=
  floor4_step 7 8 2 2 2747 0 2147 2147 2147 2279 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_7_2_2) (fun _ => v7_8_1_2) (fun _ => v7_8_2_1) (fun _ => v6_9_2_2) (by decide)
theorem v7_8_3_1 : Floor4 α 7 8 3 1 2741 :=
  floor4_step 7 8 3 1 2741 0 2141 2147 2147 2274 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_7_3_1) (fun _ => v7_8_2_1) (fun _ => v7_8_3_0) (fun _ => v6_9_3_1) (by decide)
theorem v7_8_4_0 : Floor4 α 7 8 4 0 2747 :=
  floor4_step 7 8 4 0 2747 0 2147 2147 0 2279 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_7_4_0) (fun _ => v7_8_3_0) (fun _ => floor_zero _) (fun _ => v6_9_4_0) (by decide)
theorem v8_2_0_8 : Floor4 α 8 2 0 8 2596 :=
  floor4_step 8 2 0 8 2596 0 2015 0 2015 2147 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_0_8) (fun _ => floor_zero _) (fun _ => v8_2_0_7) (fun _ => v7_3_0_8) (by decide)
theorem v8_2_1_7 : Floor4 α 8 2 1 7 2459 :=
  floor4_step 8 2 1 7 2459 0 1885 2015 1931 2021 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_1_7) (fun _ => v8_2_0_7) (fun _ => v8_2_1_6) (fun _ => v7_3_1_7) (by decide)
theorem v8_2_2_6 : Floor4 α 8 2 2 6 2440 :=
  floor4_step 8 2 2 6 2440 0 1867 1931 1932 2003 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_2_6) (fun _ => v8_2_1_6) (fun _ => v8_2_2_5) (fun _ => v7_3_2_6) (by decide)
theorem v8_2_3_5 : Floor4 α 8 2 3 5 2458 :=
  floor4_step 8 2 3 5 2458 0 1882 1932 1949 2019 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_3_5) (fun _ => v8_2_2_5) (fun _ => v8_2_3_4) (fun _ => v7_3_3_5) (by decide)
theorem v8_2_4_4 : Floor4 α 8 2 4 4 2468 :=
  floor4_step 8 2 4 4 2468 0 1891 1949 1949 2028 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_4_4) (fun _ => v8_2_3_4) (fun _ => v8_2_4_3) (fun _ => v7_3_4_4) (by decide)
theorem v8_2_5_3 : Floor4 α 8 2 5 3 2458 :=
  floor4_step 8 2 5 3 2458 0 1882 1949 1932 2019 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_5_3) (fun _ => v8_2_4_3) (fun _ => v8_2_5_2) (fun _ => v7_3_5_3) (by decide)
theorem v8_2_6_2 : Floor4 α 8 2 6 2 2440 :=
  floor4_step 8 2 6 2 2440 0 1867 1932 1931 2003 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_6_2) (fun _ => v8_2_5_2) (fun _ => v8_2_6_1) (fun _ => v7_3_6_2) (by decide)
theorem v8_2_7_1 : Floor4 α 8 2 7 1 2459 :=
  floor4_step 8 2 7 1 2459 0 1885 1931 2015 2021 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_7_1) (fun _ => v8_2_6_1) (fun _ => v8_2_7_0) (fun _ => v7_3_7_1) (by decide)
theorem v8_2_8_0 : Floor4 α 8 2 8 0 2596 :=
  floor4_step 8 2 8 0 2596 0 2015 2015 0 2147 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_8_0) (fun _ => v8_2_7_0) (fun _ => floor_zero _) (fun _ => v7_3_8_0) (by decide)
theorem v8_3_0_7 : Floor4 α 8 3 0 7 2596 :=
  floor4_step 8 3 0 7 2596 0 2015 0 2015 2147 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_2_0_7) (fun _ => floor_zero _) (fun _ => v8_3_0_6) (fun _ => v7_4_0_7) (by decide)
theorem v8_3_1_6 : Floor4 α 8 3 1 6 2507 :=
  floor4_step 8 3 1 6 2507 0 1931 2015 1966 2065 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_2_1_6) (fun _ => v8_3_0_6) (fun _ => v8_3_1_5) (fun _ => v7_4_1_6) (by decide)
theorem v8_3_2_5 : Floor4 α 8 3 2 5 2510 :=
  floor4_step 8 3 2 5 2510 0 1932 1966 1978 2068 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_2_2_5) (fun _ => v8_3_1_5) (fun _ => v8_3_2_4) (fun _ => v7_4_2_5) (by decide)
theorem v8_3_3_4 : Floor4 α 8 3 3 4 2528 :=
  floor4_step 8 3 3 4 2528 0 1949 1978 1988 2084 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_2_3_4) (fun _ => v8_3_2_4) (fun _ => v8_3_3_3) (fun _ => v7_4_3_4) (by decide)
theorem v8_3_4_3 : Floor4 α 8 3 4 3 2528 :=
  floor4_step 8 3 4 3 2528 0 1949 1988 1978 2084 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_2_4_3) (fun _ => v8_3_3_3) (fun _ => v8_3_4_2) (fun _ => v7_4_4_3) (by decide)
theorem v8_3_5_2 : Floor4 α 8 3 5 2 2510 :=
  floor4_step 8 3 5 2 2510 0 1932 1978 1966 2068 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_2_5_2) (fun _ => v8_3_4_2) (fun _ => v8_3_5_1) (fun _ => v7_4_5_2) (by decide)
theorem v8_3_6_1 : Floor4 α 8 3 6 1 2507 :=
  floor4_step 8 3 6 1 2507 0 1931 1966 2015 2065 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_2_6_1) (fun _ => v8_3_5_1) (fun _ => v8_3_6_0) (fun _ => v7_4_6_1) (by decide)
theorem v8_3_7_0 : Floor4 α 8 3 7 0 2596 :=
  floor4_step 8 3 7 0 2596 0 2015 2015 0 2147 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_2_7_0) (fun _ => v8_3_6_0) (fun _ => floor_zero _) (fun _ => v7_4_7_0) (by decide)
theorem v8_4_0_6 : Floor4 α 8 4 0 6 2596 :=
  floor4_step 8 4 0 6 2596 0 2015 0 2015 2147 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_3_0_6) (fun _ => floor_zero _) (fun _ => v8_4_0_5) (fun _ => v7_5_0_6) (by decide)
theorem v8_4_1_5 : Floor4 α 8 4 1 5 2545 :=
  floor4_step 8 4 1 5 2545 0 1966 2015 1991 2100 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_3_1_5) (fun _ => v8_4_0_5) (fun _ => v8_4_1_4) (fun _ => v7_5_1_5) (by decide)
theorem v8_4_2_4 : Floor4 α 8 4 2 4 2558 :=
  floor4_step 8 4 2 4 2558 0 1978 1991 2004 2112 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_3_2_4) (fun _ => v8_4_1_4) (fun _ => v8_4_2_3) (fun _ => v7_5_2_4) (by decide)
theorem v8_4_3_3 : Floor4 α 8 4 3 3 2568 :=
  floor4_step 8 4 3 3 2568 0 1988 2004 2004 2121 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_3_3_3) (fun _ => v8_4_2_3) (fun _ => v8_4_3_2) (fun _ => v7_5_3_3) (by decide)
theorem v8_4_4_2 : Floor4 α 8 4 4 2 2558 :=
  floor4_step 8 4 4 2 2558 0 1978 2004 1991 2112 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_3_4_2) (fun _ => v8_4_3_2) (fun _ => v8_4_4_1) (fun _ => v7_5_4_2) (by decide)
theorem v8_4_5_1 : Floor4 α 8 4 5 1 2545 :=
  floor4_step 8 4 5 1 2545 0 1966 1991 2015 2100 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_3_5_1) (fun _ => v8_4_4_1) (fun _ => v8_4_5_0) (fun _ => v7_5_5_1) (by decide)
theorem v8_4_6_0 : Floor4 α 8 4 6 0 2596 :=
  floor4_step 8 4 6 0 2596 0 2015 2015 0 2147 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_3_6_0) (fun _ => v8_4_5_0) (fun _ => floor_zero _) (fun _ => v7_5_6_0) (by decide)
theorem v8_5_0_5 : Floor4 α 8 5 0 5 2596 :=
  floor4_step 8 5 0 5 2596 0 2015 0 2015 2147 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_4_0_5) (fun _ => floor_zero _) (fun _ => v8_5_0_4) (fun _ => v7_6_0_5) (by decide)
theorem v8_5_1_4 : Floor4 α 8 5 1 4 2572 :=
  floor4_step 8 5 1 4 2572 0 1991 2015 2007 2125 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_4_1_4) (fun _ => v8_5_0_4) (fun _ => v8_5_1_3) (fun _ => v7_6_1_4) (by decide)
theorem v8_5_2_3 : Floor4 α 8 5 2 3 2585 :=
  floor4_step 8 5 2 3 2585 0 2004 2007 2015 2137 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_4_2_3) (fun _ => v8_5_1_3) (fun _ => v8_5_2_2) (fun _ => v7_6_2_3) (by decide)
theorem v8_5_3_2 : Floor4 α 8 5 3 2 2585 :=
  floor4_step 8 5 3 2 2585 0 2004 2015 2007 2137 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_4_3_2) (fun _ => v8_5_2_2) (fun _ => v8_5_3_1) (fun _ => v7_6_3_2) (by decide)
theorem v8_5_4_1 : Floor4 α 8 5 4 1 2572 :=
  floor4_step 8 5 4 1 2572 0 1991 2007 2015 2125 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_4_4_1) (fun _ => v8_5_3_1) (fun _ => v8_5_4_0) (fun _ => v7_6_4_1) (by decide)
theorem v8_5_5_0 : Floor4 α 8 5 5 0 2596 :=
  floor4_step 8 5 5 0 2596 0 2015 2015 0 2147 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_4_5_0) (fun _ => v8_5_4_0) (fun _ => floor_zero _) (fun _ => v7_6_5_0) (by decide)
theorem v8_6_0_4 : Floor4 α 8 6 0 4 2596 :=
  floor4_step 8 6 0 4 2596 0 2015 0 2015 2147 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_5_0_4) (fun _ => floor_zero _) (fun _ => v8_6_0_3) (fun _ => v7_7_0_4) (by decide)
theorem v8_6_1_3 : Floor4 α 8 6 1 3 2589 :=
  floor4_step 8 6 1 3 2589 0 2007 2015 2015 2141 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_5_1_3) (fun _ => v8_6_0_3) (fun _ => v8_6_1_2) (fun _ => v7_7_1_3) (by decide)
theorem v8_6_2_2 : Floor4 α 8 6 2 2 2596 :=
  floor4_step 8 6 2 2 2596 0 2015 2015 2015 2147 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_5_2_2) (fun _ => v8_6_1_2) (fun _ => v8_6_2_1) (fun _ => v7_7_2_2) (by decide)
theorem v8_6_3_1 : Floor4 α 8 6 3 1 2589 :=
  floor4_step 8 6 3 1 2589 0 2007 2015 2015 2141 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_5_3_1) (fun _ => v8_6_2_1) (fun _ => v8_6_3_0) (fun _ => v7_7_3_1) (by decide)
theorem v8_6_4_0 : Floor4 α 8 6 4 0 2596 :=
  floor4_step 8 6 4 0 2596 0 2015 2015 0 2147 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_5_4_0) (fun _ => v8_6_3_0) (fun _ => floor_zero _) (fun _ => v7_7_4_0) (by decide)
theorem v8_7_0_3 : Floor4 α 8 7 0 3 2596 :=
  floor4_step 8 7 0 3 2596 0 2015 0 2015 2147 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_6_0_3) (fun _ => floor_zero _) (fun _ => v8_7_0_2) (fun _ => v7_8_0_3) (by decide)
theorem v8_7_1_2 : Floor4 α 8 7 1 2 2596 :=
  floor4_step 8 7 1 2 2596 0 2015 2015 2015 2147 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_6_1_2) (fun _ => v8_7_0_2) (fun _ => v8_7_1_1) (fun _ => v7_8_1_2) (by decide)
theorem v8_7_2_1 : Floor4 α 8 7 2 1 2596 :=
  floor4_step 8 7 2 1 2596 0 2015 2015 2015 2147 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_6_2_1) (fun _ => v8_7_1_1) (fun _ => v8_7_2_0) (fun _ => v7_8_2_1) (by decide)
theorem v8_7_3_0 : Floor4 α 8 7 3 0 2596 :=
  floor4_step 8 7 3 0 2596 0 2015 2015 0 2147 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_6_3_0) (fun _ => v8_7_2_0) (fun _ => floor_zero _) (fun _ => v7_8_3_0) (by decide)
theorem v8_8_0_2 : Floor4 α 8 8 0 2 2596 :=
  floor4_step 8 8 0 2 2596 0 2015 0 2015 2147 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_7_0_2) (fun _ => floor_zero _) (fun _ => v8_8_0_1) (fun _ => v7_9_0_2) (by decide)
theorem v8_8_1_1 : Floor4 α 8 8 1 1 2596 :=
  floor4_step 8 8 1 1 2596 0 2015 2015 2015 2147 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_7_1_1) (fun _ => v8_8_0_1) (fun _ => v8_8_1_0) (fun _ => v7_9_1_1) (by decide)
theorem v8_8_2_0 : Floor4 α 8 8 2 0 2596 :=
  floor4_step 8 8 2 0 2596 0 2015 2015 0 2147 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_7_2_0) (fun _ => v8_8_1_0) (fun _ => floor_zero _) (fun _ => v7_9_2_0) (by decide)
theorem v9_2_0_6 : Floor4 α 9 2 0 6 2445 :=
  floor4_step 9 2 0 6 2445 0 1883 0 1883 2015 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_1_0_6) (fun _ => floor_zero _) (fun _ => v9_2_0_5) (fun _ => v8_3_0_6) (by decide)
theorem v9_2_1_5 : Floor4 α 9 2 1 5 2392 :=
  floor4_step 9 2 1 5 2392 0 1834 1883 1858 1966 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_1_1_5) (fun _ => v9_2_0_5) (fun _ => v9_2_1_4) (fun _ => v8_3_1_5) (by decide)
theorem v9_2_2_4 : Floor4 α 9 2 2 4 2405 :=
  floor4_step 9 2 2 4 2405 0 1844 1858 1872 1978 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_1_2_4) (fun _ => v9_2_1_4) (fun _ => v9_2_2_3) (fun _ => v8_3_2_4) (by decide)
theorem v9_2_3_3 : Floor4 α 9 2 3 3 2416 :=
  floor4_step 9 2 3 3 2416 0 1855 1872 1872 1988 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_1_3_3) (fun _ => v9_2_2_3) (fun _ => v9_2_3_2) (fun _ => v8_3_3_3) (by decide)
theorem v9_2_4_2 : Floor4 α 9 2 4 2 2405 :=
  floor4_step 9 2 4 2 2405 0 1844 1872 1858 1978 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_1_4_2) (fun _ => v9_2_3_2) (fun _ => v9_2_4_1) (fun _ => v8_3_4_2) (by decide)
theorem v9_2_5_1 : Floor4 α 9 2 5 1 2392 :=
  floor4_step 9 2 5 1 2392 0 1834 1858 1883 1966 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_1_5_1) (fun _ => v9_2_4_1) (fun _ => v9_2_5_0) (fun _ => v8_3_5_1) (by decide)
theorem v9_2_6_0 : Floor4 α 9 2 6 0 2445 :=
  floor4_step 9 2 6 0 2445 0 1883 1883 0 2015 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_1_6_0) (fun _ => v9_2_5_0) (fun _ => floor_zero _) (fun _ => v8_3_6_0) (by decide)
theorem v9_3_0_5 : Floor4 α 9 3 0 5 2445 :=
  floor4_step 9 3 0 5 2445 0 1883 0 1883 2015 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_2_0_5) (fun _ => floor_zero _) (fun _ => v9_3_0_4) (fun _ => v8_4_0_5) (by decide)
theorem v9_3_1_4 : Floor4 α 9 3 1 4 2419 :=
  floor4_step 9 3 1 4 2419 0 1858 1883 1874 1991 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_2_1_4) (fun _ => v9_3_0_4) (fun _ => v9_3_1_3) (fun _ => v8_4_1_4) (by decide)
theorem v9_3_2_3 : Floor4 α 9 3 2 3 2433 :=
  floor4_step 9 3 2 3 2433 0 1872 1874 1883 2004 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_2_2_3) (fun _ => v9_3_1_3) (fun _ => v9_3_2_2) (fun _ => v8_4_2_3) (by decide)
theorem v9_3_3_2 : Floor4 α 9 3 3 2 2433 :=
  floor4_step 9 3 3 2 2433 0 1872 1883 1874 2004 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_2_3_2) (fun _ => v9_3_2_2) (fun _ => v9_3_3_1) (fun _ => v8_4_3_2) (by decide)
theorem v9_3_4_1 : Floor4 α 9 3 4 1 2419 :=
  floor4_step 9 3 4 1 2419 0 1858 1874 1883 1991 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_2_4_1) (fun _ => v9_3_3_1) (fun _ => v9_3_4_0) (fun _ => v8_4_4_1) (by decide)
theorem v9_3_5_0 : Floor4 α 9 3 5 0 2445 :=
  floor4_step 9 3 5 0 2445 0 1883 1883 0 2015 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_2_5_0) (fun _ => v9_3_4_0) (fun _ => floor_zero _) (fun _ => v8_4_5_0) (by decide)
theorem v9_4_0_4 : Floor4 α 9 4 0 4 2445 :=
  floor4_step 9 4 0 4 2445 0 1883 0 1883 2015 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_3_0_4) (fun _ => floor_zero _) (fun _ => v9_4_0_3) (fun _ => v8_5_0_4) (by decide)
theorem v9_4_1_3 : Floor4 α 9 4 1 3 2436 :=
  floor4_step 9 4 1 3 2436 0 1874 1883 1883 2007 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_3_1_3) (fun _ => v9_4_0_3) (fun _ => v9_4_1_2) (fun _ => v8_5_1_3) (by decide)
theorem v9_4_2_2 : Floor4 α 9 4 2 2 2445 :=
  floor4_step 9 4 2 2 2445 0 1883 1883 1883 2015 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_3_2_2) (fun _ => v9_4_1_2) (fun _ => v9_4_2_1) (fun _ => v8_5_2_2) (by decide)
theorem v9_4_3_1 : Floor4 α 9 4 3 1 2436 :=
  floor4_step 9 4 3 1 2436 0 1874 1883 1883 2007 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_3_3_1) (fun _ => v9_4_2_1) (fun _ => v9_4_3_0) (fun _ => v8_5_3_1) (by decide)
theorem v9_4_4_0 : Floor4 α 9 4 4 0 2445 :=
  floor4_step 9 4 4 0 2445 0 1883 1883 0 2015 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_3_4_0) (fun _ => v9_4_3_0) (fun _ => floor_zero _) (fun _ => v8_5_4_0) (by decide)
theorem v9_5_0_3 : Floor4 α 9 5 0 3 2445 :=
  floor4_step 9 5 0 3 2445 0 1883 0 1883 2015 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_4_0_3) (fun _ => floor_zero _) (fun _ => v9_5_0_2) (fun _ => v8_6_0_3) (by decide)
theorem v9_5_1_2 : Floor4 α 9 5 1 2 2445 :=
  floor4_step 9 5 1 2 2445 0 1883 1883 1883 2015 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_4_1_2) (fun _ => v9_5_0_2) (fun _ => v9_5_1_1) (fun _ => v8_6_1_2) (by decide)
theorem v9_5_2_1 : Floor4 α 9 5 2 1 2445 :=
  floor4_step 9 5 2 1 2445 0 1883 1883 1883 2015 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_4_2_1) (fun _ => v9_5_1_1) (fun _ => v9_5_2_0) (fun _ => v8_6_2_1) (by decide)
theorem v9_5_3_0 : Floor4 α 9 5 3 0 2445 :=
  floor4_step 9 5 3 0 2445 0 1883 1883 0 2015 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_4_3_0) (fun _ => v9_5_2_0) (fun _ => floor_zero _) (fun _ => v8_6_3_0) (by decide)
theorem v9_6_0_2 : Floor4 α 9 6 0 2 2445 :=
  floor4_step 9 6 0 2 2445 0 1883 0 1883 2015 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_5_0_2) (fun _ => floor_zero _) (fun _ => v9_6_0_1) (fun _ => v8_7_0_2) (by decide)
theorem v9_6_1_1 : Floor4 α 9 6 1 1 2445 :=
  floor4_step 9 6 1 1 2445 0 1883 1883 1883 2015 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_5_1_1) (fun _ => v9_6_0_1) (fun _ => v9_6_1_0) (fun _ => v8_7_1_1) (by decide)
theorem v9_6_2_0 : Floor4 α 9 6 2 0 2445 :=
  floor4_step 9 6 2 0 2445 0 1883 1883 0 2015 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_5_2_0) (fun _ => v9_6_1_0) (fun _ => floor_zero _) (fun _ => v8_7_2_0) (by decide)
theorem v9_7_0_1 : Floor4 α 9 7 0 1 2445 :=
  floor4_step 9 7 0 1 2445 0 1883 0 1883 2015 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_6_0_1) (fun _ => floor_zero _) (fun _ => v9_7_0_0) (fun _ => v8_8_0_1) (by decide)
theorem v9_7_1_0 : Floor4 α 9 7 1 0 2445 :=
  floor4_step 9 7 1 0 2445 0 1883 1883 0 2015 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_6_1_0) (fun _ => v9_7_0_0) (fun _ => floor_zero _) (fun _ => v8_8_1_0) (by decide)
theorem v9_8_0_0 : Floor4 α 9 8 0 0 2445 :=
  floor4_step 9 8 0 0 2445 0 1883 0 0 2015 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_7_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_9_0_0) (by decide)
theorem v10_2_0_4 : Floor4 α 10 2 0 4 2294 :=
  floor4_step 10 2 0 4 2294 0 1751 0 1751 1883 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_1_0_4) (fun _ => floor_zero _) (fun _ => v10_2_0_3) (fun _ => v9_3_0_4) (by decide)
theorem v10_2_1_3 : Floor4 α 10 2 1 3 2285 :=
  floor4_step 10 2 1 3 2285 0 1743 1751 1751 1874 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_1_1_3) (fun _ => v10_2_0_3) (fun _ => v10_2_1_2) (fun _ => v9_3_1_3) (by decide)
theorem v10_2_2_2 : Floor4 α 10 2 2 2 2294 :=
  floor4_step 10 2 2 2 2294 0 1751 1751 1751 1883 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_1_2_2) (fun _ => v10_2_1_2) (fun _ => v10_2_2_1) (fun _ => v9_3_2_2) (by decide)
theorem v10_2_3_1 : Floor4 α 10 2 3 1 2285 :=
  floor4_step 10 2 3 1 2285 0 1743 1751 1751 1874 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_1_3_1) (fun _ => v10_2_2_1) (fun _ => v10_2_3_0) (fun _ => v9_3_3_1) (by decide)
theorem v10_2_4_0 : Floor4 α 10 2 4 0 2294 :=
  floor4_step 10 2 4 0 2294 0 1751 1751 0 1883 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_1_4_0) (fun _ => v10_2_3_0) (fun _ => floor_zero _) (fun _ => v9_3_4_0) (by decide)
theorem v10_3_0_3 : Floor4 α 10 3 0 3 2294 :=
  floor4_step 10 3 0 3 2294 0 1751 0 1751 1883 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_2_0_3) (fun _ => floor_zero _) (fun _ => v10_3_0_2) (fun _ => v9_4_0_3) (by decide)
theorem v10_3_1_2 : Floor4 α 10 3 1 2 2294 :=
  floor4_step 10 3 1 2 2294 0 1751 1751 1751 1883 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_2_1_2) (fun _ => v10_3_0_2) (fun _ => v10_3_1_1) (fun _ => v9_4_1_2) (by decide)
theorem v10_3_2_1 : Floor4 α 10 3 2 1 2294 :=
  floor4_step 10 3 2 1 2294 0 1751 1751 1751 1883 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_2_2_1) (fun _ => v10_3_1_1) (fun _ => v10_3_2_0) (fun _ => v9_4_2_1) (by decide)
theorem v10_3_3_0 : Floor4 α 10 3 3 0 2294 :=
  floor4_step 10 3 3 0 2294 0 1751 1751 0 1883 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_2_3_0) (fun _ => v10_3_2_0) (fun _ => floor_zero _) (fun _ => v9_4_3_0) (by decide)
theorem v10_4_0_2 : Floor4 α 10 4 0 2 2294 :=
  floor4_step 10 4 0 2 2294 0 1751 0 1751 1883 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_3_0_2) (fun _ => floor_zero _) (fun _ => v10_4_0_1) (fun _ => v9_5_0_2) (by decide)
theorem v10_4_1_1 : Floor4 α 10 4 1 1 2294 :=
  floor4_step 10 4 1 1 2294 0 1751 1751 1751 1883 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_3_1_1) (fun _ => v10_4_0_1) (fun _ => v10_4_1_0) (fun _ => v9_5_1_1) (by decide)
theorem v10_4_2_0 : Floor4 α 10 4 2 0 2294 :=
  floor4_step 10 4 2 0 2294 0 1751 1751 0 1883 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_3_2_0) (fun _ => v10_4_1_0) (fun _ => floor_zero _) (fun _ => v9_5_2_0) (by decide)
theorem v10_5_0_1 : Floor4 α 10 5 0 1 2294 :=
  floor4_step 10 5 0 1 2294 0 1751 0 1751 1883 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_4_0_1) (fun _ => floor_zero _) (fun _ => v10_5_0_0) (fun _ => v9_6_0_1) (by decide)
theorem v10_5_1_0 : Floor4 α 10 5 1 0 2294 :=
  floor4_step 10 5 1 0 2294 0 1751 1751 0 1883 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_4_1_0) (fun _ => v10_5_0_0) (fun _ => floor_zero _) (fun _ => v9_6_1_0) (by decide)
theorem v10_6_0_0 : Floor4 α 10 6 0 0 2294 :=
  floor4_step 10 6 0 0 2294 0 1751 0 0 1883 (by decide)
    (fun _ => floor_zero _) (fun _ => v10_5_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_7_0_0) (by decide)
theorem v11_2_0_2 : Floor4 α 11 2 0 2 2144 :=
  floor4_step 11 2 0 2 2144 0 1622 0 1622 1751 (by decide)
    (fun _ => floor_zero _) (fun _ => v11_1_0_2) (fun _ => floor_zero _) (fun _ => v11_2_0_1) (fun _ => v10_3_0_2) (by decide)
theorem v11_2_1_1 : Floor4 α 11 2 1 1 2144 :=
  floor4_step 11 2 1 1 2144 0 1622 1622 1622 1751 (by decide)
    (fun _ => floor_zero _) (fun _ => v11_1_1_1) (fun _ => v11_2_0_1) (fun _ => v11_2_1_0) (fun _ => v10_3_1_1) (by decide)
theorem v11_2_2_0 : Floor4 α 11 2 2 0 2144 :=
  floor4_step 11 2 2 0 2144 0 1622 1622 0 1751 (by decide)
    (fun _ => floor_zero _) (fun _ => v11_1_2_0) (fun _ => v11_2_1_0) (fun _ => floor_zero _) (fun _ => v10_3_2_0) (by decide)
theorem v11_3_0_1 : Floor4 α 11 3 0 1 2144 :=
  floor4_step 11 3 0 1 2144 0 1622 0 1622 1751 (by decide)
    (fun _ => floor_zero _) (fun _ => v11_2_0_1) (fun _ => floor_zero _) (fun _ => v11_3_0_0) (fun _ => v10_4_0_1) (by decide)
theorem v11_3_1_0 : Floor4 α 11 3 1 0 2144 :=
  floor4_step 11 3 1 0 2144 0 1622 1622 0 1751 (by decide)
    (fun _ => floor_zero _) (fun _ => v11_2_1_0) (fun _ => v11_3_0_0) (fun _ => floor_zero _) (fun _ => v10_4_1_0) (by decide)
theorem v11_4_0_0 : Floor4 α 11 4 0 0 2144 :=
  floor4_step 11 4 0 0 2144 0 1622 0 0 1751 (by decide)
    (fun _ => floor_zero _) (fun _ => v11_3_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_5_0_0) (by decide)
theorem v12_2_0_0 : Floor4 α 12 2 0 0 1997 :=
  floor4_step 12 2 0 0 1997 0 1504 0 0 1622 (by decide)
    (fun _ => floor_zero _) (fun _ => v12_1_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v11_3_0_0) (by decide)
end SharpHyperbola.Mixed
