import SevenMixedTable27M26
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_0_0_27 : Floor4 α 0 0 0 27 4714 :=
  floor4_step 0 0 0 27 4714 0 0 0 3841 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_26) (fun _ => floor_zero _) (by decide)
theorem v0_0_1_26 : Floor4 α 0 0 1 26 3841 :=
  floor4_step 0 0 1 26 3841 0 0 3841 3102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_26) (fun _ => v0_0_1_25) (fun _ => floor_zero _) (by decide)
theorem v0_0_2_25 : Floor4 α 0 0 2 25 3256 :=
  floor4_step 0 0 2 25 3256 0 0 3102 2617 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_1_25) (fun _ => v0_0_2_24) (fun _ => floor_zero _) (by decide)
theorem v0_0_3_24 : Floor4 α 0 0 3 24 2862 :=
  floor4_step 0 0 3 24 2862 0 0 2617 2296 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_2_24) (fun _ => v0_0_3_23) (fun _ => floor_zero _) (by decide)
theorem v0_0_4_23 : Floor4 α 0 0 4 23 2595 :=
  floor4_step 0 0 4 23 2595 0 0 2296 2082 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_3_23) (fun _ => v0_0_4_22) (fun _ => floor_zero _) (by decide)
theorem v0_0_5_22 : Floor4 α 0 0 5 22 2412 :=
  floor4_step 0 0 5 22 2412 0 0 2082 1938 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_4_22) (fun _ => v0_0_5_21) (fun _ => floor_zero _) (by decide)
theorem v0_0_6_21 : Floor4 α 0 0 6 21 2285 :=
  floor4_step 0 0 6 21 2285 0 0 1938 1840 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_5_21) (fun _ => v0_0_6_20) (fun _ => floor_zero _) (by decide)
theorem v0_0_7_20 : Floor4 α 0 0 7 20 2198 :=
  floor4_step 0 0 7 20 2198 0 0 1840 1773 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_6_20) (fun _ => v0_0_7_19) (fun _ => floor_zero _) (by decide)
theorem v0_0_8_19 : Floor4 α 0 0 8 19 2136 :=
  floor4_step 0 0 8 19 2136 0 0 1773 1726 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_7_19) (fun _ => v0_0_8_18) (fun _ => floor_zero _) (by decide)
theorem v0_0_9_18 : Floor4 α 0 0 9 18 2093 :=
  floor4_step 0 0 9 18 2093 0 0 1726 1694 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_8_18) (fun _ => v0_0_9_17) (fun _ => floor_zero _) (by decide)
theorem v0_0_10_17 : Floor4 α 0 0 10 17 2063 :=
  floor4_step 0 0 10 17 2063 0 0 1694 1673 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_9_17) (fun _ => v0_0_10_16) (fun _ => floor_zero _) (by decide)
theorem v0_0_11_16 : Floor4 α 0 0 11 16 2044 :=
  floor4_step 0 0 11 16 2044 0 0 1673 1659 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_10_16) (fun _ => v0_0_11_15) (fun _ => floor_zero _) (by decide)
theorem v0_0_12_15 : Floor4 α 0 0 12 15 2032 :=
  floor4_step 0 0 12 15 2032 0 0 1659 1652 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_11_15) (fun _ => v0_0_12_14) (fun _ => floor_zero _) (by decide)
theorem v0_0_13_14 : Floor4 α 0 0 13 14 2027 :=
  floor4_step 0 0 13 14 2027 0 0 1652 1650 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_12_14) (fun _ => v0_0_13_13) (fun _ => floor_zero _) (by decide)
theorem v0_0_14_13 : Floor4 α 0 0 14 13 2027 :=
  floor4_step 0 0 14 13 2027 0 0 1650 1652 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_13_13) (fun _ => v0_0_14_12) (fun _ => floor_zero _) (by decide)
theorem v0_0_15_12 : Floor4 α 0 0 15 12 2032 :=
  floor4_step 0 0 15 12 2032 0 0 1652 1659 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_14_12) (fun _ => v0_0_15_11) (fun _ => floor_zero _) (by decide)
theorem v0_0_16_11 : Floor4 α 0 0 16 11 2044 :=
  floor4_step 0 0 16 11 2044 0 0 1659 1673 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_15_11) (fun _ => v0_0_16_10) (fun _ => floor_zero _) (by decide)
theorem v0_0_17_10 : Floor4 α 0 0 17 10 2063 :=
  floor4_step 0 0 17 10 2063 0 0 1673 1694 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_16_10) (fun _ => v0_0_17_9) (fun _ => floor_zero _) (by decide)
theorem v0_0_18_9 : Floor4 α 0 0 18 9 2093 :=
  floor4_step 0 0 18 9 2093 0 0 1694 1726 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_17_9) (fun _ => v0_0_18_8) (fun _ => floor_zero _) (by decide)
theorem v0_0_19_8 : Floor4 α 0 0 19 8 2136 :=
  floor4_step 0 0 19 8 2136 0 0 1726 1773 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_18_8) (fun _ => v0_0_19_7) (fun _ => floor_zero _) (by decide)
theorem v0_0_20_7 : Floor4 α 0 0 20 7 2198 :=
  floor4_step 0 0 20 7 2198 0 0 1773 1840 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_19_7) (fun _ => v0_0_20_6) (fun _ => floor_zero _) (by decide)
theorem v0_0_21_6 : Floor4 α 0 0 21 6 2285 :=
  floor4_step 0 0 21 6 2285 0 0 1840 1938 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_20_6) (fun _ => v0_0_21_5) (fun _ => floor_zero _) (by decide)
theorem v0_0_22_5 : Floor4 α 0 0 22 5 2412 :=
  floor4_step 0 0 22 5 2412 0 0 1938 2082 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_21_5) (fun _ => v0_0_22_4) (fun _ => floor_zero _) (by decide)
theorem v0_0_23_4 : Floor4 α 0 0 23 4 2595 :=
  floor4_step 0 0 23 4 2595 0 0 2082 2296 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_22_4) (fun _ => v0_0_23_3) (fun _ => floor_zero _) (by decide)
theorem v0_0_24_3 : Floor4 α 0 0 24 3 2862 :=
  floor4_step 0 0 24 3 2862 0 0 2296 2617 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_23_3) (fun _ => v0_0_24_2) (fun _ => floor_zero _) (by decide)
theorem v0_0_25_2 : Floor4 α 0 0 25 2 3256 :=
  floor4_step 0 0 25 2 3256 0 0 2617 3102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_24_2) (fun _ => v0_0_25_1) (fun _ => floor_zero _) (by decide)
theorem v0_0_26_1 : Floor4 α 0 0 26 1 3841 :=
  floor4_step 0 0 26 1 3841 0 0 3102 3841 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_25_1) (fun _ => v0_0_26_0) (fun _ => floor_zero _) (by decide)
theorem v0_0_27_0 : Floor4 α 0 0 27 0 4714 :=
  floor4_step 0 0 27 0 4714 0 0 3841 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_26_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_0_0_25 : Floor4 α 1 0 0 25 4525 :=
  floor4_step 1 0 0 25 4525 0 0 0 3674 3841 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_0_24) (fun _ => v0_1_0_25) (by decide)
theorem v1_0_1_24 : Floor4 α 1 0 1 24 3674 :=
  floor4_step 1 0 1 24 3674 0 0 3674 2956 3102 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_0_24) (fun _ => v1_0_1_23) (fun _ => v0_1_1_24) (by decide)
theorem v1_0_2_23 : Floor4 α 1 0 2 23 3105 :=
  floor4_step 1 0 2 23 3105 0 0 2956 2485 2617 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_1_23) (fun _ => v1_0_2_22) (fun _ => v0_1_2_23) (by decide)
theorem v1_0_3_22 : Floor4 α 1 0 3 22 2721 :=
  floor4_step 1 0 3 22 2721 0 0 2485 2173 2296 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_2_22) (fun _ => v1_0_3_21) (fun _ => v0_1_3_22) (by decide)
theorem v1_0_4_21 : Floor4 α 1 0 4 21 2462 :=
  floor4_step 1 0 4 21 2462 0 0 2173 1967 2082 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_3_21) (fun _ => v1_0_4_20) (fun _ => v0_1_4_21) (by decide)
theorem v1_0_5_20 : Floor4 α 1 0 5 20 2286 :=
  floor4_step 1 0 5 20 2286 0 0 1967 1828 1938 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_4_20) (fun _ => v1_0_5_19) (fun _ => v0_1_5_20) (by decide)
theorem v1_0_6_19 : Floor4 α 1 0 6 19 2163 :=
  floor4_step 1 0 6 19 2163 0 0 1828 1733 1840 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_5_19) (fun _ => v1_0_6_18) (fun _ => v0_1_6_19) (by decide)
theorem v1_0_7_18 : Floor4 α 1 0 7 18 2078 :=
  floor4_step 1 0 7 18 2078 0 0 1733 1668 1773 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_6_18) (fun _ => v1_0_7_17) (fun _ => v0_1_7_18) (by decide)
theorem v1_0_8_17 : Floor4 α 1 0 8 17 2019 :=
  floor4_step 1 0 8 17 2019 0 0 1668 1624 1726 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_7_17) (fun _ => v1_0_8_16) (fun _ => v0_1_8_17) (by decide)
theorem v1_0_9_16 : Floor4 α 1 0 9 16 1978 :=
  floor4_step 1 0 9 16 1978 0 0 1624 1594 1694 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_8_16) (fun _ => v1_0_9_15) (fun _ => v0_1_9_16) (by decide)
theorem v1_0_10_15 : Floor4 α 1 0 10 15 1951 :=
  floor4_step 1 0 10 15 1951 0 0 1594 1575 1673 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_9_15) (fun _ => v1_0_10_14) (fun _ => v0_1_10_15) (by decide)
theorem v1_0_11_14 : Floor4 α 1 0 11 14 1935 :=
  floor4_step 1 0 11 14 1935 0 0 1575 1565 1659 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_10_14) (fun _ => v1_0_11_13) (fun _ => v0_1_11_14) (by decide)
theorem v1_0_12_13 : Floor4 α 1 0 12 13 1927 :=
  floor4_step 1 0 12 13 1927 0 0 1565 1561 1653 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_11_13) (fun _ => v1_0_12_12) (fun _ => v0_1_12_13) (by decide)
theorem v1_0_13_12 : Floor4 α 1 0 13 12 1927 :=
  floor4_step 1 0 13 12 1927 0 0 1561 1565 1653 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_12_12) (fun _ => v1_0_13_11) (fun _ => v0_1_13_12) (by decide)
theorem v1_0_14_11 : Floor4 α 1 0 14 11 1935 :=
  floor4_step 1 0 14 11 1935 0 0 1565 1575 1659 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_13_11) (fun _ => v1_0_14_10) (fun _ => v0_1_14_11) (by decide)
theorem v1_0_15_10 : Floor4 α 1 0 15 10 1951 :=
  floor4_step 1 0 15 10 1951 0 0 1575 1594 1673 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_14_10) (fun _ => v1_0_15_9) (fun _ => v0_1_15_10) (by decide)
theorem v1_0_16_9 : Floor4 α 1 0 16 9 1978 :=
  floor4_step 1 0 16 9 1978 0 0 1594 1624 1694 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_15_9) (fun _ => v1_0_16_8) (fun _ => v0_1_16_9) (by decide)
theorem v1_0_17_8 : Floor4 α 1 0 17 8 2019 :=
  floor4_step 1 0 17 8 2019 0 0 1624 1668 1726 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_16_8) (fun _ => v1_0_17_7) (fun _ => v0_1_17_8) (by decide)
theorem v1_0_18_7 : Floor4 α 1 0 18 7 2078 :=
  floor4_step 1 0 18 7 2078 0 0 1668 1733 1773 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_17_7) (fun _ => v1_0_18_6) (fun _ => v0_1_18_7) (by decide)
theorem v1_0_19_6 : Floor4 α 1 0 19 6 2163 :=
  floor4_step 1 0 19 6 2163 0 0 1733 1828 1840 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_18_6) (fun _ => v1_0_19_5) (fun _ => v0_1_19_6) (by decide)
theorem v1_0_20_5 : Floor4 α 1 0 20 5 2286 :=
  floor4_step 1 0 20 5 2286 0 0 1828 1967 1938 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_19_5) (fun _ => v1_0_20_4) (fun _ => v0_1_20_5) (by decide)
theorem v1_0_21_4 : Floor4 α 1 0 21 4 2462 :=
  floor4_step 1 0 21 4 2462 0 0 1967 2173 2082 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_20_4) (fun _ => v1_0_21_3) (fun _ => v0_1_21_4) (by decide)
theorem v1_0_22_3 : Floor4 α 1 0 22 3 2721 :=
  floor4_step 1 0 22 3 2721 0 0 2173 2485 2296 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_21_3) (fun _ => v1_0_22_2) (fun _ => v0_1_22_3) (by decide)
theorem v1_0_23_2 : Floor4 α 1 0 23 2 3105 :=
  floor4_step 1 0 23 2 3105 0 0 2485 2956 2617 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_22_2) (fun _ => v1_0_23_1) (fun _ => v0_1_23_2) (by decide)
theorem v1_0_24_1 : Floor4 α 1 0 24 1 3674 :=
  floor4_step 1 0 24 1 3674 0 0 2956 3674 3102 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_23_1) (fun _ => v1_0_24_0) (fun _ => v0_1_24_1) (by decide)
theorem v1_0_25_0 : Floor4 α 1 0 25 0 4525 :=
  floor4_step 1 0 25 0 4525 0 0 3674 0 3841 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_24_0) (fun _ => floor_zero _) (fun _ => v0_1_25_0) (by decide)
theorem v2_0_0_23 : Floor4 α 2 0 0 23 4342 :=
  floor4_step 2 0 0 23 4342 0 0 0 3514 3674 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_22) (fun _ => v1_1_0_23) (by decide)
theorem v2_0_1_22 : Floor4 α 2 0 1 22 3514 :=
  floor4_step 2 0 1 22 3514 0 0 3514 2816 2956 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_22) (fun _ => v2_0_1_21) (fun _ => v1_1_1_22) (by decide)
theorem v2_0_2_21 : Floor4 α 2 0 2 21 2958 :=
  floor4_step 2 0 2 21 2958 0 0 2816 2357 2485 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_1_21) (fun _ => v2_0_2_20) (fun _ => v1_1_2_21) (by decide)
theorem v2_0_3_20 : Floor4 α 2 0 3 20 2584 :=
  floor4_step 2 0 3 20 2584 0 0 2357 2054 2173 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_2_20) (fun _ => v2_0_3_19) (fun _ => v1_1_3_20) (by decide)
theorem v2_0_4_19 : Floor4 α 2 0 4 19 2333 :=
  floor4_step 2 0 4 19 2333 0 0 2054 1854 1967 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_3_19) (fun _ => v2_0_4_18) (fun _ => v1_1_4_19) (by decide)
theorem v2_0_5_18 : Floor4 α 2 0 5 18 2161 :=
  floor4_step 2 0 5 18 2161 0 0 1854 1720 1828 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_4_18) (fun _ => v2_0_5_17) (fun _ => v1_1_5_18) (by decide)
theorem v2_0_6_17 : Floor4 α 2 0 6 17 2043 :=
  floor4_step 2 0 6 17 2043 0 0 1720 1628 1733 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_5_17) (fun _ => v2_0_6_16) (fun _ => v1_1_6_17) (by decide)
theorem v2_0_7_16 : Floor4 α 2 0 7 16 1961 :=
  floor4_step 2 0 7 16 1961 0 0 1628 1566 1668 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_6_16) (fun _ => v2_0_7_15) (fun _ => v1_1_7_16) (by decide)
theorem v2_0_8_15 : Floor4 α 2 0 8 15 1904 :=
  floor4_step 2 0 8 15 1904 0 0 1566 1524 1624 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_7_15) (fun _ => v2_0_8_14) (fun _ => v1_1_8_15) (by decide)
theorem v2_0_9_14 : Floor4 α 2 0 9 14 1867 :=
  floor4_step 2 0 9 14 1867 0 0 1524 1498 1594 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_8_14) (fun _ => v2_0_9_13) (fun _ => v1_1_9_14) (by decide)
theorem v2_0_10_13 : Floor4 α 2 0 10 13 1844 :=
  floor4_step 2 0 10 13 1844 0 0 1498 1483 1576 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_9_13) (fun _ => v2_0_10_12) (fun _ => v1_1_10_13) (by decide)
theorem v2_0_11_12 : Floor4 α 2 0 11 12 1833 :=
  floor4_step 2 0 11 12 1833 0 0 1483 1478 1567 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_10_12) (fun _ => v2_0_11_11) (fun _ => v1_1_11_12) (by decide)
theorem v2_0_12_11 : Floor4 α 2 0 12 11 1833 :=
  floor4_step 2 0 12 11 1833 0 0 1478 1483 1567 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_11_11) (fun _ => v2_0_12_10) (fun _ => v1_1_12_11) (by decide)
theorem v2_0_13_10 : Floor4 α 2 0 13 10 1844 :=
  floor4_step 2 0 13 10 1844 0 0 1483 1498 1576 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_12_10) (fun _ => v2_0_13_9) (fun _ => v1_1_13_10) (by decide)
theorem v2_0_14_9 : Floor4 α 2 0 14 9 1867 :=
  floor4_step 2 0 14 9 1867 0 0 1498 1524 1594 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_13_9) (fun _ => v2_0_14_8) (fun _ => v1_1_14_9) (by decide)
theorem v2_0_15_8 : Floor4 α 2 0 15 8 1904 :=
  floor4_step 2 0 15 8 1904 0 0 1524 1566 1624 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_14_8) (fun _ => v2_0_15_7) (fun _ => v1_1_15_8) (by decide)
theorem v2_0_16_7 : Floor4 α 2 0 16 7 1961 :=
  floor4_step 2 0 16 7 1961 0 0 1566 1628 1668 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_15_7) (fun _ => v2_0_16_6) (fun _ => v1_1_16_7) (by decide)
theorem v2_0_17_6 : Floor4 α 2 0 17 6 2043 :=
  floor4_step 2 0 17 6 2043 0 0 1628 1720 1733 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_16_6) (fun _ => v2_0_17_5) (fun _ => v1_1_17_6) (by decide)
theorem v2_0_18_5 : Floor4 α 2 0 18 5 2161 :=
  floor4_step 2 0 18 5 2161 0 0 1720 1854 1828 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_17_5) (fun _ => v2_0_18_4) (fun _ => v1_1_18_5) (by decide)
theorem v2_0_19_4 : Floor4 α 2 0 19 4 2333 :=
  floor4_step 2 0 19 4 2333 0 0 1854 2054 1967 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_18_4) (fun _ => v2_0_19_3) (fun _ => v1_1_19_4) (by decide)
theorem v2_0_20_3 : Floor4 α 2 0 20 3 2584 :=
  floor4_step 2 0 20 3 2584 0 0 2054 2357 2173 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_19_3) (fun _ => v2_0_20_2) (fun _ => v1_1_20_3) (by decide)
theorem v2_0_21_2 : Floor4 α 2 0 21 2 2958 :=
  floor4_step 2 0 21 2 2958 0 0 2357 2816 2485 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_20_2) (fun _ => v2_0_21_1) (fun _ => v1_1_21_2) (by decide)
theorem v2_0_22_1 : Floor4 α 2 0 22 1 3514 :=
  floor4_step 2 0 22 1 3514 0 0 2816 3514 2956 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_21_1) (fun _ => v2_0_22_0) (fun _ => v1_1_22_1) (by decide)
theorem v2_0_23_0 : Floor4 α 2 0 23 0 4342 :=
  floor4_step 2 0 23 0 4342 0 0 3514 0 3674 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_22_0) (fun _ => floor_zero _) (fun _ => v1_1_23_0) (by decide)
theorem v3_0_0_21 : Floor4 α 3 0 0 21 4162 :=
  floor4_step 3 0 0 21 4162 0 0 0 3356 3514 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_20) (fun _ => v2_1_0_21) (by decide)
theorem v3_0_1_20 : Floor4 α 3 0 1 20 3356 :=
  floor4_step 3 0 1 20 3356 0 0 3356 2679 2816 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_20) (fun _ => v3_0_1_19) (fun _ => v2_1_1_20) (by decide)
theorem v3_0_2_19 : Floor4 α 3 0 2 19 2819 :=
  floor4_step 3 0 2 19 2819 0 0 2679 2237 2359 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_1_19) (fun _ => v3_0_2_18) (fun _ => v2_1_2_19) (by decide)
theorem v3_0_3_18 : Floor4 α 3 0 3 18 2460 :=
  floor4_step 3 0 3 18 2460 0 0 2237 1947 2058 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_2_18) (fun _ => v3_0_3_17) (fun _ => v2_1_3_18) (by decide)
theorem v3_0_4_17 : Floor4 α 3 0 4 17 2217 :=
  floor4_step 3 0 4 17 2217 0 0 1947 1754 1858 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_3_17) (fun _ => v3_0_4_16) (fun _ => v2_1_4_17) (by decide)
theorem v3_0_5_16 : Floor4 α 3 0 5 16 2053 :=
  floor4_step 3 0 5 16 2053 0 0 1754 1627 1725 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_4_16) (fun _ => v3_0_5_15) (fun _ => v2_1_5_16) (by decide)
theorem v3_0_6_15 : Floor4 α 3 0 6 15 1942 :=
  floor4_step 3 0 6 15 1942 0 0 1627 1543 1634 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_5_15) (fun _ => v3_0_6_14) (fun _ => v2_1_6_15) (by decide)
theorem v3_0_7_14 : Floor4 α 3 0 7 14 1868 :=
  floor4_step 3 0 7 14 1868 0 0 1543 1488 1574 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_6_14) (fun _ => v3_0_7_13) (fun _ => v2_1_7_14) (by decide)
theorem v3_0_8_13 : Floor4 α 3 0 8 13 1821 :=
  floor4_step 3 0 8 13 1821 0 0 1488 1456 1535 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_7_13) (fun _ => v3_0_8_12) (fun _ => v2_1_8_13) (by decide)
theorem v3_0_9_12 : Floor4 α 3 0 9 12 1793 :=
  floor4_step 3 0 9 12 1793 0 0 1456 1438 1512 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_8_12) (fun _ => v3_0_9_11) (fun _ => v2_1_9_12) (by decide)
theorem v3_0_10_11 : Floor4 α 3 0 10 11 1779 :=
  floor4_step 3 0 10 11 1779 0 0 1438 1432 1501 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_9_11) (fun _ => v3_0_10_10) (fun _ => v2_1_10_11) (by decide)
theorem v3_0_11_10 : Floor4 α 3 0 11 10 1779 :=
  floor4_step 3 0 11 10 1779 0 0 1432 1438 1501 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_10_10) (fun _ => v3_0_11_9) (fun _ => v2_1_11_10) (by decide)
theorem v3_0_12_9 : Floor4 α 3 0 12 9 1793 :=
  floor4_step 3 0 12 9 1793 0 0 1438 1456 1512 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_11_9) (fun _ => v3_0_12_8) (fun _ => v2_1_12_9) (by decide)
theorem v3_0_13_8 : Floor4 α 3 0 13 8 1821 :=
  floor4_step 3 0 13 8 1821 0 0 1456 1488 1535 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_12_8) (fun _ => v3_0_13_7) (fun _ => v2_1_13_8) (by decide)
theorem v3_0_14_7 : Floor4 α 3 0 14 7 1868 :=
  floor4_step 3 0 14 7 1868 0 0 1488 1543 1574 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_13_7) (fun _ => v3_0_14_6) (fun _ => v2_1_14_7) (by decide)
theorem v3_0_15_6 : Floor4 α 3 0 15 6 1942 :=
  floor4_step 3 0 15 6 1942 0 0 1543 1627 1634 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_14_6) (fun _ => v3_0_15_5) (fun _ => v2_1_15_6) (by decide)
theorem v3_0_16_5 : Floor4 α 3 0 16 5 2053 :=
  floor4_step 3 0 16 5 2053 0 0 1627 1754 1725 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_15_5) (fun _ => v3_0_16_4) (fun _ => v2_1_16_5) (by decide)
theorem v3_0_17_4 : Floor4 α 3 0 17 4 2217 :=
  floor4_step 3 0 17 4 2217 0 0 1754 1947 1858 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_16_4) (fun _ => v3_0_17_3) (fun _ => v2_1_17_4) (by decide)
theorem v3_0_18_3 : Floor4 α 3 0 18 3 2460 :=
  floor4_step 3 0 18 3 2460 0 0 1947 2237 2058 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_17_3) (fun _ => v3_0_18_2) (fun _ => v2_1_18_3) (by decide)
theorem v3_0_19_2 : Floor4 α 3 0 19 2 2819 :=
  floor4_step 3 0 19 2 2819 0 0 2237 2679 2359 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_18_2) (fun _ => v3_0_19_1) (fun _ => v2_1_19_2) (by decide)
theorem v3_0_20_1 : Floor4 α 3 0 20 1 3356 :=
  floor4_step 3 0 20 1 3356 0 0 2679 3356 2816 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_19_1) (fun _ => v3_0_20_0) (fun _ => v2_1_20_1) (by decide)
theorem v3_0_21_0 : Floor4 α 3 0 21 0 4162 :=
  floor4_step 3 0 21 0 4162 0 0 3356 0 3514 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_20_0) (fun _ => floor_zero _) (fun _ => v2_1_21_0) (by decide)
theorem v4_0_0_19 : Floor4 α 4 0 0 19 3986 :=
  floor4_step 4 0 0 19 3986 0 0 0 3202 3356 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_18) (fun _ => v3_1_0_19) (by decide)
theorem v4_0_1_18 : Floor4 α 4 0 1 18 3213 :=
  floor4_step 4 0 1 18 3213 0 0 3202 2555 2685 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_18) (fun _ => v4_0_1_17) (fun _ => v3_1_1_18) (by decide)
theorem v4_0_2_17 : Floor4 α 4 0 2 17 2705 :=
  floor4_step 4 0 2 17 2705 0 0 2555 2140 2250 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_1_17) (fun _ => v4_0_2_16) (fun _ => v3_1_2_17) (by decide)
theorem v4_0_3_16 : Floor4 α 4 0 3 16 2372 :=
  floor4_step 4 0 3 16 2372 0 0 2140 1875 1969 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_2_16) (fun _ => v4_0_3_15) (fun _ => v3_1_3_16) (by decide)
theorem v4_0_4_15 : Floor4 α 4 0 4 15 2154 :=
  floor4_step 4 0 4 15 2154 0 0 1875 1706 1785 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_3_15) (fun _ => v4_0_4_14) (fun _ => v3_1_4_15) (by decide)
theorem v4_0_5_14 : Floor4 α 4 0 5 14 2012 :=
  floor4_step 4 0 5 14 2012 0 0 1706 1600 1666 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_4_14) (fun _ => v4_0_5_13) (fun _ => v3_1_5_14) (by decide)
theorem v4_0_6_13 : Floor4 α 4 0 6 13 1922 :=
  floor4_step 4 0 6 13 1922 0 0 1600 1536 1589 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_5_13) (fun _ => v4_0_6_12) (fun _ => v3_1_6_13) (by decide)
theorem v4_0_7_12 : Floor4 α 4 0 7 12 1867 :=
  floor4_step 4 0 7 12 1867 0 0 1536 1498 1542 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_6_12) (fun _ => v4_0_7_11) (fun _ => v3_1_7_12) (by decide)
theorem v4_0_8_11 : Floor4 α 4 0 8 11 1835 :=
  floor4_step 4 0 8 11 1835 0 0 1498 1479 1514 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_7_11) (fun _ => v4_0_8_10) (fun _ => v3_1_8_11) (by decide)
theorem v4_0_9_10 : Floor4 α 4 0 9 10 1821 :=
  floor4_step 4 0 9 10 1821 0 0 1479 1473 1502 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_8_10) (fun _ => v4_0_9_9) (fun _ => v3_1_9_10) (by decide)
theorem v4_0_10_9 : Floor4 α 4 0 10 9 1821 :=
  floor4_step 4 0 10 9 1821 0 0 1473 1479 1502 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_9_9) (fun _ => v4_0_10_8) (fun _ => v3_1_10_9) (by decide)
theorem v4_0_11_8 : Floor4 α 4 0 11 8 1835 :=
  floor4_step 4 0 11 8 1835 0 0 1479 1498 1514 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_10_8) (fun _ => v4_0_11_7) (fun _ => v3_1_11_8) (by decide)
theorem v4_0_12_7 : Floor4 α 4 0 12 7 1867 :=
  floor4_step 4 0 12 7 1867 0 0 1498 1536 1542 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_11_7) (fun _ => v4_0_12_6) (fun _ => v3_1_12_7) (by decide)
theorem v4_0_13_6 : Floor4 α 4 0 13 6 1922 :=
  floor4_step 4 0 13 6 1922 0 0 1536 1600 1589 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_12_6) (fun _ => v4_0_13_5) (fun _ => v3_1_13_6) (by decide)
theorem v4_0_14_5 : Floor4 α 4 0 14 5 2012 :=
  floor4_step 4 0 14 5 2012 0 0 1600 1706 1666 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_13_5) (fun _ => v4_0_14_4) (fun _ => v3_1_14_5) (by decide)
theorem v4_0_15_4 : Floor4 α 4 0 15 4 2154 :=
  floor4_step 4 0 15 4 2154 0 0 1706 1875 1785 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_14_4) (fun _ => v4_0_15_3) (fun _ => v3_1_15_4) (by decide)
theorem v4_0_16_3 : Floor4 α 4 0 16 3 2372 :=
  floor4_step 4 0 16 3 2372 0 0 1875 2140 1969 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_15_3) (fun _ => v4_0_16_2) (fun _ => v3_1_16_3) (by decide)
theorem v4_0_17_2 : Floor4 α 4 0 17 2 2705 :=
  floor4_step 4 0 17 2 2705 0 0 2140 2555 2250 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_16_2) (fun _ => v4_0_17_1) (fun _ => v3_1_17_2) (by decide)
theorem v4_0_18_1 : Floor4 α 4 0 18 1 3213 :=
  floor4_step 4 0 18 1 3213 0 0 2555 3202 2685 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_17_1) (fun _ => v4_0_18_0) (fun _ => v3_1_18_1) (by decide)
theorem v4_0_19_0 : Floor4 α 4 0 19 0 3986 :=
  floor4_step 4 0 19 0 3986 0 0 3202 0 3356 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_18_0) (fun _ => floor_zero _) (fun _ => v3_1_19_0) (by decide)
theorem v5_0_0_17 : Floor4 α 5 0 0 17 3813 :=
  floor4_step 5 0 0 17 3813 0 0 0 3050 3202 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_0_16) (fun _ => v4_1_0_17) (by decide)
theorem v5_0_1_16 : Floor4 α 5 0 1 16 3104 :=
  floor4_step 5 0 1 16 3104 0 0 3050 2464 2580 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_0_16) (fun _ => v5_0_1_15) (fun _ => v4_1_1_16) (by decide)
theorem v5_0_2_15 : Floor4 α 5 0 2 15 2649 :=
  floor4_step 5 0 2 15 2649 0 0 2464 2099 2185 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_1_15) (fun _ => v5_0_2_14) (fun _ => v4_1_2_15) (by decide)
theorem v5_0_3_14 : Floor4 α 5 0 3 14 2363 :=
  floor4_step 5 0 3 14 2363 0 0 2099 1878 1939 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_2_14) (fun _ => v5_0_3_13) (fun _ => v4_1_3_14) (by decide)
theorem v5_0_4_13 : Floor4 α 5 0 4 13 2187 :=
  floor4_step 5 0 4 13 2187 0 0 1878 1748 1786 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_3_13) (fun _ => v5_0_4_12) (fun _ => v4_1_4_13) (by decide)
theorem v5_0_5_12 : Floor4 α 5 0 5 12 2082 :=
  floor4_step 5 0 5 12 2082 0 0 1748 1676 1695 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_4_12) (fun _ => v5_0_5_11) (fun _ => v4_1_5_12) (by decide)
theorem v5_0_6_11 : Floor4 α 5 0 6 11 2024 :=
  floor4_step 5 0 6 11 2024 0 0 1676 1640 1643 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_5_11) (fun _ => v5_0_6_10) (fun _ => v4_1_6_11) (by decide)
theorem v5_0_7_10 : Floor4 α 5 0 7 10 1995 :=
  floor4_step 5 0 7 10 1995 0 0 1640 1623 1616 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_6_10) (fun _ => v5_0_7_9) (fun _ => v4_1_7_10) (by decide)
theorem v5_0_8_9 : Floor4 α 5 0 8 9 1982 :=
  floor4_step 5 0 8 9 1982 0 0 1623 1619 1604 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_7_9) (fun _ => v5_0_8_8) (fun _ => v4_1_8_9) (by decide)
theorem v5_0_9_8 : Floor4 α 5 0 9 8 1982 :=
  floor4_step 5 0 9 8 1982 0 0 1619 1623 1604 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_8_8) (fun _ => v5_0_9_7) (fun _ => v4_1_9_8) (by decide)
theorem v5_0_10_7 : Floor4 α 5 0 10 7 1995 :=
  floor4_step 5 0 10 7 1995 0 0 1623 1640 1616 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_9_7) (fun _ => v5_0_10_6) (fun _ => v4_1_10_7) (by decide)
theorem v5_0_11_6 : Floor4 α 5 0 11 6 2024 :=
  floor4_step 5 0 11 6 2024 0 0 1640 1676 1643 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_10_6) (fun _ => v5_0_11_5) (fun _ => v4_1_11_6) (by decide)
theorem v5_0_12_5 : Floor4 α 5 0 12 5 2082 :=
  floor4_step 5 0 12 5 2082 0 0 1676 1748 1695 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_11_5) (fun _ => v5_0_12_4) (fun _ => v4_1_12_5) (by decide)
theorem v5_0_13_4 : Floor4 α 5 0 13 4 2187 :=
  floor4_step 5 0 13 4 2187 0 0 1748 1878 1786 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_12_4) (fun _ => v5_0_13_3) (fun _ => v4_1_13_4) (by decide)
theorem v5_0_14_3 : Floor4 α 5 0 14 3 2363 :=
  floor4_step 5 0 14 3 2363 0 0 1878 2099 1939 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_13_3) (fun _ => v5_0_14_2) (fun _ => v4_1_14_3) (by decide)
theorem v5_0_15_2 : Floor4 α 5 0 15 2 2649 :=
  floor4_step 5 0 15 2 2649 0 0 2099 2464 2185 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_14_2) (fun _ => v5_0_15_1) (fun _ => v4_1_15_2) (by decide)
theorem v5_0_16_1 : Floor4 α 5 0 16 1 3104 :=
  floor4_step 5 0 16 1 3104 0 0 2464 3050 2580 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_15_1) (fun _ => v5_0_16_0) (fun _ => v4_1_16_1) (by decide)
theorem v5_0_17_0 : Floor4 α 5 0 17 0 3813 :=
  floor4_step 5 0 17 0 3813 0 0 3050 0 3202 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_16_0) (fun _ => floor_zero _) (fun _ => v4_1_17_0) (by decide)
theorem v6_0_0_15 : Floor4 α 6 0 0 15 3640 :=
  floor4_step 6 0 0 15 3640 0 0 0 2898 3050 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_0_14) (fun _ => v5_1_0_15) (by decide)
theorem v6_0_1_14 : Floor4 α 6 0 1 14 3027 :=
  floor4_step 6 0 1 14 3027 0 0 2898 2402 2505 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_0_14) (fun _ => v6_0_1_13) (fun _ => v5_1_1_14) (by decide)
theorem v6_0_2_13 : Floor4 α 6 0 2 13 2654 :=
  floor4_step 6 0 2 13 2654 0 0 2402 2113 2176 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_1_13) (fun _ => v6_0_2_12) (fun _ => v5_1_2_13) (by decide)
theorem v6_0_3_12 : Floor4 α 6 0 3 12 2440 :=
  floor4_step 6 0 3 12 2440 0 0 2113 1959 1986 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_2_12) (fun _ => v6_0_3_11) (fun _ => v5_1_3_12) (by decide)
theorem v6_0_4_11 : Floor4 α 6 0 4 11 2327 :=
  floor4_step 6 0 4 11 2327 0 0 1959 1886 1884 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_3_11) (fun _ => v6_0_4_10) (fun _ => v5_1_4_11) (by decide)
theorem v6_0_5_10 : Floor4 α 6 0 5 10 2274 :=
  floor4_step 6 0 5 10 2274 0 0 1886 1857 1834 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_4_10) (fun _ => v6_0_5_9) (fun _ => v5_1_5_10) (by decide)
theorem v6_0_6_9 : Floor4 α 6 0 6 9 2251 :=
  floor4_step 6 0 6 9 2251 0 0 1857 1848 1812 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_5_9) (fun _ => v6_0_6_8) (fun _ => v5_1_6_9) (by decide)
theorem v6_0_7_8 : Floor4 α 6 0 7 8 2245 :=
  floor4_step 6 0 7 8 2245 0 0 1848 1847 1805 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_6_8) (fun _ => v6_0_7_7) (fun _ => v5_1_7_8) (by decide)
theorem v6_0_8_7 : Floor4 α 6 0 8 7 2245 :=
  floor4_step 6 0 8 7 2245 0 0 1847 1848 1805 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_7_7) (fun _ => v6_0_8_6) (fun _ => v5_1_8_7) (by decide)
theorem v6_0_9_6 : Floor4 α 6 0 9 6 2251 :=
  floor4_step 6 0 9 6 2251 0 0 1848 1857 1812 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_8_6) (fun _ => v6_0_9_5) (fun _ => v5_1_9_6) (by decide)
theorem v6_0_10_5 : Floor4 α 6 0 10 5 2274 :=
  floor4_step 6 0 10 5 2274 0 0 1857 1886 1834 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_9_5) (fun _ => v6_0_10_4) (fun _ => v5_1_10_5) (by decide)
theorem v6_0_11_4 : Floor4 α 6 0 11 4 2327 :=
  floor4_step 6 0 11 4 2327 0 0 1886 1959 1884 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_10_4) (fun _ => v6_0_11_3) (fun _ => v5_1_11_4) (by decide)
theorem v6_0_12_3 : Floor4 α 6 0 12 3 2440 :=
  floor4_step 6 0 12 3 2440 0 0 1959 2113 1986 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_11_3) (fun _ => v6_0_12_2) (fun _ => v5_1_12_3) (by decide)
theorem v6_0_13_2 : Floor4 α 6 0 13 2 2654 :=
  floor4_step 6 0 13 2 2654 0 0 2113 2402 2176 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_12_2) (fun _ => v6_0_13_1) (fun _ => v5_1_13_2) (by decide)
theorem v6_0_14_1 : Floor4 α 6 0 14 1 3027 :=
  floor4_step 6 0 14 1 3027 0 0 2402 2898 2505 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_13_1) (fun _ => v6_0_14_0) (fun _ => v5_1_14_1) (by decide)
theorem v6_0_15_0 : Floor4 α 6 0 15 0 3640 :=
  floor4_step 6 0 15 0 3640 0 0 2898 0 3050 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_14_0) (fun _ => floor_zero _) (fun _ => v5_1_15_0) (by decide)
theorem v7_0_0_13 : Floor4 α 7 0 0 13 3468 :=
  floor4_step 7 0 0 13 3468 0 0 0 2747 2898 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_0_12) (fun _ => v6_1_0_13) (by decide)
theorem v7_0_1_12 : Floor4 α 7 0 1 12 2975 :=
  floor4_step 7 0 1 12 2975 0 0 2747 2361 2455 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_0_12) (fun _ => v7_0_1_11) (fun _ => v6_1_1_12) (by decide)
theorem v7_0_2_11 : Floor4 α 7 0 2 11 2713 :=
  floor4_step 7 0 2 11 2713 0 0 2361 2172 2218 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_1_11) (fun _ => v7_0_2_10) (fun _ => v6_1_2_11) (by decide)
theorem v7_0_3_10 : Floor4 α 7 0 3 10 2588 :=
  floor4_step 7 0 3 10 2588 0 0 2172 2096 2104 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_2_10) (fun _ => v7_0_3_9) (fun _ => v6_1_3_10) (by decide)
theorem v7_0_4_9 : Floor4 α 7 0 4 9 2543 :=
  floor4_step 7 0 4 9 2543 0 0 2096 2078 2060 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_3_9) (fun _ => v7_0_4_8) (fun _ => v6_1_4_9) (by decide)
theorem v7_0_5_8 : Floor4 α 7 0 5 8 2534 :=
  floor4_step 7 0 5 8 2534 0 0 2078 2080 2050 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_4_8) (fun _ => v7_0_5_7) (fun _ => v6_1_5_8) (by decide)
theorem v7_0_6_7 : Floor4 α 7 0 6 7 2535 :=
  floor4_step 7 0 6 7 2535 0 0 2080 2083 2050 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_5_7) (fun _ => v7_0_6_6) (fun _ => v6_1_6_7) (by decide)
theorem v7_0_7_6 : Floor4 α 7 0 7 6 2535 :=
  floor4_step 7 0 7 6 2535 0 0 2083 2080 2050 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_6_6) (fun _ => v7_0_7_5) (fun _ => v6_1_7_6) (by decide)
theorem v7_0_8_5 : Floor4 α 7 0 8 5 2534 :=
  floor4_step 7 0 8 5 2534 0 0 2080 2078 2050 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_7_5) (fun _ => v7_0_8_4) (fun _ => v6_1_8_5) (by decide)
theorem v7_0_9_4 : Floor4 α 7 0 9 4 2543 :=
  floor4_step 7 0 9 4 2543 0 0 2078 2096 2060 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_8_4) (fun _ => v7_0_9_3) (fun _ => v6_1_9_4) (by decide)
theorem v7_0_10_3 : Floor4 α 7 0 10 3 2588 :=
  floor4_step 7 0 10 3 2588 0 0 2096 2172 2104 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_9_3) (fun _ => v7_0_10_2) (fun _ => v6_1_10_3) (by decide)
theorem v7_0_11_2 : Floor4 α 7 0 11 2 2713 :=
  floor4_step 7 0 11 2 2713 0 0 2172 2361 2218 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_10_2) (fun _ => v7_0_11_1) (fun _ => v6_1_11_2) (by decide)
theorem v7_0_12_1 : Floor4 α 7 0 12 1 2975 :=
  floor4_step 7 0 12 1 2975 0 0 2361 2747 2455 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_11_1) (fun _ => v7_0_12_0) (fun _ => v6_1_12_1) (by decide)
theorem v7_0_13_0 : Floor4 α 7 0 13 0 3468 :=
  floor4_step 7 0 13 0 3468 0 0 2747 0 2898 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_12_0) (fun _ => floor_zero _) (fun _ => v6_1_13_0) (by decide)
theorem v8_0_0_11 : Floor4 α 8 0 0 11 3296 :=
  floor4_step 8 0 0 11 3296 0 0 0 2596 2747 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_0_10) (fun _ => v7_1_0_11) (by decide)
theorem v8_0_1_10 : Floor4 α 8 0 1 10 2945 :=
  floor4_step 8 0 1 10 2945 0 0 2596 2337 2426 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_0_10) (fun _ => v8_0_1_9) (fun _ => v7_1_1_10) (by decide)
theorem v8_0_2_9 : Floor4 α 8 0 2 9 2796 :=
  floor4_step 8 0 2 9 2796 0 0 2337 2245 2289 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_1_9) (fun _ => v8_0_2_8) (fun _ => v7_1_2_9) (by decide)
theorem v8_0_3_8 : Floor4 α 8 0 3 8 2754 :=
  floor4_step 8 0 3 8 2754 0 0 2245 2233 2249 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_2_8) (fun _ => v8_0_3_7) (fun _ => v7_1_3_8) (by decide)
theorem v8_0_4_7 : Floor4 α 8 0 4 7 2757 :=
  floor4_step 8 0 4 7 2757 0 0 2233 2245 2250 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_3_7) (fun _ => v8_0_4_6) (fun _ => v7_1_4_7) (by decide)
theorem v8_0_5_6 : Floor4 α 8 0 5 6 2767 :=
  floor4_step 8 0 5 6 2767 0 0 2245 2252 2258 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_4_6) (fun _ => v8_0_5_5) (fun _ => v7_1_5_6) (by decide)
theorem v8_0_6_5 : Floor4 α 8 0 6 5 2767 :=
  floor4_step 8 0 6 5 2767 0 0 2252 2245 2258 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_5_5) (fun _ => v8_0_6_4) (fun _ => v7_1_6_5) (by decide)
theorem v8_0_7_4 : Floor4 α 8 0 7 4 2757 :=
  floor4_step 8 0 7 4 2757 0 0 2245 2233 2250 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_6_4) (fun _ => v8_0_7_3) (fun _ => v7_1_7_4) (by decide)
theorem v8_0_8_3 : Floor4 α 8 0 8 3 2754 :=
  floor4_step 8 0 8 3 2754 0 0 2233 2245 2249 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_7_3) (fun _ => v8_0_8_2) (fun _ => v7_1_8_3) (by decide)
theorem v8_0_9_2 : Floor4 α 8 0 9 2 2796 :=
  floor4_step 8 0 9 2 2796 0 0 2245 2337 2289 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_8_2) (fun _ => v8_0_9_1) (fun _ => v7_1_9_2) (by decide)
theorem v8_0_10_1 : Floor4 α 8 0 10 1 2945 :=
  floor4_step 8 0 10 1 2945 0 0 2337 2596 2426 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_9_1) (fun _ => v8_0_10_0) (fun _ => v7_1_10_1) (by decide)
theorem v8_0_11_0 : Floor4 α 8 0 11 0 3296 :=
  floor4_step 8 0 11 0 3296 0 0 2596 0 2747 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_10_0) (fun _ => floor_zero _) (fun _ => v7_1_11_0) (by decide)
theorem v9_0_0_9 : Floor4 α 9 0 0 9 3125 :=
  floor4_step 9 0 0 9 3125 0 0 0 2445 2596 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_0_8) (fun _ => v8_1_0_9) (by decide)
theorem v9_0_1_8 : Floor4 α 9 0 1 8 2914 :=
  floor4_step 9 0 1 8 2914 0 0 2445 2305 2401 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_0_8) (fun _ => v9_0_1_7) (fun _ => v8_1_1_8) (by decide)
theorem v9_0_2_7 : Floor4 α 9 0 2 7 2860 :=
  floor4_step 9 0 2 7 2860 0 0 2305 2286 2350 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_1_7) (fun _ => v9_0_2_6) (fun _ => v8_1_2_7) (by decide)
theorem v9_0_3_6 : Floor4 α 9 0 3 6 2870 :=
  floor4_step 9 0 3 6 2870 0 0 2286 2303 2358 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_2_6) (fun _ => v9_0_3_5) (fun _ => v8_1_3_6) (by decide)
theorem v9_0_4_5 : Floor4 α 9 0 4 5 2886 :=
  floor4_step 9 0 4 5 2886 0 0 2303 2313 2373 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_3_5) (fun _ => v9_0_4_4) (fun _ => v8_1_4_5) (by decide)
theorem v9_0_5_4 : Floor4 α 9 0 5 4 2886 :=
  floor4_step 9 0 5 4 2886 0 0 2313 2303 2373 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_4_4) (fun _ => v9_0_5_3) (fun _ => v8_1_5_4) (by decide)
theorem v9_0_6_3 : Floor4 α 9 0 6 3 2870 :=
  floor4_step 9 0 6 3 2870 0 0 2303 2286 2358 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_5_3) (fun _ => v9_0_6_2) (fun _ => v8_1_6_3) (by decide)
theorem v9_0_7_2 : Floor4 α 9 0 7 2 2860 :=
  floor4_step 9 0 7 2 2860 0 0 2286 2305 2350 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_6_2) (fun _ => v9_0_7_1) (fun _ => v8_1_7_2) (by decide)
theorem v9_0_8_1 : Floor4 α 9 0 8 1 2914 :=
  floor4_step 9 0 8 1 2914 0 0 2305 2445 2401 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_7_1) (fun _ => v9_0_8_0) (fun _ => v8_1_8_1) (by decide)
theorem v9_0_9_0 : Floor4 α 9 0 9 0 3125 :=
  floor4_step 9 0 9 0 3125 0 0 2445 0 2596 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_8_0) (fun _ => floor_zero _) (fun _ => v8_1_9_0) (by decide)
theorem v10_0_0_7 : Floor4 α 10 0 0 7 2953 :=
  floor4_step 10 0 0 7 2953 0 0 0 2294 2445 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_0_0_6) (fun _ => v9_1_0_7) (by decide)
theorem v10_0_1_6 : Floor4 α 10 0 1 6 2857 :=
  floor4_step 10 0 1 6 2857 0 0 2294 2242 2355 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_0_0_6) (fun _ => v10_0_1_5) (fun _ => v9_1_1_6) (by decide)
theorem v10_0_2_5 : Floor4 α 10 0 2 5 2858 :=
  floor4_step 10 0 2 5 2858 0 0 2242 2253 2356 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_0_1_5) (fun _ => v10_0_2_4) (fun _ => v9_1_2_5) (by decide)
theorem v10_0_3_4 : Floor4 α 10 0 3 4 2878 :=
  floor4_step 10 0 3 4 2878 0 0 2253 2264 2374 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_0_2_4) (fun _ => v10_0_3_3) (fun _ => v9_1_3_4) (by decide)
theorem v10_0_4_3 : Floor4 α 10 0 4 3 2878 :=
  floor4_step 10 0 4 3 2878 0 0 2264 2253 2374 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_0_3_3) (fun _ => v10_0_4_2) (fun _ => v9_1_4_3) (by decide)
theorem v10_0_5_2 : Floor4 α 10 0 5 2 2858 :=
  floor4_step 10 0 5 2 2858 0 0 2253 2242 2356 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_0_4_2) (fun _ => v10_0_5_1) (fun _ => v9_1_5_2) (by decide)
theorem v10_0_6_1 : Floor4 α 10 0 6 1 2857 :=
  floor4_step 10 0 6 1 2857 0 0 2242 2294 2355 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_0_5_1) (fun _ => v10_0_6_0) (fun _ => v9_1_6_1) (by decide)
theorem v10_0_7_0 : Floor4 α 10 0 7 0 2953 :=
  floor4_step 10 0 7 0 2953 0 0 2294 0 2445 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v10_0_6_0) (fun _ => floor_zero _) (fun _ => v9_1_7_0) (by decide)
theorem v11_0_0_5 : Floor4 α 11 0 0 5 2782 :=
  floor4_step 11 0 0 5 2782 0 0 0 2144 2294 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v11_0_0_4) (fun _ => v10_1_0_5) (by decide)
theorem v11_0_1_4 : Floor4 α 11 0 1 4 2754 :=
  floor4_step 11 0 1 4 2754 0 0 2144 2135 2268 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v11_0_0_4) (fun _ => v11_0_1_3) (fun _ => v10_1_1_4) (by decide)
theorem v11_0_2_3 : Floor4 α 11 0 2 3 2769 :=
  floor4_step 11 0 2 3 2769 0 0 2135 2144 2282 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v11_0_1_3) (fun _ => v11_0_2_2) (fun _ => v10_1_2_3) (by decide)
theorem v11_0_3_2 : Floor4 α 11 0 3 2 2769 :=
  floor4_step 11 0 3 2 2769 0 0 2144 2135 2282 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v11_0_2_2) (fun _ => v11_0_3_1) (fun _ => v10_1_3_2) (by decide)
theorem v11_0_4_1 : Floor4 α 11 0 4 1 2754 :=
  floor4_step 11 0 4 1 2754 0 0 2135 2144 2268 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v11_0_3_1) (fun _ => v11_0_4_0) (fun _ => v10_1_4_1) (by decide)
theorem v11_0_5_0 : Floor4 α 11 0 5 0 2782 :=
  floor4_step 11 0 5 0 2782 0 0 2144 0 2294 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v11_0_4_0) (fun _ => floor_zero _) (fun _ => v10_1_5_0) (by decide)
theorem v12_0_0_3 : Floor4 α 12 0 0 3 2612 :=
  floor4_step 12 0 0 3 2612 0 0 0 1997 2144 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v12_0_0_2) (fun _ => v11_1_0_3) (by decide)
theorem v12_0_1_2 : Floor4 α 12 0 1 2 2612 :=
  floor4_step 12 0 1 2 2612 0 0 1997 1997 2144 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v12_0_0_2) (fun _ => v12_0_1_1) (fun _ => v11_1_1_2) (by decide)
theorem v12_0_2_1 : Floor4 α 12 0 2 1 2612 :=
  floor4_step 12 0 2 1 2612 0 0 1997 1997 2144 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v12_0_1_1) (fun _ => v12_0_2_0) (fun _ => v11_1_2_1) (by decide)
theorem v12_0_3_0 : Floor4 α 12 0 3 0 2612 :=
  floor4_step 12 0 3 0 2612 0 0 1997 0 2144 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v12_0_2_0) (fun _ => floor_zero _) (fun _ => v11_1_3_0) (by decide)
theorem v13_0_0_1 : Floor4 α 13 0 0 1 2451 :=
  floor4_step 13 0 0 1 2451 0 0 0 1985 1997 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v13_0_0_0) (fun _ => v12_1_0_1) (by decide)
theorem v13_0_1_0 : Floor4 α 13 0 1 0 2451 :=
  floor4_step 13 0 1 0 2451 0 0 1985 0 1997 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v13_0_0_0) (fun _ => floor_zero _) (fun _ => v12_1_1_0) (by decide)
end SharpHyperbola.Mixed
