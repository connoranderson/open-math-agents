import SevenMixedTable34M34
/-! Initial marked pools have one of finitely many sign-class counts. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
private theorem weaken {d a p n b s : ℕ} (h : Floor4 α d a p n b) (le : s≤b) : Floor4 α d a p n s :=
  fun G S c f v q => le.trans (h G S c f v q)

private theorem m34d0 (p n : ℕ) (size : 2*0+p+n=34) : Floor4 α 0 0 p n 6469 := by
  have hp : p≤34 := by omega
  interval_cases p
  · have eq : n=34 := by omega
    subst n; exact weaken v0_0_0_34 (by decide)
  · have eq : n=33 := by omega
    subst n; exact weaken v0_0_1_33 (by decide)
  · have eq : n=32 := by omega
    subst n; exact weaken v0_0_2_32 (by decide)
  · have eq : n=31 := by omega
    subst n; exact weaken v0_0_3_31 (by decide)
  · have eq : n=30 := by omega
    subst n; exact weaken v0_0_4_30 (by decide)
  · have eq : n=29 := by omega
    subst n; exact weaken v0_0_5_29 (by decide)
  · have eq : n=28 := by omega
    subst n; exact weaken v0_0_6_28 (by decide)
  · have eq : n=27 := by omega
    subst n; exact weaken v0_0_7_27 (by decide)
  · have eq : n=26 := by omega
    subst n; exact weaken v0_0_8_26 (by decide)
  · have eq : n=25 := by omega
    subst n; exact weaken v0_0_9_25 (by decide)
  · have eq : n=24 := by omega
    subst n; exact weaken v0_0_10_24 (by decide)
  · have eq : n=23 := by omega
    subst n; exact weaken v0_0_11_23 (by decide)
  · have eq : n=22 := by omega
    subst n; exact weaken v0_0_12_22 (by decide)
  · have eq : n=21 := by omega
    subst n; exact weaken v0_0_13_21 (by decide)
  · have eq : n=20 := by omega
    subst n; exact weaken v0_0_14_20 (by decide)
  · have eq : n=19 := by omega
    subst n; exact weaken v0_0_15_19 (by decide)
  · have eq : n=18 := by omega
    subst n; exact weaken v0_0_16_18 (by decide)
  · have eq : n=17 := by omega
    subst n; exact weaken v0_0_17_17 (by decide)
  · have eq : n=16 := by omega
    subst n; exact weaken v0_0_18_16 (by decide)
  · have eq : n=15 := by omega
    subst n; exact weaken v0_0_19_15 (by decide)
  · have eq : n=14 := by omega
    subst n; exact weaken v0_0_20_14 (by decide)
  · have eq : n=13 := by omega
    subst n; exact weaken v0_0_21_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v0_0_22_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v0_0_23_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v0_0_24_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v0_0_25_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v0_0_26_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v0_0_27_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v0_0_28_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v0_0_29_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v0_0_30_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v0_0_31_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v0_0_32_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v0_0_33_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v0_0_34_0 (by decide)

private theorem m34d1 (p n : ℕ) (size : 2*1+p+n=34) : Floor4 α 1 0 p n 6469 := by
  have hp : p≤32 := by omega
  interval_cases p
  · have eq : n=32 := by omega
    subst n; exact weaken v1_0_0_32 (by decide)
  · have eq : n=31 := by omega
    subst n; exact weaken v1_0_1_31 (by decide)
  · have eq : n=30 := by omega
    subst n; exact weaken v1_0_2_30 (by decide)
  · have eq : n=29 := by omega
    subst n; exact weaken v1_0_3_29 (by decide)
  · have eq : n=28 := by omega
    subst n; exact weaken v1_0_4_28 (by decide)
  · have eq : n=27 := by omega
    subst n; exact weaken v1_0_5_27 (by decide)
  · have eq : n=26 := by omega
    subst n; exact weaken v1_0_6_26 (by decide)
  · have eq : n=25 := by omega
    subst n; exact weaken v1_0_7_25 (by decide)
  · have eq : n=24 := by omega
    subst n; exact weaken v1_0_8_24 (by decide)
  · have eq : n=23 := by omega
    subst n; exact weaken v1_0_9_23 (by decide)
  · have eq : n=22 := by omega
    subst n; exact weaken v1_0_10_22 (by decide)
  · have eq : n=21 := by omega
    subst n; exact weaken v1_0_11_21 (by decide)
  · have eq : n=20 := by omega
    subst n; exact weaken v1_0_12_20 (by decide)
  · have eq : n=19 := by omega
    subst n; exact weaken v1_0_13_19 (by decide)
  · have eq : n=18 := by omega
    subst n; exact weaken v1_0_14_18 (by decide)
  · have eq : n=17 := by omega
    subst n; exact weaken v1_0_15_17 (by decide)
  · have eq : n=16 := by omega
    subst n; exact weaken v1_0_16_16 (by decide)
  · have eq : n=15 := by omega
    subst n; exact weaken v1_0_17_15 (by decide)
  · have eq : n=14 := by omega
    subst n; exact weaken v1_0_18_14 (by decide)
  · have eq : n=13 := by omega
    subst n; exact weaken v1_0_19_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v1_0_20_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v1_0_21_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v1_0_22_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v1_0_23_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v1_0_24_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v1_0_25_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v1_0_26_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v1_0_27_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v1_0_28_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v1_0_29_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v1_0_30_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v1_0_31_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v1_0_32_0 (by decide)

private theorem m34d2 (p n : ℕ) (size : 2*2+p+n=34) : Floor4 α 2 0 p n 6469 := by
  have hp : p≤30 := by omega
  interval_cases p
  · have eq : n=30 := by omega
    subst n; exact weaken v2_0_0_30 (by decide)
  · have eq : n=29 := by omega
    subst n; exact weaken v2_0_1_29 (by decide)
  · have eq : n=28 := by omega
    subst n; exact weaken v2_0_2_28 (by decide)
  · have eq : n=27 := by omega
    subst n; exact weaken v2_0_3_27 (by decide)
  · have eq : n=26 := by omega
    subst n; exact weaken v2_0_4_26 (by decide)
  · have eq : n=25 := by omega
    subst n; exact weaken v2_0_5_25 (by decide)
  · have eq : n=24 := by omega
    subst n; exact weaken v2_0_6_24 (by decide)
  · have eq : n=23 := by omega
    subst n; exact weaken v2_0_7_23 (by decide)
  · have eq : n=22 := by omega
    subst n; exact weaken v2_0_8_22 (by decide)
  · have eq : n=21 := by omega
    subst n; exact weaken v2_0_9_21 (by decide)
  · have eq : n=20 := by omega
    subst n; exact weaken v2_0_10_20 (by decide)
  · have eq : n=19 := by omega
    subst n; exact weaken v2_0_11_19 (by decide)
  · have eq : n=18 := by omega
    subst n; exact weaken v2_0_12_18 (by decide)
  · have eq : n=17 := by omega
    subst n; exact weaken v2_0_13_17 (by decide)
  · have eq : n=16 := by omega
    subst n; exact weaken v2_0_14_16 (by decide)
  · have eq : n=15 := by omega
    subst n; exact weaken v2_0_15_15 (by decide)
  · have eq : n=14 := by omega
    subst n; exact weaken v2_0_16_14 (by decide)
  · have eq : n=13 := by omega
    subst n; exact weaken v2_0_17_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v2_0_18_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v2_0_19_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v2_0_20_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v2_0_21_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v2_0_22_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v2_0_23_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v2_0_24_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v2_0_25_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v2_0_26_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v2_0_27_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v2_0_28_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v2_0_29_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v2_0_30_0 (by decide)

private theorem m34d3 (p n : ℕ) (size : 2*3+p+n=34) : Floor4 α 3 0 p n 6469 := by
  have hp : p≤28 := by omega
  interval_cases p
  · have eq : n=28 := by omega
    subst n; exact weaken v3_0_0_28 (by decide)
  · have eq : n=27 := by omega
    subst n; exact weaken v3_0_1_27 (by decide)
  · have eq : n=26 := by omega
    subst n; exact weaken v3_0_2_26 (by decide)
  · have eq : n=25 := by omega
    subst n; exact weaken v3_0_3_25 (by decide)
  · have eq : n=24 := by omega
    subst n; exact weaken v3_0_4_24 (by decide)
  · have eq : n=23 := by omega
    subst n; exact weaken v3_0_5_23 (by decide)
  · have eq : n=22 := by omega
    subst n; exact weaken v3_0_6_22 (by decide)
  · have eq : n=21 := by omega
    subst n; exact weaken v3_0_7_21 (by decide)
  · have eq : n=20 := by omega
    subst n; exact weaken v3_0_8_20 (by decide)
  · have eq : n=19 := by omega
    subst n; exact weaken v3_0_9_19 (by decide)
  · have eq : n=18 := by omega
    subst n; exact weaken v3_0_10_18 (by decide)
  · have eq : n=17 := by omega
    subst n; exact weaken v3_0_11_17 (by decide)
  · have eq : n=16 := by omega
    subst n; exact weaken v3_0_12_16 (by decide)
  · have eq : n=15 := by omega
    subst n; exact weaken v3_0_13_15 (by decide)
  · have eq : n=14 := by omega
    subst n; exact weaken v3_0_14_14 (by decide)
  · have eq : n=13 := by omega
    subst n; exact weaken v3_0_15_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v3_0_16_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v3_0_17_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v3_0_18_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v3_0_19_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v3_0_20_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v3_0_21_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v3_0_22_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v3_0_23_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v3_0_24_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v3_0_25_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v3_0_26_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v3_0_27_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v3_0_28_0 (by decide)

private theorem m34d4 (p n : ℕ) (size : 2*4+p+n=34) : Floor4 α 4 0 p n 6469 := by
  have hp : p≤26 := by omega
  interval_cases p
  · have eq : n=26 := by omega
    subst n; exact weaken v4_0_0_26 (by decide)
  · have eq : n=25 := by omega
    subst n; exact weaken v4_0_1_25 (by decide)
  · have eq : n=24 := by omega
    subst n; exact weaken v4_0_2_24 (by decide)
  · have eq : n=23 := by omega
    subst n; exact weaken v4_0_3_23 (by decide)
  · have eq : n=22 := by omega
    subst n; exact weaken v4_0_4_22 (by decide)
  · have eq : n=21 := by omega
    subst n; exact weaken v4_0_5_21 (by decide)
  · have eq : n=20 := by omega
    subst n; exact weaken v4_0_6_20 (by decide)
  · have eq : n=19 := by omega
    subst n; exact weaken v4_0_7_19 (by decide)
  · have eq : n=18 := by omega
    subst n; exact weaken v4_0_8_18 (by decide)
  · have eq : n=17 := by omega
    subst n; exact weaken v4_0_9_17 (by decide)
  · have eq : n=16 := by omega
    subst n; exact weaken v4_0_10_16 (by decide)
  · have eq : n=15 := by omega
    subst n; exact weaken v4_0_11_15 (by decide)
  · have eq : n=14 := by omega
    subst n; exact weaken v4_0_12_14 (by decide)
  · have eq : n=13 := by omega
    subst n; exact weaken v4_0_13_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v4_0_14_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v4_0_15_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v4_0_16_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v4_0_17_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v4_0_18_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v4_0_19_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v4_0_20_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v4_0_21_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v4_0_22_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v4_0_23_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v4_0_24_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v4_0_25_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v4_0_26_0 (by decide)

private theorem m34d5 (p n : ℕ) (size : 2*5+p+n=34) : Floor4 α 5 0 p n 6469 := by
  have hp : p≤24 := by omega
  interval_cases p
  · have eq : n=24 := by omega
    subst n; exact weaken v5_0_0_24 (by decide)
  · have eq : n=23 := by omega
    subst n; exact weaken v5_0_1_23 (by decide)
  · have eq : n=22 := by omega
    subst n; exact weaken v5_0_2_22 (by decide)
  · have eq : n=21 := by omega
    subst n; exact weaken v5_0_3_21 (by decide)
  · have eq : n=20 := by omega
    subst n; exact weaken v5_0_4_20 (by decide)
  · have eq : n=19 := by omega
    subst n; exact weaken v5_0_5_19 (by decide)
  · have eq : n=18 := by omega
    subst n; exact weaken v5_0_6_18 (by decide)
  · have eq : n=17 := by omega
    subst n; exact weaken v5_0_7_17 (by decide)
  · have eq : n=16 := by omega
    subst n; exact weaken v5_0_8_16 (by decide)
  · have eq : n=15 := by omega
    subst n; exact weaken v5_0_9_15 (by decide)
  · have eq : n=14 := by omega
    subst n; exact weaken v5_0_10_14 (by decide)
  · have eq : n=13 := by omega
    subst n; exact weaken v5_0_11_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v5_0_12_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v5_0_13_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v5_0_14_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v5_0_15_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v5_0_16_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v5_0_17_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v5_0_18_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v5_0_19_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v5_0_20_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v5_0_21_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v5_0_22_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v5_0_23_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v5_0_24_0 (by decide)

private theorem m34d6 (p n : ℕ) (size : 2*6+p+n=34) : Floor4 α 6 0 p n 6469 := by
  have hp : p≤22 := by omega
  interval_cases p
  · have eq : n=22 := by omega
    subst n; exact weaken v6_0_0_22 (by decide)
  · have eq : n=21 := by omega
    subst n; exact weaken v6_0_1_21 (by decide)
  · have eq : n=20 := by omega
    subst n; exact weaken v6_0_2_20 (by decide)
  · have eq : n=19 := by omega
    subst n; exact weaken v6_0_3_19 (by decide)
  · have eq : n=18 := by omega
    subst n; exact weaken v6_0_4_18 (by decide)
  · have eq : n=17 := by omega
    subst n; exact weaken v6_0_5_17 (by decide)
  · have eq : n=16 := by omega
    subst n; exact weaken v6_0_6_16 (by decide)
  · have eq : n=15 := by omega
    subst n; exact weaken v6_0_7_15 (by decide)
  · have eq : n=14 := by omega
    subst n; exact weaken v6_0_8_14 (by decide)
  · have eq : n=13 := by omega
    subst n; exact weaken v6_0_9_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v6_0_10_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v6_0_11_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v6_0_12_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v6_0_13_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v6_0_14_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v6_0_15_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v6_0_16_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v6_0_17_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v6_0_18_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v6_0_19_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v6_0_20_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v6_0_21_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v6_0_22_0 (by decide)

private theorem m34d7 (p n : ℕ) (size : 2*7+p+n=34) : Floor4 α 7 0 p n 6469 := by
  have hp : p≤20 := by omega
  interval_cases p
  · have eq : n=20 := by omega
    subst n; exact weaken v7_0_0_20 (by decide)
  · have eq : n=19 := by omega
    subst n; exact weaken v7_0_1_19 (by decide)
  · have eq : n=18 := by omega
    subst n; exact weaken v7_0_2_18 (by decide)
  · have eq : n=17 := by omega
    subst n; exact weaken v7_0_3_17 (by decide)
  · have eq : n=16 := by omega
    subst n; exact weaken v7_0_4_16 (by decide)
  · have eq : n=15 := by omega
    subst n; exact weaken v7_0_5_15 (by decide)
  · have eq : n=14 := by omega
    subst n; exact weaken v7_0_6_14 (by decide)
  · have eq : n=13 := by omega
    subst n; exact weaken v7_0_7_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v7_0_8_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v7_0_9_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v7_0_10_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v7_0_11_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v7_0_12_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v7_0_13_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v7_0_14_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v7_0_15_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v7_0_16_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v7_0_17_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v7_0_18_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v7_0_19_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v7_0_20_0 (by decide)

private theorem m34d8 (p n : ℕ) (size : 2*8+p+n=34) : Floor4 α 8 0 p n 6469 := by
  have hp : p≤18 := by omega
  interval_cases p
  · have eq : n=18 := by omega
    subst n; exact weaken v8_0_0_18 (by decide)
  · have eq : n=17 := by omega
    subst n; exact weaken v8_0_1_17 (by decide)
  · have eq : n=16 := by omega
    subst n; exact weaken v8_0_2_16 (by decide)
  · have eq : n=15 := by omega
    subst n; exact weaken v8_0_3_15 (by decide)
  · have eq : n=14 := by omega
    subst n; exact weaken v8_0_4_14 (by decide)
  · have eq : n=13 := by omega
    subst n; exact weaken v8_0_5_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v8_0_6_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v8_0_7_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v8_0_8_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v8_0_9_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v8_0_10_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v8_0_11_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v8_0_12_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v8_0_13_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v8_0_14_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v8_0_15_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v8_0_16_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v8_0_17_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v8_0_18_0 (by decide)

private theorem m34d9 (p n : ℕ) (size : 2*9+p+n=34) : Floor4 α 9 0 p n 6469 := by
  have hp : p≤16 := by omega
  interval_cases p
  · have eq : n=16 := by omega
    subst n; exact weaken v9_0_0_16 (by decide)
  · have eq : n=15 := by omega
    subst n; exact weaken v9_0_1_15 (by decide)
  · have eq : n=14 := by omega
    subst n; exact weaken v9_0_2_14 (by decide)
  · have eq : n=13 := by omega
    subst n; exact weaken v9_0_3_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v9_0_4_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v9_0_5_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v9_0_6_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v9_0_7_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v9_0_8_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v9_0_9_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v9_0_10_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v9_0_11_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v9_0_12_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v9_0_13_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v9_0_14_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v9_0_15_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v9_0_16_0 (by decide)

private theorem m34d10 (p n : ℕ) (size : 2*10+p+n=34) : Floor4 α 10 0 p n 6469 := by
  have hp : p≤14 := by omega
  interval_cases p
  · have eq : n=14 := by omega
    subst n; exact weaken v10_0_0_14 (by decide)
  · have eq : n=13 := by omega
    subst n; exact weaken v10_0_1_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v10_0_2_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v10_0_3_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v10_0_4_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v10_0_5_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v10_0_6_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v10_0_7_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v10_0_8_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v10_0_9_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v10_0_10_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v10_0_11_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v10_0_12_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v10_0_13_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v10_0_14_0 (by decide)

private theorem m34d11 (p n : ℕ) (size : 2*11+p+n=34) : Floor4 α 11 0 p n 6469 := by
  have hp : p≤12 := by omega
  interval_cases p
  · have eq : n=12 := by omega
    subst n; exact weaken v11_0_0_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v11_0_1_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v11_0_2_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v11_0_3_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v11_0_4_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v11_0_5_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v11_0_6_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v11_0_7_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v11_0_8_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v11_0_9_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v11_0_10_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v11_0_11_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v11_0_12_0 (by decide)

private theorem m34d12 (p n : ℕ) (size : 2*12+p+n=34) : Floor4 α 12 0 p n 6469 := by
  have hp : p≤10 := by omega
  interval_cases p
  · have eq : n=10 := by omega
    subst n; exact weaken v12_0_0_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v12_0_1_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v12_0_2_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v12_0_3_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v12_0_4_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v12_0_5_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v12_0_6_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v12_0_7_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v12_0_8_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v12_0_9_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v12_0_10_0 (by decide)

private theorem m34d13 (p n : ℕ) (size : 2*13+p+n=34) : Floor4 α 13 0 p n 6469 := by
  have hp : p≤8 := by omega
  interval_cases p
  · have eq : n=8 := by omega
    subst n; exact weaken v13_0_0_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v13_0_1_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v13_0_2_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v13_0_3_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v13_0_4_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v13_0_5_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v13_0_6_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v13_0_7_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v13_0_8_0 (by decide)

private theorem m34d14 (p n : ℕ) (size : 2*14+p+n=34) : Floor4 α 14 0 p n 6469 := by
  have hp : p≤6 := by omega
  interval_cases p
  · have eq : n=6 := by omega
    subst n; exact weaken v14_0_0_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v14_0_1_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v14_0_2_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v14_0_3_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v14_0_4_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v14_0_5_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v14_0_6_0 (by decide)

private theorem m34d15 (p n : ℕ) (size : 2*15+p+n=34) : Floor4 α 15 0 p n 6469 := by
  have hp : p≤4 := by omega
  interval_cases p
  · have eq : n=4 := by omega
    subst n; exact weaken v15_0_0_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v15_0_1_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v15_0_2_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v15_0_3_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v15_0_4_0 (by decide)

private theorem m34d16 (p n : ℕ) (size : 2*16+p+n=34) : Floor4 α 16 0 p n 6469 := by
  have hp : p≤2 := by omega
  interval_cases p
  · have eq : n=2 := by omega
    subst n; exact weaken v16_0_0_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v16_0_1_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v16_0_2_0 (by decide)

private theorem m34d17 (p n : ℕ) (size : 2*17+p+n=34) : Floor4 α 17 0 p n 6469 := by
  have hp : p≤0 := by omega
  interval_cases p
  · have eq : n=0 := by omega
    subst n; exact weaken v17_0_0_0 (by decide)

theorem initial34 (d p n : ℕ) (size : 2*d+p+n=34) : Floor4 α d 0 p n 6469 := by
  have hd : d≤17 := by omega
  interval_cases d
  · exact m34d0 p n size
  · exact m34d1 p n size
  · exact m34d2 p n size
  · exact m34d3 p n size
  · exact m34d4 p n size
  · exact m34d5 p n size
  · exact m34d6 p n size
  · exact m34d7 p n size
  · exact m34d8 p n size
  · exact m34d9 p n size
  · exact m34d10 p n size
  · exact m34d11 p n size
  · exact m34d12 p n size
  · exact m34d13 p n size
  · exact m34d14 p n size
  · exact m34d15 p n size
  · exact m34d16 p n size
  · exact m34d17 p n size
end SharpHyperbola.Mixed
