import SevenMixedTable27M27
/-! Initial marked pools have one of finitely many sign-class counts. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
private theorem weaken {d a p n b s : ℕ} (h : Floor4 α d a p n b) (le : s≤b) : Floor4 α d a p n s :=
  fun G S c f v q => le.trans (h G S c f v q)

private theorem m27d0 (p n : ℕ) (size : 2*0+p+n=27) : Floor4 α 0 0 p n 1779 := by
  have hp : p≤27 := by omega
  interval_cases p
  · have eq : n=27 := by omega
    subst n; exact weaken v0_0_0_27 (by decide)
  · have eq : n=26 := by omega
    subst n; exact weaken v0_0_1_26 (by decide)
  · have eq : n=25 := by omega
    subst n; exact weaken v0_0_2_25 (by decide)
  · have eq : n=24 := by omega
    subst n; exact weaken v0_0_3_24 (by decide)
  · have eq : n=23 := by omega
    subst n; exact weaken v0_0_4_23 (by decide)
  · have eq : n=22 := by omega
    subst n; exact weaken v0_0_5_22 (by decide)
  · have eq : n=21 := by omega
    subst n; exact weaken v0_0_6_21 (by decide)
  · have eq : n=20 := by omega
    subst n; exact weaken v0_0_7_20 (by decide)
  · have eq : n=19 := by omega
    subst n; exact weaken v0_0_8_19 (by decide)
  · have eq : n=18 := by omega
    subst n; exact weaken v0_0_9_18 (by decide)
  · have eq : n=17 := by omega
    subst n; exact weaken v0_0_10_17 (by decide)
  · have eq : n=16 := by omega
    subst n; exact weaken v0_0_11_16 (by decide)
  · have eq : n=15 := by omega
    subst n; exact weaken v0_0_12_15 (by decide)
  · have eq : n=14 := by omega
    subst n; exact weaken v0_0_13_14 (by decide)
  · have eq : n=13 := by omega
    subst n; exact weaken v0_0_14_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v0_0_15_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v0_0_16_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v0_0_17_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v0_0_18_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v0_0_19_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v0_0_20_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v0_0_21_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v0_0_22_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v0_0_23_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v0_0_24_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v0_0_25_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v0_0_26_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v0_0_27_0 (by decide)

private theorem m27d1 (p n : ℕ) (size : 2*1+p+n=27) : Floor4 α 1 0 p n 1779 := by
  have hp : p≤25 := by omega
  interval_cases p
  · have eq : n=25 := by omega
    subst n; exact weaken v1_0_0_25 (by decide)
  · have eq : n=24 := by omega
    subst n; exact weaken v1_0_1_24 (by decide)
  · have eq : n=23 := by omega
    subst n; exact weaken v1_0_2_23 (by decide)
  · have eq : n=22 := by omega
    subst n; exact weaken v1_0_3_22 (by decide)
  · have eq : n=21 := by omega
    subst n; exact weaken v1_0_4_21 (by decide)
  · have eq : n=20 := by omega
    subst n; exact weaken v1_0_5_20 (by decide)
  · have eq : n=19 := by omega
    subst n; exact weaken v1_0_6_19 (by decide)
  · have eq : n=18 := by omega
    subst n; exact weaken v1_0_7_18 (by decide)
  · have eq : n=17 := by omega
    subst n; exact weaken v1_0_8_17 (by decide)
  · have eq : n=16 := by omega
    subst n; exact weaken v1_0_9_16 (by decide)
  · have eq : n=15 := by omega
    subst n; exact weaken v1_0_10_15 (by decide)
  · have eq : n=14 := by omega
    subst n; exact weaken v1_0_11_14 (by decide)
  · have eq : n=13 := by omega
    subst n; exact weaken v1_0_12_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v1_0_13_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v1_0_14_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v1_0_15_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v1_0_16_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v1_0_17_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v1_0_18_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v1_0_19_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v1_0_20_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v1_0_21_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v1_0_22_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v1_0_23_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v1_0_24_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v1_0_25_0 (by decide)

private theorem m27d2 (p n : ℕ) (size : 2*2+p+n=27) : Floor4 α 2 0 p n 1779 := by
  have hp : p≤23 := by omega
  interval_cases p
  · have eq : n=23 := by omega
    subst n; exact weaken v2_0_0_23 (by decide)
  · have eq : n=22 := by omega
    subst n; exact weaken v2_0_1_22 (by decide)
  · have eq : n=21 := by omega
    subst n; exact weaken v2_0_2_21 (by decide)
  · have eq : n=20 := by omega
    subst n; exact weaken v2_0_3_20 (by decide)
  · have eq : n=19 := by omega
    subst n; exact weaken v2_0_4_19 (by decide)
  · have eq : n=18 := by omega
    subst n; exact weaken v2_0_5_18 (by decide)
  · have eq : n=17 := by omega
    subst n; exact weaken v2_0_6_17 (by decide)
  · have eq : n=16 := by omega
    subst n; exact weaken v2_0_7_16 (by decide)
  · have eq : n=15 := by omega
    subst n; exact weaken v2_0_8_15 (by decide)
  · have eq : n=14 := by omega
    subst n; exact weaken v2_0_9_14 (by decide)
  · have eq : n=13 := by omega
    subst n; exact weaken v2_0_10_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v2_0_11_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v2_0_12_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v2_0_13_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v2_0_14_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v2_0_15_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v2_0_16_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v2_0_17_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v2_0_18_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v2_0_19_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v2_0_20_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v2_0_21_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v2_0_22_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v2_0_23_0 (by decide)

private theorem m27d3 (p n : ℕ) (size : 2*3+p+n=27) : Floor4 α 3 0 p n 1779 := by
  have hp : p≤21 := by omega
  interval_cases p
  · have eq : n=21 := by omega
    subst n; exact weaken v3_0_0_21 (by decide)
  · have eq : n=20 := by omega
    subst n; exact weaken v3_0_1_20 (by decide)
  · have eq : n=19 := by omega
    subst n; exact weaken v3_0_2_19 (by decide)
  · have eq : n=18 := by omega
    subst n; exact weaken v3_0_3_18 (by decide)
  · have eq : n=17 := by omega
    subst n; exact weaken v3_0_4_17 (by decide)
  · have eq : n=16 := by omega
    subst n; exact weaken v3_0_5_16 (by decide)
  · have eq : n=15 := by omega
    subst n; exact weaken v3_0_6_15 (by decide)
  · have eq : n=14 := by omega
    subst n; exact weaken v3_0_7_14 (by decide)
  · have eq : n=13 := by omega
    subst n; exact weaken v3_0_8_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v3_0_9_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v3_0_10_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v3_0_11_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v3_0_12_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v3_0_13_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v3_0_14_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v3_0_15_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v3_0_16_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v3_0_17_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v3_0_18_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v3_0_19_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v3_0_20_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v3_0_21_0 (by decide)

private theorem m27d4 (p n : ℕ) (size : 2*4+p+n=27) : Floor4 α 4 0 p n 1779 := by
  have hp : p≤19 := by omega
  interval_cases p
  · have eq : n=19 := by omega
    subst n; exact weaken v4_0_0_19 (by decide)
  · have eq : n=18 := by omega
    subst n; exact weaken v4_0_1_18 (by decide)
  · have eq : n=17 := by omega
    subst n; exact weaken v4_0_2_17 (by decide)
  · have eq : n=16 := by omega
    subst n; exact weaken v4_0_3_16 (by decide)
  · have eq : n=15 := by omega
    subst n; exact weaken v4_0_4_15 (by decide)
  · have eq : n=14 := by omega
    subst n; exact weaken v4_0_5_14 (by decide)
  · have eq : n=13 := by omega
    subst n; exact weaken v4_0_6_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v4_0_7_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v4_0_8_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v4_0_9_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v4_0_10_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v4_0_11_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v4_0_12_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v4_0_13_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v4_0_14_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v4_0_15_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v4_0_16_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v4_0_17_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v4_0_18_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v4_0_19_0 (by decide)

private theorem m27d5 (p n : ℕ) (size : 2*5+p+n=27) : Floor4 α 5 0 p n 1779 := by
  have hp : p≤17 := by omega
  interval_cases p
  · have eq : n=17 := by omega
    subst n; exact weaken v5_0_0_17 (by decide)
  · have eq : n=16 := by omega
    subst n; exact weaken v5_0_1_16 (by decide)
  · have eq : n=15 := by omega
    subst n; exact weaken v5_0_2_15 (by decide)
  · have eq : n=14 := by omega
    subst n; exact weaken v5_0_3_14 (by decide)
  · have eq : n=13 := by omega
    subst n; exact weaken v5_0_4_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v5_0_5_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v5_0_6_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v5_0_7_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v5_0_8_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v5_0_9_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v5_0_10_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v5_0_11_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v5_0_12_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v5_0_13_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v5_0_14_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v5_0_15_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v5_0_16_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v5_0_17_0 (by decide)

private theorem m27d6 (p n : ℕ) (size : 2*6+p+n=27) : Floor4 α 6 0 p n 1779 := by
  have hp : p≤15 := by omega
  interval_cases p
  · have eq : n=15 := by omega
    subst n; exact weaken v6_0_0_15 (by decide)
  · have eq : n=14 := by omega
    subst n; exact weaken v6_0_1_14 (by decide)
  · have eq : n=13 := by omega
    subst n; exact weaken v6_0_2_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v6_0_3_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v6_0_4_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v6_0_5_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v6_0_6_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v6_0_7_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v6_0_8_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v6_0_9_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v6_0_10_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v6_0_11_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v6_0_12_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v6_0_13_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v6_0_14_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v6_0_15_0 (by decide)

private theorem m27d7 (p n : ℕ) (size : 2*7+p+n=27) : Floor4 α 7 0 p n 1779 := by
  have hp : p≤13 := by omega
  interval_cases p
  · have eq : n=13 := by omega
    subst n; exact weaken v7_0_0_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v7_0_1_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v7_0_2_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v7_0_3_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v7_0_4_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v7_0_5_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v7_0_6_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v7_0_7_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v7_0_8_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v7_0_9_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v7_0_10_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v7_0_11_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v7_0_12_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v7_0_13_0 (by decide)

private theorem m27d8 (p n : ℕ) (size : 2*8+p+n=27) : Floor4 α 8 0 p n 1779 := by
  have hp : p≤11 := by omega
  interval_cases p
  · have eq : n=11 := by omega
    subst n; exact weaken v8_0_0_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v8_0_1_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v8_0_2_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v8_0_3_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v8_0_4_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v8_0_5_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v8_0_6_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v8_0_7_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v8_0_8_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v8_0_9_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v8_0_10_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v8_0_11_0 (by decide)

private theorem m27d9 (p n : ℕ) (size : 2*9+p+n=27) : Floor4 α 9 0 p n 1779 := by
  have hp : p≤9 := by omega
  interval_cases p
  · have eq : n=9 := by omega
    subst n; exact weaken v9_0_0_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v9_0_1_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v9_0_2_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v9_0_3_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v9_0_4_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v9_0_5_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v9_0_6_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v9_0_7_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v9_0_8_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v9_0_9_0 (by decide)

private theorem m27d10 (p n : ℕ) (size : 2*10+p+n=27) : Floor4 α 10 0 p n 1779 := by
  have hp : p≤7 := by omega
  interval_cases p
  · have eq : n=7 := by omega
    subst n; exact weaken v10_0_0_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v10_0_1_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v10_0_2_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v10_0_3_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v10_0_4_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v10_0_5_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v10_0_6_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v10_0_7_0 (by decide)

private theorem m27d11 (p n : ℕ) (size : 2*11+p+n=27) : Floor4 α 11 0 p n 1779 := by
  have hp : p≤5 := by omega
  interval_cases p
  · have eq : n=5 := by omega
    subst n; exact weaken v11_0_0_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v11_0_1_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v11_0_2_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v11_0_3_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v11_0_4_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v11_0_5_0 (by decide)

private theorem m27d12 (p n : ℕ) (size : 2*12+p+n=27) : Floor4 α 12 0 p n 1779 := by
  have hp : p≤3 := by omega
  interval_cases p
  · have eq : n=3 := by omega
    subst n; exact weaken v12_0_0_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v12_0_1_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v12_0_2_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v12_0_3_0 (by decide)

private theorem m27d13 (p n : ℕ) (size : 2*13+p+n=27) : Floor4 α 13 0 p n 1779 := by
  have hp : p≤1 := by omega
  interval_cases p
  · have eq : n=1 := by omega
    subst n; exact weaken v13_0_0_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v13_0_1_0 (by decide)

theorem initial27 (d p n : ℕ) (size : 2*d+p+n=27) : Floor4 α d 0 p n 1779 := by
  have hd : d≤13 := by omega
  interval_cases d
  · exact m27d0 p n size
  · exact m27d1 p n size
  · exact m27d2 p n size
  · exact m27d3 p n size
  · exact m27d4 p n size
  · exact m27d5 p n size
  · exact m27d6 p n size
  · exact m27d7 p n size
  · exact m27d8 p n size
  · exact m27d9 p n size
  · exact m27d10 p n size
  · exact m27d11 p n size
  · exact m27d12 p n size
  · exact m27d13 p n size
end SharpHyperbola.Mixed
