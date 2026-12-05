import SevenMixedTable25M15
import SevenMixedSingle
/-! Initial marked pools have one of finitely many sign-class counts. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
private theorem weaken {d a p n b s : ℕ} (h : Floor4 α d a p n b) (le : s≤b) : Floor4 α d a p n s :=
  fun G S c f v q => le.trans (h G S c f v q)

private theorem m15d0 (p n : ℕ) (size : 2*0+p+n=15) : Floor4 α 0 0 p n 49 := by
  have hp : p≤15 := by omega
  interval_cases p
  · have eq : n=15 := by omega
    subst n; exact weaken v0_0_0_15 (by decide)
  · have eq : n=14 := by omega
    subst n; exact weaken v0_0_1_14 (by decide)
  · have eq : n=13 := by omega
    subst n; exact weaken v0_0_2_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v0_0_3_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v0_0_4_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v0_0_5_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v0_0_6_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v0_0_7_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v0_0_8_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v0_0_9_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v0_0_10_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v0_0_11_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v0_0_12_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v0_0_13_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v0_0_14_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v0_0_15_0 (by decide)

private theorem m15d1 (p n : ℕ) (size : 2*1+p+n=15) : Floor4 α 1 0 p n 49 := by
  have hp : p≤13 := by omega
  interval_cases p
  · have eq : n=13 := by omega
    subst n; exact weaken v1_0_0_13 (by decide)
  · have eq : n=12 := by omega
    subst n; exact weaken v1_0_1_12 (by decide)
  · have eq : n=11 := by omega
    subst n; exact weaken v1_0_2_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v1_0_3_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v1_0_4_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v1_0_5_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v1_0_6_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v1_0_7_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v1_0_8_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v1_0_9_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v1_0_10_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v1_0_11_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v1_0_12_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v1_0_13_0 (by decide)

private theorem m15d2 (p n : ℕ) (size : 2*2+p+n=15) : Floor4 α 2 0 p n 49 := by
  have hp : p≤11 := by omega
  interval_cases p
  · have eq : n=11 := by omega
    subst n; exact weaken v2_0_0_11 (by decide)
  · have eq : n=10 := by omega
    subst n; exact weaken v2_0_1_10 (by decide)
  · have eq : n=9 := by omega
    subst n; exact weaken v2_0_2_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v2_0_3_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v2_0_4_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v2_0_5_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v2_0_6_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v2_0_7_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v2_0_8_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v2_0_9_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v2_0_10_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v2_0_11_0 (by decide)

private theorem m15d3 (p n : ℕ) (size : 2*3+p+n=15) : Floor4 α 3 0 p n 49 := by
  have hp : p≤9 := by omega
  interval_cases p
  · have eq : n=9 := by omega
    subst n; exact weaken v3_0_0_9 (by decide)
  · have eq : n=8 := by omega
    subst n; exact weaken v3_0_1_8 (by decide)
  · have eq : n=7 := by omega
    subst n; exact weaken v3_0_2_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v3_0_3_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v3_0_4_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v3_0_5_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v3_0_6_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v3_0_7_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v3_0_8_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v3_0_9_0 (by decide)

private theorem m15d4 (p n : ℕ) (size : 2*4+p+n=15) : Floor4 α 4 0 p n 49 := by
  have hp : p≤7 := by omega
  interval_cases p
  · have eq : n=7 := by omega
    subst n; exact weaken v4_0_0_7 (by decide)
  · have eq : n=6 := by omega
    subst n; exact weaken v4_0_1_6 (by decide)
  · have eq : n=5 := by omega
    subst n; exact weaken v4_0_2_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v4_0_3_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v4_0_4_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v4_0_5_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v4_0_6_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v4_0_7_0 (by decide)

private theorem m15d5 (p n : ℕ) (size : 2*5+p+n=15) : Floor4 α 5 0 p n 49 := by
  have hp : p≤5 := by omega
  interval_cases p
  · have eq : n=5 := by omega
    subst n; exact weaken v5_0_0_5 (by decide)
  · have eq : n=4 := by omega
    subst n; exact weaken v5_0_1_4 (by decide)
  · have eq : n=3 := by omega
    subst n; exact weaken v5_0_2_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v5_0_3_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v5_0_4_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v5_0_5_0 (by decide)

private theorem m15d6 (p n : ℕ) (size : 2*6+p+n=15) : Floor4 α 6 0 p n 49 := by
  have hp : p≤3 := by omega
  interval_cases p
  · have eq : n=3 := by omega
    subst n; exact weaken v6_0_0_3 (by decide)
  · have eq : n=2 := by omega
    subst n; exact weaken v6_0_1_2 (by decide)
  · have eq : n=1 := by omega
    subst n; exact weaken v6_0_2_1 (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken v6_0_3_0 (by decide)

private theorem m15d7 (p n : ℕ) (size : 2*7+p+n=15) : Floor4 α 7 0 p n 49 := by
  have hp : p≤1 := by omega
  interval_cases p
  · have eq : n=1 := by omega
    subst n; exact weaken (floor4_one (d:=7) (p:=0) (n:=1) rfl rfl) (by decide)
  · have eq : n=0 := by omega
    subst n; exact weaken (floor4_one (d:=7) (p:=1) (n:=0) rfl rfl) (by decide)

theorem initial15 (d p n : ℕ) (size : 2*d+p+n=15) : Floor4 α d 0 p n 49 := by
  have hd : d≤7 := by omega
  interval_cases d
  · exact m15d0 p n size
  · exact m15d1 p n size
  · exact m15d2 p n size
  · exact m15d3 p n size
  · exact m15d4 p n size
  · exact m15d5 p n size
  · exact m15d6 p n size
  · exact m15d7 p n size
end SharpHyperbola.Mixed
