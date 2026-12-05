import OMAReductions.R_mo_511219_R1
import Distance

open OMA.S_mo_511219
open scoped Classical
namespace EarDistance

def raw {n : ℕ} (U : Tri n) := (U.val.filter (fun d => d.1.val ≠ 0)).card
def deg {n : ℕ} (j : Fin n) (U : Tri n) := (U.val.filter (fun d => d.1=j ∨ d.2=j)).card
def score {n : ℕ} [NeZero n] (j : Fin n) (U : Tri n) : ℤ :=
  (raw U : ℤ)+1-((if (0,j) ∈ U.val then 0 else 2-deg j U : ℕ) : ℤ)
noncomputable def fan (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun d => IsDiag n d ∧ d.1.val=0)

theorem fan_empty (n : ℕ) {S : Finset (Fin n × Fin n)} (h : S ⊆ fan n) :
    S.filter (fun d => d.1.val ≠ 0)=∅ := by
  apply Finset.filter_eq_empty_iff.mpr
  intro d hd
  exact not_not_intro (Finset.mem_filter.mp (h hd)).2.2

theorem not_leftzero {n : ℕ} [NeZero n] {j l : Fin n} (hl : l.val+1=j.val)
    (hj : IsDiag n (0,j)) : l.val≠0 := by
  have h := hj.1
  simp only [Fin.val_zero] at h
  omega

theorem nonnegative {n : ℕ} [NeZero n] {j l r : Fin n} (hl : l.val+1=j.val)
    (hj : IsDiag n (0,j))
    (ear : ∀ U : Tri n, (l,r)∈U.val ↔ deg j U=0) (U : Tri n) : 0 ≤ score j U := by
  unfold score
  by_cases hit : (0,j)∈U.val
  · simp [hit]
    positivity
  · rw [if_neg hit]
    by_cases zero : deg j U=0
    · have d : 0 < raw U := Finset.card_pos.mpr
        ⟨(l,r),Finset.mem_filter.mpr ⟨(ear U).mpr zero,not_leftzero hl hj⟩⟩
      omega
    · omega

theorem at_near {n : ℕ} [NeZero n] {j l r : Fin n} (hl : l.val+1=j.val)
    (hj : IsDiag n (0,j)) (T : Tri n) (root : T.val=insert (l,r) ((fan n).erase (0,j)))
    (ear : (l,r)∈T.val ↔ deg j T=0) : score j T=0 := by
  have hleft := not_leftzero hl hj
  have hne : (0,j)≠(l,r) := by
    intro he
    have eq := congrArg (fun d : Fin n × Fin n => d.1.val) he
    simp only [Fin.val_zero] at eq
    exact hleft eq.symm
  have miss : (0,j)∉T.val := by simp [root,hne]
  have hdeg := ear.mp (by simp [root])
  have hraw : raw T=1 := by
    unfold raw
    rw [root,Finset.filter_insert]
    rw [if_pos hleft,fan_empty n (Finset.erase_subset _ _)]
    simp
  simp [score,hraw,hdeg,miss]

end EarDistance
