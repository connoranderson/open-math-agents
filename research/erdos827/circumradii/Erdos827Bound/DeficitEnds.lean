import Erdos827Bound.ColorwiseDeficit
/-! A global missing color must have at least two distinct deficient vertices. -/
open Finset LinkWedges Erdos827Bound
namespace FanStability
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

theorem two_deficient {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) (sz : X.card=59) (k : κ) :
    2 ≤ (X.filter (fun a => (star c X a k).card<58)).card := by
  classical
  let F := X.filter (fun a => (star c X a k).card<58)
  have pos : F.Nonempty := by
    by_contra! no
    have full (a : α) (ha : a∈X) : (star c X a k).card=58 := by
      have z := fan_count_le cap ha k
      rw [sz] at z
      change (star c X a k).card≤58 at z
      by_contra ne
      have hit : a∈F := mem_filter.mpr ⟨ha,by omega⟩
      simp [no] at hit
    have h := color_star_sum (X:=X) c k
    rw [sum_const_nat (m:=58) full,sz] at h
    omega
  obtain ⟨a,ha⟩ := pos
  obtain ⟨ax,da⟩ := mem_filter.mp ha
  by_contra! few
  have one : F.card=1 := by have p:=card_pos.mpr (show F.Nonempty from ⟨a,ha⟩);change F.card<2 at few;omega
  have eq : F={a} := eq_of_subset_of_card_le (singleton_subset_iff.mpr ha) (by simp [one]) |>.symm
  have chord (z : α) (hz : z∈X.erase a) : (edgesOn c X {a,z} k).card=2 := by
    obtain ⟨ne,zx⟩ := mem_erase.mp hz
    have upper := fan_count_le cap zx k
    rw [sz] at upper
    change (star c X z k).card≤58 at upper
    have full : (star c X z k).card=58 := by
      by_contra neq
      have zf : z∈F := mem_filter.mpr ⟨zx,by omega⟩
      exact ne (mem_singleton.mp (eq ▸ zf))
    rw [Finset.pair_comm]
    exact stars_touch_twice cap sz zx ax ne.symm k full
  have mass := incident_sum (X:=X) c k a
  rw [sum_const_nat (m:=2) chord,card_erase_of_mem ax,sz] at mass
  omega

theorem palette_incidence {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) (sz : X.card=59)
    (A : Finset κ) (sa : A.card=28) :
    56 ≤ ∑a∈X,(A.filter (fun k => (star c X a k).card<58)).card := by
  classical
  have h := sum_le_sum (s:=A) (fun k _ => two_deficient cap sz k)
  rw [sum_const_nat (m:=2) (fun _ _ => rfl),sa] at h
  have eq : (∑a∈X,(A.filter (fun k => (star c X a k).card<58)).card)=
      ∑k∈A,(X.filter (fun a => (star c X a k).card<58)).card := by
    simp_rw [card_eq_sum_ones,sum_filter]
    exact sum_comm
  rwa [eq]

end FanStability
