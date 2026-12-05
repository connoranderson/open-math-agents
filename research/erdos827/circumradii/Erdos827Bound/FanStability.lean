import Erdos827Bound.FanSharp

/-! Stability of the convex 58-edge color-class bound at one apex of a 59-point set. -/
open Finset
namespace FanStability
private def squareCap (n : ℕ) : ℕ := 3364*(n/58) + (n%58)^2

private theorem squareCap_add (x y : ℕ) : squareCap x + squareCap y ≤ squareCap (x+y) := by
  unfold squareCap
  have hx := Nat.mod_lt x (by decide : 0<58)
  have hy := Nat.mod_lt y (by decide : 0<58)
  by_cases hc : x%58+y%58<58
  · have hm : (x+y)%58=x%58+y%58 := by omega
    have hd : (x+y)/58=x/58+y/58 := by omega
    rw [hm,hd]
    ring_nf
    omega
  · have hm : (x+y)%58+58=x%58+y%58 := by omega
    have hd : (x+y)/58=x/58+y/58+1 := by omega
    rw [hd]
    have aux (u v w : ℤ) (hu : u≤58) (hv : v≤58) (hw : w+58=u+v) :
        u^2+v^2 ≤ 3364+w^2 := by
      have hw' : w=u+v-58 := by omega
      rw [hw']
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
    have tt : (x%58)^2 + (y%58)^2 ≤ 3364+((x+y)%58)^2 := by
      exact_mod_cast aux (x%58) (y%58) ((x+y)%58) (by omega) (by omega) (by exact_mod_cast hm)
    omega

private theorem squareCap_small {x : ℕ} (hx : x ≤ 58) : x^2 ≤ squareCap x := by
  rcases hx.eq_or_lt with rfl|h
  · decide
  · simp [squareCap,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]

private theorem squareCap_sum {ι : Type*} (s : Finset ι) (m : ι → ℕ) (hm : ∀i∈s,m i ≤ 58) :
    (∑i∈s,(m i)^2) ≤ squareCap (∑i∈s,m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [squareCap]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (Nat.add_le_add (squareCap_small (hm i (mem_insert_self ..)))
      (ih (fun j hj => hm j (mem_insert_of_mem hj)))).trans (squareCap_add ..)

private theorem choose_square (n : ℕ) : 2 * n.choose 2 + n = n^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith


/-- Within 27 pairs of the maximum, there is exactly one 29-edge class,
with every other occurring class containing 58 edges. -/
theorem local_rigidity {ι : Type*} [DecidableEq ι] (K : Finset ι) (m : ι → ℕ)
    (upper : ∀i∈K,m i ≤ 58) (mass : (∑i∈K,m i)=1653)
    (close : 46663 ≤ (∑i∈K,(m i).choose 2)) :
    ∃r∈K,m r=29 ∧ ∀j∈K,j≠r → m j=0 ∨ m j=58 := by
  classical
  have sq : 94979 ≤ ∑i∈K,(m i)^2 := by
    have e : (∑i∈K,(m i)^2) = 2*(∑i∈K,(m i).choose 2)+(∑i∈K,m i) := by
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl (fun i _ => (choose_square _).symm)
    omega
  have vals (i : ι) (hi : i∈K) : m i=0 ∨ m i=29 ∨ m i=58 := by
    have B := squareCap_sum (K.erase i) m (fun j hj => upper j (mem_erase.mp hj).2)
    have sm := sum_erase_add K m hi
    have ss := sum_erase_add K (fun j => (m j)^2) hi
    have sm' : (∑j∈K.erase i,m j)=1653-m i := by omega
    rw [sm'] at B
    have h : 94979 ≤ squareCap (1653-m i)+(m i)^2 := by omega
    have finite : ∀u : Fin 59, 94979 ≤ squareCap (1653-u.val)+u.val^2 → u.val=0 ∨ u.val=29 ∨ u.val=58 := by decide +kernel
    exact finite ⟨m i,by have h := upper i hi;omega⟩ h
  let F := K.filter (fun i => m i=29)
  have ser : (∑i∈K,(m i)^2)+841*F.card=58*1653 := by
    have eq : ∀i∈K,(m i)^2+841*(if m i=29 then 1 else 0) = 58*m i := by
      intro i hi
      rcases vals i hi with h|h|h <;> rw [h] <;> decide
    have h := sum_congr rfl eq
    simp only [sum_add_distrib,← mul_sum] at h
    simpa [mass,F] using h
  have sz : F.card ≤ 1 := by omega
  have non : F.Nonempty := by
    by_contra! empty
    have vanish : ∀i∈K,m i=58*(if m i=58 then 1 else 0) := by
      intro i hi
      rcases vals i hi with h|h|h
      · simp [h]
      · have mem : i∈F := mem_filter.mpr ⟨hi,h⟩
        simp [empty] at mem
      · simp [h]
    have h := sum_congr rfl vanish
    simp only [← mul_sum,mass] at h
    omega
  obtain ⟨r,hr⟩ := non
  refine ⟨r,(mem_filter.mp hr).1,(mem_filter.mp hr).2,?_⟩
  intro j hj ne
  rcases vals j hj with h|h|h
  · exact .inl h
  · exact (ne (Finset.card_le_one.mp sz _ (mem_filter.mpr ⟨hj,h⟩) _ hr)).elim
  · exact .inr h

end FanStability
