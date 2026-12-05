import SevenMixedSigns
/-! Eligible seven-label pools contain no unit quartet. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii
namespace SharpHyperbola.Mixed
private theorem three_le {α : Type*} [DecidableEq α] {A : Finset α} {x y z : α}
    (xA : x∈A) (yA : y∈A) (zA : z∈A) (xy : x≠y) (xz : x≠z) (yz : y≠z) : 3≤A.card := by
  have sub : {x,y,z}⊆A := by
    intro v h; simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> assumption
  simpa [xy,xz,yz] using card_le_card sub

private theorem one_le {α : Type*} {A : Finset α} {z : α} (h : z∈A) : 0<A.card := card_pos.mpr ⟨z,h⟩

theorem safe_excludes_unit {T A : Finset ℝ} (nz : ∀t∈T,t≠0)
    (gp : NoFourConcyclic (T.image point : Set Plane))
    (safe : SafeCounts (cell A (tag T) 2).card (cell A (tag T) 3).card) {a b c d : ℝ}
    (ma : a∈T) (mb : b∈T) (mc : c∈T) (md : d∈T)
    (aa : a^2∈A) (ba : b^2∈A) (ca : c^2∈A) (da : d^2∈A)
    (ab : a^2≠b^2) (ac : a^2≠c^2) (ad : a^2≠d^2) (bc : b^2≠c^2)
    (bd : b^2≠d^2) (cd : c^2≠d^2) : a^2*b^2*c^2*d^2≠1 := by
  intro unit
  obtain ⟨neg,sa,sb,sc,sd⟩ := tag_single nz gp ma mb mc md ab ac ad bc bd cd unit
  have posM {z : ℝ} (hz : z∈T) (sz : -z∉T) (az : z^2∈A) (pz : 0<z) : z^2∈cell A (tag T) 2 :=
    mem_filter.mpr ⟨az,by simp [tag_sq hz (nz _ hz),sz,pz]⟩
  have negM {z : ℝ} (hz : z∈T) (sz : -z∉T) (az : z^2∈A) (pz : z<0) : z^2∈cell A (tag T) 3 :=
    mem_filter.mpr ⟨az,by simp [tag_sq hz (nz _ hz),sz,not_lt_of_gt pz]⟩
  rcases lt_or_gt_of_ne (nz _ ma) with ha|ha <;>
    rcases lt_or_gt_of_ne (nz _ mb) with hb|hb <;>
    rcases lt_or_gt_of_ne (nz _ mc) with hc|hc <;>
    rcases lt_or_gt_of_ne (nz _ md) with hd|hd
  · have positive : 0<a*b*(c*d) := mul_pos (mul_pos_of_neg_of_neg ha hb) (mul_pos_of_neg_of_neg hc hd)
    rw [←mul_assoc,neg] at positive
    norm_num at positive
  · have h3 := three_le (negM ma sa aa ha) (negM mb sb ba hb) (negM mc sc ca hc) ab ac bc
    have h1 := one_le (posM md sd da hd)
    rcases safe with h|h|⟨u,v⟩ <;> omega
  · have h3 := three_le (negM ma sa aa ha) (negM mb sb ba hb) (negM md sd da hd) ab ad bd
    have h1 := one_le (posM mc sc ca hc)
    rcases safe with h|h|⟨u,v⟩ <;> omega
  · have positive : 0<a*b*(c*d) := mul_pos (mul_pos_of_neg_of_neg ha hb) (mul_pos hc hd)
    rw [←mul_assoc,neg] at positive
    norm_num at positive
  · have h3 := three_le (negM ma sa aa ha) (negM mc sc ca hc) (negM md sd da hd) ac ad cd
    have h1 := one_le (posM mb sb ba hb)
    rcases safe with h|h|⟨u,v⟩ <;> omega
  · have positive : 0<a*b*(c*d) := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ha hb) (mul_neg_of_neg_of_pos hc hd)
    rw [←mul_assoc,neg] at positive
    norm_num at positive
  · have positive : 0<a*b*(c*d) := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ha hb) (mul_neg_of_pos_of_neg hc hd)
    rw [←mul_assoc,neg] at positive
    norm_num at positive
  · have h3 := three_le (posM mb sb ba hb) (posM mc sc ca hc) (posM md sd da hd) bc bd cd
    have h1 := one_le (negM ma sa aa ha)
    rcases safe with h|h|⟨u,v⟩ <;> omega
  · have h3 := three_le (negM mb sb ba hb) (negM mc sc ca hc) (negM md sd da hd) bc bd cd
    have h1 := one_le (posM ma sa aa ha)
    rcases safe with h|h|⟨u,v⟩ <;> omega
  · have positive : 0<a*b*(c*d) := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha hb) (mul_neg_of_neg_of_pos hc hd)
    rw [←mul_assoc,neg] at positive
    norm_num at positive
  · have positive : 0<a*b*(c*d) := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha hb) (mul_neg_of_pos_of_neg hc hd)
    rw [←mul_assoc,neg] at positive
    norm_num at positive
  · have h3 := three_le (posM ma sa aa ha) (posM mc sc ca hc) (posM md sd da hd) ac ad cd
    have h1 := one_le (negM mb sb ba hb)
    rcases safe with h|h|⟨u,v⟩ <;> omega
  · have positive : 0<a*b*(c*d) := mul_pos (mul_pos ha hb) (mul_pos_of_neg_of_neg hc hd)
    rw [←mul_assoc,neg] at positive
    norm_num at positive
  · have h3 := three_le (posM ma sa aa ha) (posM mb sb ba hb) (posM md sd da hd) ab ad bd
    have h1 := one_le (negM mc sc ca hc)
    rcases safe with h|h|⟨u,v⟩ <;> omega
  · have h3 := three_le (posM ma sa aa ha) (posM mb sb ba hb) (posM mc sc ca hc) ab ac bc
    have h1 := one_le (negM md sd da hd)
    rcases safe with h|h|⟨u,v⟩ <;> omega
  · have positive : 0<a*b*(c*d) := mul_pos (mul_pos ha hb) (mul_pos hc hd)
    rw [←mul_assoc,neg] at positive
    norm_num at positive
end SharpHyperbola.Mixed
