import PolymerGeometry

open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar PolygonShell
namespace PolygonPolymer

private theorem profile_split {n : ℕ} (hn : 3≤n) (T : Tri n) (k : ℕ)
    (A B : Finset (Diag n)) (size : (A∪B).card=k) (sub : A∪B⊆T.val)
    (dis : Disjoint A B) (sep : separated T A B) :
    profile T (A∪B)=profile T A*profile T B := by
  classical
  induction k using Nat.strong_induction_on generalizing A B with
  | h k ih =>
    by_cases ha : A.Nonempty
    case neg => rw [not_nonempty_iff_eq_empty.mp ha,empty_union,profile_empty,one_mul]
    by_cases hb : B.Nonempty
    case neg => rw [not_nonempty_iff_eq_empty.mp hb,union_empty,profile_empty,mul_one]
    rcases face_dichotomy n hn T (A∪B) sub (ha.mono subset_union_left) with
      ⟨m,U,f,dim,labels,model⟩|⟨L,R,eq,lr,ln,rn,prod⟩
    · have pos := card_pos.mpr (ha.mono (subset_union_left (s₂:=B)))
      have con : linked T (A∪B):=labels ▸ model.map_linked (Subset.rfl) (AssocDual.linked_all (by omega) U)
      obtain ⟨a,ax,b,bx,c⟩:=con.2 A B rfl dis ha hb
      exact (sep _ ax _ bx c).elim
    · have left : L⊆A∪B := eq ▸ subset_union_left
      have right : R⊆A∪B := eq ▸ subset_union_right
      have splitAL : A∩L ∪ B∩L=L := by
        rw [←union_inter_distrib_right,inter_eq_right.mpr left]
      have splitAR : A∩R ∪ B∩R=R := by
        rw [←union_inter_distrib_right,inter_eq_right.mpr right]
      have splitA : A∩L ∪ A∩R=A := by
        rw [←inter_union_distrib_left,eq,inter_eq_left.mpr subset_union_left]
      have splitB : B∩L ∪ B∩R=B := by
        rw [←inter_union_distrib_left,eq,inter_eq_left.mpr subset_union_right]
      have sizes := card_union_of_disjoint lr
      rw [eq,size] at sizes
      have hl := card_pos.mpr ln
      have hr := card_pos.mpr rn
      have recess (K : Finset (Diag n)) (hK : K⊆A∪B) (little : K.card<k)
          (parts : A∩K ∪ B∩K=K) : profile T K=profile T (A∩K)*profile T (B∩K) := by
        have z := ih K.card little (A∩K) (B∩K) (congrArg card parts)
          (parts.symm ▸ hK.trans sub) (dis.mono inter_subset_left inter_subset_left)
          (fun a ax b bx=>sep a (mem_inter.mp ax).1 b (mem_inter.mp bx).1)
        rwa [parts] at z
      have lprod:=recess L left (by omega) splitAL
      have rprod:=recess R right (by omega) splitAR
      have aprod:=prod _ (inter_subset_right (s₁:=A) (s₂:=L)) _ (inter_subset_right (s₁:=A) (s₂:=R))
      have bprod:=prod _ (inter_subset_right (s₁:=B) (s₂:=L)) _ (inter_subset_right (s₁:=B) (s₂:=R))
      rw [splitA] at aprod
      rw [splitB] at bprod
      rw [←eq,prod L Subset.rfl R Subset.rfl,lprod,rprod,aprod,bprod]
      ac_rfl

theorem activity_union {n : ℕ} (hn : 3≤n) (T : Tri n) (A B : Finset (Diag n))
    (sub : A∪B⊆T.val) (dis : Disjoint A B) (sep : separated T A B) :
    activity T (A∪B)=activity T A*activity T B := by
  apply Polynomial.coe_injective ℕ
  simpa only [Polynomial.coe_mul,activity_series] using profile_split hn T _ A B rfl sub dis sep

end PolygonPolymer
#print axioms PolygonPolymer.activity_union
