import Mathlib
open Finset
namespace HyperbolaQuartets
variable {α : Type*} [DecidableEq α]

theorem complete_pair {Q : Finset α} (size : Q.card=4) {c d : α} (hc : c∈Q) (hd : d∈Q) (cd : c≠d) :
    ∃ a b, a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ Q={a,b,c,d} := by
  have sub : {c,d}⊆Q:=insert_subset hc (singleton_subset_iff.mpr hd)
  have e:=card_sdiff_add_card_eq_card sub
  rw [size,card_pair cd] at e
  obtain ⟨a,b,ab,eq⟩:=card_eq_two.mp (show (Q\{c,d}).card=2 by omega)
  have ne (x) (hx : x∈({a,b} : Finset α)) : x≠c ∧ x≠d := by
    have out:=(mem_sdiff.mp (eq ▸ hx)).2
    simpa using out
  have ac:=ne a (by simp)
  have bc:=ne b (by simp)
  have all:=sdiff_union_of_subset sub
  rw [eq] at all
  exact ⟨a,b,ab,ac.1,ac.2,bc.1,bc.2,by rw [←all];ext;simp;tauto⟩

theorem share_pair {Q T U : Finset α} (q4 : Q.card=4) (ht : T⊆Q) (hu : U⊆Q)
    (t3 : T.card=3) (u3 : U.card=3) (ne : T≠U) :
    ∃ a b c d, a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
      T={a,b,c} ∧ U={a,b,d} ∧ Q={a,b,c,d} := by
  have le : (T∪U).card≤4:=q4 ▸ card_le_card (union_subset ht hu)
  have lt : 3<(T∪U).card := by
    by_contra! low
    have t:=eq_of_subset_of_card_le (subset_union_left (s₁:=T) (s₂:=U)) (by omega)
    have u:=eq_of_subset_of_card_le (subset_union_right (s₁:=T) (s₂:=U)) (by omega)
    exact ne (t.trans u.symm)
  have total:=eq_of_subset_of_card_le (union_subset ht hu) (by omega)
  have count:=card_union_add_card_inter T U
  obtain ⟨a,b,ab,inter⟩:=card_eq_two.mp (show (T∩U).card=2 by omega)
  have ta : (T∩U)⊆T:=inter_subset_left
  have ua : (T∩U)⊆U:=inter_subset_right
  have tc:=card_sdiff_add_card_eq_card ta
  have uc:=card_sdiff_add_card_eq_card ua
  obtain ⟨c,ce⟩:=card_eq_one.mp (show (T\(T∩U)).card=1 by omega)
  obtain ⟨d,de⟩:=card_eq_one.mp (show (U\(T∩U)).card=1 by omega)
  have cf : c∉(T∩U):=(mem_sdiff.mp (ce ▸ mem_singleton_self c)).2
  have df : d∉(T∩U):=(mem_sdiff.mp (de ▸ mem_singleton_self d)).2
  rw [inter] at cf df
  have cne : c≠a ∧ c≠b := by simpa using cf
  have dne : d≠a ∧ d≠b := by simpa using df
  have t:=sdiff_union_of_subset ta
  have u:=sdiff_union_of_subset ua
  rw [ce,inter] at t
  rw [de,inter] at u
  have tx : T={a,b,c} := by rw [←t];ext;simp;tauto
  have ux : U={a,b,d} := by rw [←u];ext;simp;tauto
  have cd : c≠d := by rintro rfl;exact ne (tx.trans ux.symm)
  exact ⟨a,b,c,d,ab,cne.1.symm,dne.1.symm,cne.2.symm,dne.2.symm,cd,tx,ux,
    by rw [←total,tx,ux];ext;simp⟩
end HyperbolaQuartets
