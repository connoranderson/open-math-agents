import NineCutBase

/-! Count a directed block difference by its two poor faces and its nonpoor
face inside a five-set. -/

open Finset
namespace Erdos827Bound.NineCut
variable {α : Type*} [DecidableEq α] {X Q : Finset α} {F : Finset (Finset α)}

private theorem transpose_losses {ι β : Type*} [DecidableEq β] (I : Finset ι) (Z : Finset β)
    (G : ι → Finset β) (h : ∀ i∈I, ∀ j∈I, G i\G j ⊆ Z) :
    (∑ i∈I, ∑ j∈I, (G i\G j).card) =
      ∑ z∈Z, (I.filter (fun i => z∈G i)).card * (I.filter (fun j => z∉G j)).card := by
  classical
  have hd (i) (hi : i∈I) (j) (hj : j∈I) :
      (G i\G j).card = ∑ z∈Z, (if z∈G i then 1 else 0)*(if z∈G j then 0 else 1) := by
    have e : G i\G j = Z.filter (fun z => z∈G i ∧ z∉G j) := by
      ext z
      exact ⟨fun hz => mem_filter.mpr ⟨h i hi j hj hz,mem_sdiff.mp hz⟩,fun hz => mem_sdiff.mpr (mem_filter.mp hz).2⟩
    rw [e,card_filter]
    apply sum_congr rfl
    intro z _
    split_ifs <;> simp_all
  calc
    _ = ∑ i∈I, ∑ j∈I, ∑ z∈Z, (if z∈G i then 1 else 0)*(if z∈G j then 0 else 1) :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => hd i hi j hj
    _ = ∑ z∈Z, ∑ i∈I, ∑ j∈I, (if z∈G i then 1 else 0)*(if z∈G j then 0 else 1) := by
      conv_lhs => enter [2,i]; rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro z _
      simp only [card_filter,Finset.sum_mul_sum]
      simp

private theorem within_face (hf : F ⊆ X.powersetCard 4) (qF : Q∈F) {z : α} (hz : z∈X\Q) :
    let I := Q.powersetCard 3
    let k := shadowDown F (insert z Q)
    (I.filter (fun T => z∈block X F T)).card = k-1 ∧
      (I.filter (fun T => z∉block X F T)).card = 5-k := by
  classical
  obtain ⟨zx,zq⟩ := mem_sdiff.mp hz
  have q4 := (mem_powersetCard.mp (hf qF)).2
  let I := Q.powersetCard 3
  let G := I.filter (fun T => z∈block X F T)
  let D := F.filter (·⊆insert z Q)
  have e : D.erase Q = G.image (insert z) := by
    ext P
    constructor
    · intro h
      obtain ⟨hne,hD⟩ := mem_erase.mp h
      obtain ⟨pF,hsub⟩ := mem_filter.mp hD
      have p4 := (mem_powersetCard.mp (hf pF)).2
      have zp : z ∈ P := by
        by_contra hn
        apply hne
        apply eq_of_subset_of_card_le _ (by omega)
        intro b hb
        exact (mem_insert.mp (hsub hb)).resolve_left (fun e => hn (e ▸ hb))
      let T := P.erase z
      have hT : T ∈ I := by
        apply mem_powersetCard.mpr
        refine ⟨fun b hb => (mem_insert.mp (hsub (mem_erase.mp hb).2)).resolve_left (mem_erase.mp hb).1,?_⟩
        simp [T,card_erase_of_mem zp,p4]
      have ins : insert z T=P := insert_erase zp
      have hblock : z ∈ block X F T := (mem_block_of_notMem (notMem_erase _ _)).mpr ⟨zx,by rw [ins]; exact pF⟩
      exact mem_image.mpr ⟨T,mem_filter.mpr ⟨hT,hblock⟩,ins⟩
    · intro h
      obtain ⟨T,hT,rfl⟩ := mem_image.mp h
      obtain ⟨hTI,hb⟩ := mem_filter.mp hT
      have sub := (mem_powersetCard.mp hTI).1
      have zt : z ∉ T := fun hz => zq (sub hz)
      exact mem_erase.mpr ⟨fun te => zq (te ▸ mem_insert_self _ _),
        mem_filter.mpr ⟨((mem_block_of_notMem zt).mp hb).2,insert_subset_insert _ sub⟩⟩
  have him : (G.image (insert z)).card = G.card := by
    apply card_image_of_injOn
    intro T hT U hU he
    have nT : z ∉ T := fun m => zq ((mem_powersetCard.mp (mem_filter.mp hT).1).1 m)
    have nU : z ∉ U := fun m => zq ((mem_powersetCard.mp (mem_filter.mp hU).1).1 m)
    simpa [nT,nU] using congrArg (fun p : Finset α => p.erase z) he
  have qD : Q∈D := mem_filter.mpr ⟨qF,subset_insert ..⟩
  have hcard := congrArg card e
  rw [card_erase_of_mem qD,him] at hcard
  have qpos := card_pos.mpr (show D.Nonempty from ⟨Q,qD⟩)
  have whole : I.card=4 := by simp [I,card_powersetCard,q4]
  have complement := card_filter_add_card_filter_not (s:=I) (p:=fun T => z∈block X F T)
  change G.card+(I.filter (fun T => z∉block X F T)).card=I.card at complement
  change G.card=D.card-1 ∧ (I.filter (fun T => z∉block X F T)).card=5-D.card
  omega

/-- Directed-cut identity. Each summand on the left is the number of choices
of one vertex extending the first triple to a poor face and the second to a
nonpoor face. Every choice has a unique poor quartet and ambient quintet. -/
theorem directed_cut_identity (hf : F ⊆ X.powersetCard 4) :
    (∑ Q∈F, ∑ T∈Q.powersetCard 3, ∑ U∈Q.powersetCard 3, (block X F T\block X F U).card) =
      shadowDelta X F := by
  let g (Y : Finset α) := (shadowDown F Y-1)*(5-shadowDown F Y)
  calc
    _ = ∑ Q∈F, ∑ z∈X\Q, g (insert z Q) := by
      refine sum_congr rfl fun Q qF => ?_
      rw [transpose_losses (Q.powersetCard 3) (X\Q) (block X F)]
      · refine sum_congr rfl fun z hz => ?_
        have h := within_face hf qF hz
        exact congrArg₂ (·*·) h.1 h.2
      · intro T hT U hU z hz
        obtain ⟨hin,hout⟩ := mem_sdiff.mp hz
        exact mem_sdiff.mpr ⟨block_subset ((mem_powersetCard.mp hT).1.trans (mem_powersetCard.mp (hf qF)).1) hin,
          fun h => hout (face_in_block hf qF hU h)⟩
    _ = _ := by rw [sum_extensions hf g]; simp only [shadowDelta,g,Nat.mul_assoc]

end Erdos827Bound.NineCut
