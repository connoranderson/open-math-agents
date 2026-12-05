import OMAReductions.R_mo_511219_R1

open OMA.S_mo_511219
namespace AssocCuts

abbrev Diag (n : ℕ) := Fin n × Fin n

def lift {a n : ℕ} (e : Fin a ↪o Fin n) : Diag a ↪ Diag n := e.toEmbedding.prodMap e.toEmbedding

@[simp] theorem lift_mk {a n : ℕ} (e : Fin a ↪o Fin n) (x y : Fin a) :
    lift e (x,y)=(e x,e y) := rfl

theorem lift_cross {a n : ℕ} (e : Fin a ↪o Fin n) (x y : Diag a) :
    Crosses (lift e x) (lift e y) ↔ Crosses x y := by
  rcases x with ⟨p,q⟩
  rcases y with ⟨r,s⟩
  simp only [lift_mk,Crosses,e.lt_iff_lt]

structure Frame (n a b : ℕ) where
  left : Fin a ↪o Fin n
  right : Fin b ↪o Fin n
  walls : Finset (Diag n)
  walls_ok : ∀w∈walls,IsDiag n w
  walls_compat : ∀u∈walls,∀v∈walls,¬Crosses u v
  left_ok : ∀ x, IsDiag a x → IsDiag n (lift left x)
  right_ok : ∀ x, IsDiag b x → IsDiag n (lift right x)
  left_clear : ∀ x, IsDiag a x → ∀w∈walls,¬Crosses (lift left x) w
  right_clear : ∀ x, IsDiag b x → ∀w∈walls,¬Crosses (lift right x) w
  separated : ∀ x, IsDiag a x → ∀ y, IsDiag b y → ¬Crosses (lift left x) (lift right y)
  left_no_wall : ∀x, IsDiag a x → lift left x ∉ walls
  right_no_wall : ∀x, IsDiag b x → lift right x ∉ walls
  disjoint : ∀x, IsDiag a x → ∀y, IsDiag b y → lift left x ≠ lift right y
  classes : ∀d, IsDiag n d → (∀w∈walls,¬Crosses d w) →
    d∈walls ∨ (∃x, IsDiag a x ∧ lift left x=d) ∨ (∃y, IsDiag b y ∧ lift right y=d)

namespace Frame

variable {n a b : ℕ} (E : Frame n a b)

def joined (A : Tri a) (B : Tri b) : Finset (Diag n) :=
    E.walls ∪ (A.val.map (lift E.left)) ∪ (B.val.map (lift E.right))

theorem mem_joined (A : Tri a) (B : Tri b) (d : Diag n) :
    d ∈ E.joined A B ↔ d∈E.walls ∨ (∃x∈A.val,lift E.left x=d) ∨ (∃y∈B.val,lift E.right y=d) := by
  simp only [joined,Finset.mem_union,Finset.mem_map,or_assoc]

theorem joined_valid (A : Tri a) (B : Tri b) : IsTriangulation n (E.joined A B) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro d hd
    rcases (E.mem_joined A B d).mp hd with hw|⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
    · exact E.walls_ok _ hw
    · exact E.left_ok _ (A.prop.1 _ hx)
    · exact E.right_ok _ (B.prop.1 _ hy)
  · intro d hd f hf
    rw [E.mem_joined] at hd hf
    rcases hd with hd|⟨x,hx,rfl⟩|⟨y,hy,rfl⟩ <;> rcases hf with hf|⟨u,hu,rfl⟩|⟨v,hv,rfl⟩
    · exact E.walls_compat _ hd _ hf
    · exact fun c => E.left_clear _ (A.prop.1 _ hu) _ hd c.symm
    · exact fun c => E.right_clear _ (B.prop.1 _ hv) _ hd c.symm
    · exact E.left_clear _ (A.prop.1 _ hx) _ hf
    · exact fun c => A.prop.2.1 _ hx _ hu ((lift_cross ..).mp c)
    · exact E.separated _ (A.prop.1 _ hx) _ (B.prop.1 _ hv)
    · exact E.right_clear _ (B.prop.1 _ hy) _ hf
    · exact fun c => E.separated _ (A.prop.1 _ hu) _ (B.prop.1 _ hy) c.symm
    · exact fun c => B.prop.2.1 _ hy _ hv ((lift_cross ..).mp c)
  · intro d hd missing
    by_cases hit : ∃w∈E.walls,Crosses d w
    · obtain ⟨w,hw,c⟩:=hit
      exact ⟨w,(E.mem_joined ..).mpr (.inl hw),c⟩
    have clear : ∀w∈E.walls,¬Crosses d w := fun w hw c => hit ⟨w,hw,c⟩
    rw [E.mem_joined] at missing
    rcases E.classes _ hd clear with hw|⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
    · exact False.elim (missing (.inl hw))
    · obtain ⟨u,hu,c⟩:=A.prop.2.2 x hx (fun h => missing (.inr (.inl ⟨x,h,rfl⟩)))
      exact ⟨_,(E.mem_joined ..).mpr (.inr (.inl ⟨u,hu,rfl⟩)),(lift_cross ..).mpr c⟩
    · obtain ⟨v,hv,c⟩:=B.prop.2.2 y hy (fun h => missing (.inr (.inr ⟨y,h,rfl⟩)))
      exact ⟨_,(E.mem_joined ..).mpr (.inr (.inr ⟨v,hv,rfl⟩)),(lift_cross ..).mpr c⟩

noncomputable def restrict {v : ℕ} (e : Fin v ↪o Fin n) (T : Tri n) : Finset (Diag v) := by
  classical
  exact Finset.univ.filter (fun d => IsDiag v d ∧ lift e d∈T.val)

theorem mem_restrict {v : ℕ} (e : Fin v ↪o Fin n) (T : Tri n) (x : Diag v) :
     x∈restrict e T ↔ IsDiag v x ∧ lift e x∈T.val := by
  classical
  simp [restrict]

theorem restrict_valid {v : ℕ} (e : Fin v ↪o Fin n) (T : Tri n) (_forced : E.walls⊆T.val)
    (ok : ∀x,IsDiag v x → IsDiag n (lift e x))
    (coverage : ∀x,IsDiag v x → ∀d∈T.val,Crosses (lift e x) d → ∃y,IsDiag v y ∧ lift e y=d) :
    IsTriangulation v (restrict e T) := by
  refine ⟨fun d hd => ((mem_restrict ..).mp hd).1,?_,?_⟩
  · intro d hd f hf c
    exact T.prop.2.1 _ ((mem_restrict ..).mp hd).2 _ ((mem_restrict ..).mp hf).2 ((lift_cross ..).mpr c)
  · intro d hd om
    obtain ⟨z,hz,c⟩:=T.prop.2.2 _ (ok _ hd) (fun h => om ((mem_restrict ..).mpr ⟨hd,h⟩))
    obtain ⟨y,hy,rfl⟩:=coverage d hd z hz c
    exact ⟨y,(mem_restrict ..).mpr ⟨hy,hz⟩,(lift_cross ..).mp c⟩

theorem left_valid (T : Tri n) (forced : E.walls⊆T.val) :
    IsTriangulation a (restrict E.left T) := by
  apply E.restrict_valid E.left T forced E.left_ok
  intro x hx d hd c
  rcases E.classes d (T.prop.1 _ hd) (fun w hw => T.prop.2.1 _ hd _ (forced hw)) with hw|h|⟨y,hy,rfl⟩
  · exact False.elim (E.left_clear _ hx _ hw c)
  · exact h
  · exact False.elim (E.separated _ hx _ hy c)

theorem right_valid (T : Tri n) (forced : E.walls⊆T.val) :
    IsTriangulation b (restrict E.right T) := by
  apply E.restrict_valid E.right T forced E.right_ok
  intro y hy d hd c
  rcases E.classes d (T.prop.1 _ hd) (fun w hw => T.prop.2.1 _ hd _ (forced hw)) with hw|⟨x,hx,rfl⟩|h
  · exact False.elim (E.right_clear _ hy _ hw c)
  · exact False.elim (E.separated _ hx _ hy c.symm)
  · exact h

noncomputable def equiv : (Tri a × Tri b) ≃ {T : Tri n // E.walls⊆T.val} where
  toFun P := ⟨⟨E.joined P.1 P.2,E.joined_valid ..⟩,fun d hd => (E.mem_joined ..).mpr (.inl hd)⟩
  invFun T := (⟨restrict E.left T.1,E.left_valid _ T.2⟩,⟨restrict E.right T.1,E.right_valid _ T.2⟩)
  left_inv P := by
    apply Prod.ext <;> apply Subtype.ext <;> ext d
    · change d∈restrict E.left ⟨E.joined P.1 P.2,_⟩ ↔ _
      rw [mem_restrict E.left (show Tri n from ⟨_,E.joined_valid P.1 P.2⟩) d]
      change IsDiag a d ∧ lift E.left d∈E.joined P.1 P.2 ↔ _
      rw [E.mem_joined]
      constructor
      · rintro ⟨hd,hw|⟨x,hx,h⟩|⟨y,hy,h⟩⟩
        · exact False.elim (E.left_no_wall _ hd hw)
        · exact (lift E.left).injective h ▸ hx
        · exact False.elim (E.disjoint _ hd _ (P.2.prop.1 _ hy) h.symm)
      · exact fun h => ⟨P.1.prop.1 d h,.inr (.inl ⟨d,h,rfl⟩)⟩
    · change d∈restrict E.right ⟨E.joined P.1 P.2,_⟩ ↔ _
      rw [mem_restrict E.right (show Tri n from ⟨_,E.joined_valid P.1 P.2⟩) d]
      change IsDiag b d ∧ lift E.right d∈E.joined P.1 P.2 ↔ _
      rw [E.mem_joined]
      constructor
      · rintro ⟨hd,hw|⟨x,hx,h⟩|⟨y,hy,h⟩⟩
        · exact False.elim (E.right_no_wall _ hd hw)
        · exact False.elim (E.disjoint _ (P.1.prop.1 _ hx) _ hd h)
        · exact (lift E.right).injective h ▸ hy
      · exact fun h => ⟨P.2.prop.1 d h,.inr (.inr ⟨d,h,rfl⟩)⟩
  right_inv T := by
    apply Subtype.ext; apply Subtype.ext;ext d
    change d∈E.joined _ _ ↔ d∈T.1.val
    rw [E.mem_joined]
    constructor
    · rintro (hw | ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩)
      · exact T.2 hw
      · exact ((mem_restrict ..).mp hx).2
      · exact ((mem_restrict ..).mp hy).2
    · intro hd
      rcases E.classes d (T.1.prop.1 _ hd) (fun w hw => T.1.prop.2.1 _ hd _ (T.2 hw)) with hw|⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
      · exact .inl hw
      · exact .inr (.inl ⟨x,(mem_restrict ..).mpr ⟨hx,hd⟩,rfl⟩)
      · exact .inr (.inr ⟨y,(mem_restrict ..).mpr ⟨hy,hd⟩,rfl⟩)

end Frame
end AssocCuts
