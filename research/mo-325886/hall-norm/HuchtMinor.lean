import HuchtParity

namespace HuchtParity
open Matrix Finset
variable {R : Type*} [CommRing R]

/-- Increasing bijection between the row and column index sets of a minor. -/
noncomputable def columnOrder (p : Minor) : p.val.1 ≃ p.val.2 :=
  (p.val.1.orderIsoOfFin rfl).symm.toEquiv.trans (p.val.2.orderIsoOfFin p.property.symm).toEquiv

/-- A finite minor with rows and columns in the same increasing convention.
Reversing both orders leaves this determinant unchanged. -/
noncomputable def minor (X : ℕ → ℕ → R) (p : Minor) : R :=
  (Matrix.of fun (i j : p.val.1) => X i (columnOrder p j)).det

private def pack (e o : Finset ℕ) : e ⊕ o ≃ e.disjSum o where
  toFun := Sum.elim (fun i => ⟨.inl i.val,by simp⟩) (fun j => ⟨.inr j.val,by simp⟩)
  invFun := fun ⟨z,h⟩ => match z with
    | .inl i => .inl ⟨i,by simpa using h⟩
    | .inr j => .inr ⟨j,by simpa using h⟩
  left_inv := by rintro (i|j) <;> rfl
  right_inv := by rintro ⟨i|j,h⟩ <;> rfl

private noncomputable def mergeOrder (e o : Finset ℕ) : e ⊕ o ≃ merge e o :=
  (pack e o).trans (Finset.equivMap Equiv.natSumNatEquivNat.toEmbedding _)

@[simp] private theorem merge_left (e o : Finset ℕ) (i : e) :
    (mergeOrder e o (.inl i)).val = 2*i.val := rfl
@[simp] private theorem merge_right (e o : Finset ℕ) (i : o) :
    (mergeOrder e o (.inr i)).val = 2*i.val+1 := rfl

/-- Reconstruct the square Frobenius minor from its two independent Cauchy minors. -/
def combine (k l : Minor) : Minor :=
  ⟨(merge k.val.1 l.val.2,merge l.val.1 k.val.2),by
    simp only [card_merge]; have hk := k.property; have hl := l.property; omega⟩

theorem combined_minor_square (X : ℕ → ℕ → R) (k l : Minor) :
    (minor (crossHook X) (combine k l))^2 = (minor X k)^2*(minor X l)^2 := by
  let s := combine k l
  let rr : k.val.1 ⊕ l.val.1 ≃ s.val.1 :=
    (Equiv.sumCongr (Equiv.refl _) (columnOrder l)).trans (mergeOrder _ _)
  let cc : k.val.1 ⊕ l.val.1 ≃ s.val.1 :=
    ((Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.refl _) (columnOrder k)).trans
      (mergeOrder _ _))).trans (columnOrder s).symm
  apply cross_det_sq X (fun i : s.val.1 => i.val) (fun j => (columnOrder s j).val) rr cc
    (fun i => i.val) (fun i => (columnOrder k i).val) (fun j => j.val) (fun j => (columnOrder l j).val)
  · intro i; rfl
  · intro j; rfl
  · intro i
    change ((columnOrder s) ((columnOrder s).symm (mergeOrder _ _ (.inr (columnOrder k i))))).val = _
    exact (congrArg Subtype.val ((columnOrder s).apply_symm_apply _)).trans (merge_right _ _ _)
  · intro j
    change ((columnOrder s) ((columnOrder s).symm (mergeOrder _ _ (.inl j)))).val = _
    exact (congrArg Subtype.val ((columnOrder s).apply_symm_apply _)).trans (merge_left _ _ _)

noncomputable def balancedMinor (p : Balanced) : Minor := ⟨p.val,balanced_cards p⟩

theorem balanced_minor_square (X : ℕ → ℕ → R) (p : Balanced) :
    (minor (crossHook X) (balancedMinor p))^2 =
        (minor X (blocks p).1)^2 * (minor X (blocks p).2)^2 := by
  obtain ⟨⟨k,l⟩,rfl⟩ := blocks.symm.surjective p
  rw [blocks.apply_symm_apply]
  exact combined_minor_square X k l

private noncomputable def leftFiber {α β γ : Type*} (e : α ⊕ β ≃ γ) (p : γ → Prop)
    (left : ∀ i, p (e (.inl i))) (right : ∀ j, ¬p (e (.inr j))) : α ≃ {z // p z} :=
  Equiv.ofBijective (fun i => ⟨e (.inl i),left i⟩) ⟨by
    intro i j h
    exact Sum.inl.inj (e.injective (congrArg Subtype.val h)),by
    intro z
    obtain ⟨i|j,he⟩ := e.surjective z.val
    · exact ⟨i,Subtype.ext he⟩
    · exact (right j (he.symm ▸ z.property)).elim⟩

private lemma counts (s : Finset ℕ) :
    Fintype.card {i : s // i.val%2=0} = (split s).1.card ∧
    Fintype.card {i : s // i.val%2=1} = (split s).2.card := by
  obtain ⟨⟨e,o⟩,rfl⟩ := split.symm.surjective s
  change Fintype.card {i : merge e o // i.val%2=0} = _ ∧
    Fintype.card {i : merge e o // i.val%2=1} = _
  rw [split.apply_symm_apply]
  constructor
  · let f := leftFiber (mergeOrder e o) (fun x => x.val%2=0)
      (by intro i; simp) (by intro j; simp [Nat.add_mod])
    simpa using (Fintype.card_congr f).symm
  · let f := leftFiber ((Equiv.sumComm _ _).trans (mergeOrder e o)) (fun x => x.val%2=1)
      (by intro i; change ((mergeOrder e o) (.inr i)).val%2=1; simp [Nat.add_mod])
      (by intro j; change ¬((mergeOrder e o) (.inl j)).val%2=1; simp)
    simpa using (Fintype.card_congr f).symm

theorem minor_zero_of_unbalanced (X : ℕ → ℕ → R) (p : Minor)
    (bad : ¬((split p.val.1).1.card=(split p.val.2).2.card ∧
        (split p.val.2).1.card=(split p.val.1).2.card)) : minor (crossHook X) p = 0 := by
  apply cross_det_zero X (fun i : p.val.1 => i.val) (fun i => (columnOrder p i).val)
  have equiv := (columnOrder p).subtypeEquiv (p:=fun i => (columnOrder p i).val%2=1)
    (q:=fun i => i.val%2=1) (fun _ => Iff.rfl)
  rw [(counts p.val.1).1,Fintype.card_congr equiv,(counts p.val.2).2]
  have ra := card_merge (split p.val.1).1 (split p.val.1).2
  have rb := card_merge (split p.val.2).1 (split p.val.2).2
  rw [merge_split] at ra rb
  have total := p.property
  omega

theorem weighted_minor_square (X : ℕ → ℕ → R) (p : Balanced) (q : R) :
    q^(degree p.val)*(minor (crossHook X) (balancedMinor p))^2 =
      ((q^2)^(degree (blocks p).1.val)*(minor X (blocks p).1)^2) *
      ((q^2)^(degree (blocks p).2.val)*(minor X (blocks p).2)^2) := by
  rw [balanced_minor_square,degree_blocks,pow_mul,pow_add]
  ring

end HuchtParity
#print axioms HuchtParity.balanced_minor_square
#print axioms HuchtParity.minor_zero_of_unbalanced
#print axioms HuchtParity.weighted_minor_square
