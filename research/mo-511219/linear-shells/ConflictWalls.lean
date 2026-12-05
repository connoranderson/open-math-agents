import CleanGeometry

/-! A replacement crosses another replacement exactly when the corresponding original
diagonal is a side of the first flip quadrilateral. -/
open scoped Classical
open Finset OMA.S_mo_511219 EarDistance AssocCuts
namespace AssocFar

private def sides {n : ℕ} (a b c d : Fin n) : Finset (Diag n) :=
  {(a,b),(b,c),(c,d),(a,d)}

def quadWalls {n : ℕ} (e f : Diag n) : Finset (Diag n) :=
  if e.1<f.1 then sides e.1 f.1 e.2 f.2 else sides f.1 e.1 f.2 e.2

private theorem cover_side {n : ℕ} {a b c d : Fin n} (ab : a<b) (bc : b<c) (cd : c<d)
    {s z : Diag n} (hs : s∈sides a b c d) (hit : Crosses s z) :
    (Crosses (a,c) z ∨ Crosses (b,d) z) ∧ ¬Crosses s (a,c) ∧ ¬Crosses s (b,d) := by
  simp only [sides,mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl <;>
    simp only [Crosses,Fin.lt_def] at * <;> omega

private theorem hits_wall {n : ℕ} {a b c d : Fin n} (ab : a<b) (bc : b<c) (cd : c<d)
    {g : Diag n} (cross : Crosses (a,c) g ∨ Crosses (b,d) g)
    (ne₁ : g≠(a,c)) (ne₂ : g≠(b,d)) : ∃w∈sides a b c d, Crosses g w := by
  by_contra! clear
  have u:=clear (a,b) (by simp [sides])
  have v:=clear (b,c) (by simp [sides])
  have x:=clear (c,d) (by simp [sides])
  have y:=clear (a,d) (by simp [sides])
  rcases g with ⟨p,q⟩
  have n₁ : ¬(p.val=a.val ∧ q.val=c.val) := fun h => ne₁ (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  have n₂ : ¬(p.val=b.val ∧ q.val=d.val) := fun h => ne₂ (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  simp only [Crosses,Fin.lt_def] at *
  omega

private theorem escapes_wall {n : ℕ} {a b c d : Fin n} (ab : a<b) (bc : b<c) (cd : c<d)
    {s g : Diag n} (hs : s∈sides a b c d) (gs : Crosses g s)
    (hc : ¬Crosses g (a,c)) (hd : ¬Crosses g (b,d)) :
    ∃ t∈sides a b c d, t≠s ∧ Crosses g t := by
  by_contra! stop
  have aux (t) (ht : t∈sides a b c d) : t=s ∨ ¬Crosses g t := or_iff_not_imp_left.mpr (stop t ht)
  have u:=aux (a,b) (by simp [sides])
  have v:=aux (b,c) (by simp [sides])
  have x:=aux (c,d) (by simp [sides])
  have y:=aux (a,d) (by simp [sides])
  simp only [sides,mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl <;>
    simp only [Crosses,Fin.lt_def,Prod.mk.injEq,Fin.ext_iff] at * <;> omega

private theorem four_properties {n : ℕ} {e f : Diag n} (ef : Crosses e f) :
    (∀s∈quadWalls e f,∀z, Crosses s z → (Crosses e z ∨ Crosses f z) ∧ ¬Crosses s e) ∧
    (∀g, Crosses f g → g≠e → g≠f → ∃w∈quadWalls e f, Crosses g w) ∧
    (∀s∈quadWalls e f,∀g, Crosses g s → ¬Crosses g e → ¬Crosses g f →
      ∃t∈quadWalls e f,t≠s ∧ Crosses g t) := by
  rcases e with ⟨a,c⟩
  rcases f with ⟨b,d⟩
  rcases ef with ⟨ab,bc,cd⟩|⟨ba,ad,dc⟩
  · simp only [quadWalls,if_pos ab]
    exact ⟨fun _ sm _ hit => ⟨(cover_side ab bc cd sm hit).1,(cover_side ab bc cd sm hit).2.1⟩,
      fun _ hit ne nf => hits_wall ab bc cd (.inr hit) ne nf,
      fun _ sm _ hit nc nd => escapes_wall ab bc cd sm hit nc nd⟩
  · simp only [quadWalls,if_neg ba.not_gt]
    exact ⟨fun _ sm _ hit => ⟨(cover_side ba ad dc sm hit).1.symm,(cover_side ba ad dc sm hit).2.2⟩,
      fun _ hit ne nf => hits_wall ba ad dc (.inl hit) nf ne,
      fun _ sm _ hit nc nd => escapes_wall ba ad dc sm hit nd nc⟩

theorem conflict_iff_wall {n : ℕ} {T : Tri n} {e b : Diag n} (he : e∈T.val) (hb : b∈T.val)
    (ne : e≠b) : Crosses (replacement T e) (replacement T b) ↔ b∈quadWalls e (replacement T e) := by
  have ex:=exclusive T e he
  have bx:=exclusive T b hb
  obtain ⟨cover,hit,escape⟩:=four_properties ((ex e he).2 rfl).symm
  have belongs {s g} (sm : s∈quadWalls e (replacement T e)) (gs : Crosses g s) : s∈T.val := by
    by_contra miss
    obtain ⟨z,zt,sz⟩:=T.prop.2.2 s (valid_of_cross gs.symm) miss
    obtain ⟨ez|fz,se⟩ := cover s sm z sz
    · exact T.prop.2.1 _ he _ zt ez
    · exact se ((ex z zt).1 fz ▸ sz)
  constructor
  · intro cross
    have bo : replacement T b ≠ e := fun eq => repl_notMem T hb (eq ▸ he)
    obtain ⟨s,sm,gs⟩ := hit _ cross bo (fun eq => ne (repl_inj T hb he eq).symm)
    exact (bx s (belongs sm gs)).1 gs ▸ sm
  · intro bm
    by_contra bad
    obtain ⟨s,sm,ns,cs⟩:=escape _ bm _ ((bx b hb).2 rfl) (fun h => ne ((bx e he).1 h))
      (fun h => bad h.symm)
    exact ns ((bx s (belongs sm cs)).1 cs)

end AssocFar
#print axioms AssocFar.conflict_iff_wall
