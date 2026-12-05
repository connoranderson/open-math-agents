import AllFlips
import PolygonFrame

open Classical Finset OMA.S_mo_511219 EarDistance AssocMarked AssocCuts
namespace AssocFar

noncomputable def replacement {n : ℕ} (T : Tri n) (e : Diag n) : Diag n :=
    if h : e∈T.val then choose (choose_spec (flip_at T h)).2 else e

theorem exclusive {n : ℕ} (T : Tri n) (e : Diag n) (he : e∈T.val)
    (z : Diag n) (hz : z∈T.val) : Crosses (replacement T e) z ↔ z=e := by
  let U:=choose (flip_at T he)
  have step : Flip e T U:=choose_spec (flip_at T he)
  let f:=choose step.2
  have spec : Crosses e f ∧ U.val=insert f (T.val.erase e):=choose_spec step.2
  have eq : replacement T e=f := by simp only [replacement,dif_pos he];rfl
  rw [eq]
  constructor
  · intro c
    by_contra ne
    exact U.prop.2.1 _ (spec.2 ▸ mem_insert_self ..) _ (spec.2 ▸ mem_insert_of_mem (mem_erase.mpr ⟨ne,hz⟩)) c
  · rintro rfl;exact spec.1.symm

theorem repl_notMem {n : ℕ} (T : Tri n) {e : Diag n} (he : e∈T.val) : replacement T e∉T.val := by
  intro h
  exact T.prop.2.1 _ h _ he ((exclusive T e he e he).mpr rfl)

theorem repl_inj {n : ℕ} (T : Tri n) {a b : Diag n} (ha : a∈T.val) (hb : b∈T.val)
    (eq : replacement T a=replacement T b) : a=b := by
  have h:=(exclusive T a ha a ha).mpr rfl
  rw [eq] at h
  exact (exclusive T b hb a ha).mp h

def clean {n : ℕ} (T : Tri n) (A : Finset (Diag n)) : Prop :=
    A⊆T.val ∧ ∀a∈A,∀b∈A,¬Crosses (replacement T a) (replacement T b)

theorem clean_mono {n : ℕ} {T : Tri n} {A B : Finset (Diag n)} (h : clean T A) (sub : B⊆A) : clean T B :=
    ⟨sub.trans h.1,fun _ ha _ hb => h.2 _ (sub ha) _ (sub hb)⟩

theorem extend_valid {n : ℕ} (A : Finset (Diag n)) (ok : ∀e∈A,IsDiag n e)
    (safe : ∀e∈A,∀f∈A,¬Crosses e f) : ∃T:Tri n,A⊆T.val := by
  classical
  let Q:=(univ : Finset (Diag n)).powerset.filter (fun S => A⊆S ∧ (∀e∈S, IsDiag n e) ∧ ∀e∈S,∀f∈S,¬Crosses e f)
  have am : A∈Q := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),Subset.rfl,ok,safe⟩
  obtain ⟨S,hs,top⟩:=exists_max_image Q card ⟨A,am⟩
  obtain ⟨_,as,vs,ss⟩:=mem_filter.mp hs
  refine ⟨⟨S,vs,ss,?_⟩,as⟩
  intro e he missing
  by_contra! never
  have larger : insert e S∈Q := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),as.trans (subset_insert ..),?_,?_⟩
    · intro f hf;rcases mem_insert.mp hf with rfl|hf
      · exact he
      · exact vs _ hf
    · intro f hf g hg
      rcases mem_insert.mp hf with rfl|hinF <;> rcases mem_insert.mp hg with rfl|hinG
      · simp [Crosses]
      · exact never _ hinG
      · exact fun c=>never _ hinF c.symm
      · exact ss _ hinF _ hinG
  have bound:=top _ larger
  rw [card_insert_of_notMem missing] at bound
  omega

noncomputable def changed {n : ℕ} (T : Tri n) (A : Finset (Diag n)) :=
    (T.val\A) ∪ A.image (replacement T)

theorem changed_card {n : ℕ} {T : Tri n} {A : Finset (Diag n)} (h : clean T A) :
    (changed T A).card=T.val.card := by
  classical
  have dis : Disjoint (T.val\A) (A.image (replacement T)) := by
    apply disjoint_left.mpr
    intro z hz hi;obtain ⟨e,he,rfl⟩:=mem_image.mp hi
    exact repl_notMem T (h.1 he) (mem_sdiff.mp hz).1
  have inj : Set.InjOn (replacement T) (A:Set _) := fun _ hx _ hy eq => repl_inj T (h.1 hx) (h.1 hy) eq
  rw [changed,card_union_of_disjoint dis,card_image_of_injOn inj,card_sdiff_add_card_eq_card h.1]

theorem changed_valid {n : ℕ} (hn : 2≤n) {T : Tri n} {A : Finset (Diag n)} (h : clean T A) :
    IsTriangulation n (changed T A) := by
  classical
  have ok : ∀e∈changed T A,IsDiag n e := by
    intro e he
    rcases mem_union.mp he with orig|new
    · exact T.prop.1 _ (mem_sdiff.mp orig).1
    · obtain ⟨f,hf,rfl⟩:=mem_image.mp new
      exact valid_of_cross ((exclusive T f (h.1 hf) f (h.1 hf)).mpr rfl)
  have safe : ∀e∈changed T A,∀f∈changed T A,¬Crosses e f := by
    intro e he f hf
    rcases mem_union.mp he with oe|ne <;> rcases mem_union.mp hf with ofr|nf
    · exact T.prop.2.1 _ (mem_sdiff.mp oe).1 _ (mem_sdiff.mp ofr).1
    · obtain ⟨b,hb,rfl⟩:=mem_image.mp nf
      exact fun c => (mem_sdiff.mp oe).2 ((exclusive T b (h.1 hb) e (mem_sdiff.mp oe).1).mp c.symm ▸ hb)
    · obtain ⟨a,ha,rfl⟩:=mem_image.mp ne
      exact fun c => (mem_sdiff.mp ofr).2 ((exclusive T a (h.1 ha) f (mem_sdiff.mp ofr).1).mp c ▸ ha)
    · obtain ⟨a,ha,rfl⟩:=mem_image.mp ne
      obtain ⟨b,hb,rfl⟩:=mem_image.mp nf
      exact h.2 a ha b hb
  obtain ⟨U,contains⟩:=extend_valid _ ok safe
  have size : U.val.card=(changed T A).card := by rw [changed_card h,AssocEnum.size_tri hn U,AssocEnum.size_tri hn T]
  have eq:=(eq_of_subset_of_card_le contains size.le)
  exact eq.symm ▸ U.prop

noncomputable def state {n : ℕ} (hn : 2≤n) (T : Tri n) (A : Finset (Diag n)) (h : clean T A) : Tri n :=
   ⟨changed T A,changed_valid hn h⟩

theorem lost {n : ℕ} {T : Tri n} {A : Finset (Diag n)} (h : clean T A) : T.val\changed T A=A := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨ht,notin⟩:=mem_sdiff.mp he
    by_contra no
    exact notin (mem_union_left _ (mem_sdiff.mpr ⟨ht,no⟩))
  · intro he
    apply mem_sdiff.mpr
    refine ⟨h.1 he,?_⟩
    intro z
    rcases mem_union.mp z with old|new
    · exact (mem_sdiff.mp old).2 he
    · obtain ⟨a,ha,rfl⟩:=mem_image.mp new
      exact repl_notMem T (h.1 ha) (h.1 he)

theorem state_inj {n : ℕ} {hn : 2≤n} {T : Tri n} {A B : Finset (Diag n)}
    {ha : clean T A} {hb : clean T B} (eq : state hn T A ha=state hn T B hb) : A=B := by
  have e:=congrArg (fun U:Tri n=>T.val\U.val) eq
  change T.val\changed T A=T.val\changed T B at e
  simpa only [lost ha,lost hb] using e

end AssocFar
