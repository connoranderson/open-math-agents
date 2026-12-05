import Mathlib

/-! Count subsets on which a label map is injective when every fiber has size at most two. -/
open Finset
namespace MagnitudeCounting
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

noncomputable def sel (g : α → κ) (X : Finset α) (k : ℕ) : Finset (Finset α) := by
  classical
  exact (X.powersetCard k).filter fun (T : Finset α) => Set.InjOn g (↑T : Set α)

omit [DecidableEq α] in
theorem mem_sel {g : α → κ} {X T : Finset α} {k : ℕ} :
    T∈sel g X k ↔ T⊆X ∧ T.card=k ∧ Set.InjOn g (↑T : Set α) := by
  classical
  simp only [sel,mem_filter,mem_powersetCard,and_assoc]

private theorem add_one (g : α → κ) {X : Finset α} {x : α} (hx : x∉X) (k : ℕ) :
    (sel g (insert x X) (k+1)).card = (sel g X (k+1)).card +
      (sel g (X.filter (fun z => g z≠g x)) k).card := by
  classical
  let B := X.filter (fun z => g z≠g x)
  have eq : sel g (insert x X) (k+1) = sel g X (k+1) ∪ (sel g B k).image (insert x) := by
    ext T
    constructor
    · intro ht
      obtain ⟨hi,hc,hj⟩ := mem_sel.mp ht
      by_cases xm : x∈T
      · have hsub : T.erase x ⊆ B := by
          intro z hz
          obtain ⟨ne,zt⟩ := mem_erase.mp hz
          refine mem_filter.mpr ⟨(mem_insert.mp (hi zt)).resolve_left ne,?_⟩
          exact fun eg => ne (hj zt xm eg)
        apply mem_union_right _
        exact mem_image.mpr ⟨T.erase x,mem_sel.mpr ⟨hsub,by rw [card_erase_of_mem xm,hc]; omega,
          hj.mono (Finset.coe_subset.mpr (erase_subset ..))⟩,insert_erase xm⟩
      · exact mem_union_left _ (mem_sel.mpr ⟨fun z hz => (mem_insert.mp (hi hz)).resolve_left
            (fun e => xm (e ▸ hz)),hc,hj⟩)
    · intro ht
      rcases mem_union.mp ht with ht|ht
      · obtain ⟨h,hc,hi⟩ := mem_sel.mp ht
        exact mem_sel.mpr ⟨h.trans (subset_insert ..),hc,hi⟩
      · obtain ⟨U,hu,rfl⟩ := mem_image.mp ht
        obtain ⟨h,hc,hi⟩ := mem_sel.mp hu
        have hux := h.trans (filter_subset ..)
        have xnu : x∉U := fun hm => hx (hux hm)
        refine mem_sel.mpr ⟨insert_subset_insert _ hux,by rw [card_insert_of_notMem xnu,hc],?_⟩
        rw [coe_insert,Set.injOn_insert xnu]
        exact ⟨hi,fun ⟨z,hz,eg⟩ => (mem_filter.mp (h hz)).2 eg⟩
  have hd : Disjoint (sel g X (k+1)) ((sel g B k).image (insert x)) := by
    refine disjoint_left.mpr fun T ht ht' => ?_
    obtain ⟨U,_,rfl⟩ := mem_image.mp ht'
    exact hx ((mem_sel.mp ht).1 (mem_insert_self ..))
  have hinj : Set.InjOn (insert x) (↑(sel g B k) : Set (Finset α)) := by
    intro T ht U hu he
    have xt : x∉T := fun h => hx ((mem_filter.mp ((mem_sel.mp ht).1 h)).1)
    have xu : x∉U := fun h => hx ((mem_filter.mp ((mem_sel.mp hu).1 h)).1)
    simpa [erase_insert xt,erase_insert xu] using congrArg (fun S : Finset α => S.erase x) he
  rw [eq,card_union_of_disjoint hd,card_image_of_injOn hinj]

/-- Ways to select k labels using any of s singletons and d disjoint pairs. -/
def ways (s : ℕ) : ℕ → ℕ → ℕ
  | 0,k => s.choose k
  | _+1,0 => 1
  | d+1,k+1 => ways s d (k+1) + 2*ways s d k

abbrev FiberCap (g : α → κ) (X : Finset α) := ∀ v, ((X.filter (fun z => g z=v))).card≤2

/-- The cardinal of the injectively labeled selections depends only on the numbers of
singletons and pairs. -/
theorem sel_card (g : α → κ) (X : Finset α) (cap : FiberCap g X) (k : ℕ) :
    (sel g X k).card = ways (2*(X.image g).card-X.card) (X.card-(X.image g).card) k := by
  classical
  let m := (X.image g).card
  have upper : X.card≤2*m := card_le_mul_card_image _ _ (fun c _ => cap c)
  have lower : m≤X.card := card_image_le
  generalize hd : X.card-(X.image g).card = d
  induction d generalizing X k with
  | zero =>
    have eq : (X.image g).card=X.card := by dsimp [m] at lower;omega
    have hi : Set.InjOn g (↑X : Set α) := card_image_iff.mp eq
    have h : sel g X k = X.powersetCard k := by
      ext T
      refine ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,?_⟩⟩
      exact hi.mono (Finset.coe_subset.mpr (mem_powersetCard.mp h).1)
    rw [h,card_powersetCard,eq,ways,show 2*X.card-X.card=X.card by omega]
  | succ d ih =>
    have hf : ¬Set.InjOn g (↑X : Set α) := by
      intro h
      have e := card_image_of_injOn h
      omega
    simp only [Set.InjOn] at hf
    push Not at hf
    obtain ⟨x,hx,y,hy,eg,ne⟩ := hf
    change x∈X at hx
    change y∈X at hy
    let Z := (X.erase x).erase y
    have subZ : Z⊆X := (erase_subset ..).trans (erase_subset ..)
    have yZ : y∉Z := notMem_erase y _
    have xE : x∉insert y Z := by simp [Z,ne]
    have ee : insert x (insert y Z)=X := by
      rw [show insert y Z=X.erase x from insert_erase (mem_erase.mpr ⟨ne.symm,hy⟩),insert_erase hx]
    have un (z : α) (hz : z∈Z) : g z≠g x := by
      intro ez
      have zx := (mem_erase.mp (mem_erase.mp hz).2).1
      have zy := (mem_erase.mp hz).1
      have incl : ({z,x,y} : Finset α) ⊆ X.filter (fun a => g a=g x) := by
        intro a ha
        simp only [mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl|rfl
        · exact mem_filter.mpr ⟨subZ hz,ez⟩
        · exact mem_filter.mpr ⟨hx,rfl⟩
        · exact mem_filter.mpr ⟨hy,eg.symm⟩
      have lim := (card_le_card incl).trans (cap (g x))
      simp [zx,zy,ne] at lim
    have zcap : FiberCap g Z := fun v => (card_le_card (filter_subset_filter _ subZ)).trans (cap v)
    have cz : Z.card+2 = X.card := by
      rw [← ee,card_insert_of_notMem xE,card_insert_of_notMem yZ]
    have outside : g x∉Z.image g := by
      rintro hh
      obtain ⟨z,hz,eq⟩ := mem_image.mp hh
      exact un z hz eq
    have cm : (Z.image g).card+1=(X.image g).card := by
      rw [← ee,image_insert,image_insert,← eg,insert_idem,card_insert_of_notMem outside]
    have f1 : (insert y Z).filter (fun z => g z≠g x)=Z := by
      ext z
      simp only [mem_filter,mem_insert]
      exact ⟨fun h => h.1.resolve_left (fun ey => h.2 (ey ▸ eg.symm)),fun h => ⟨Or.inr h,un z h⟩⟩
    have f2 : Z.filter (fun z => g z≠g y)=Z := filter_true_of_mem (fun a ha => eg ▸ un a ha)
    have h0 : X.card-(X.image g).card = d+1 := hd
    have zd : Z.card-(Z.image g).card=d := by omega
    have zs : 2*(Z.image g).card-Z.card=2*(X.image g).card-X.card := by omega
    cases k with
    | zero =>
      have hz : sel g X 0={∅} := by
        ext T
        simp [sel]
        rintro rfl
        simp
      rw [hz,card_singleton,ways]
    | succ k =>
      have h1 := add_one g xE k
      have h2 := add_one g yZ k
      rw [ee,f1,h2,f2] at h1
      have get (j : ℕ) : (sel g Z j).card = ways (2*(X.image g).card-X.card) d j := by
        rw [← zs]
        apply ih Z zcap j
        all_goals first | exact card_le_mul_card_image _ _ (fun c _ => zcap c) | exact card_image_le | exact zd
      rw [h1,get,get,ways];omega

end MagnitudeCounting
