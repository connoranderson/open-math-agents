import Erdos827Bound.Magnitude

/-! Double-counting the seven-point transversals of a labeling with fibers of size at most two. -/
open Finset
namespace MagnitudeCounting
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

private theorem pairCut : ∀ u v : Fin 9, v.val≤u.val → u.val≤2*v.val →
    ways (2*v.val-u.val) (u.val-v.val) 2 ≤ 4*v.val.choose 2 := by decide +kernel

private theorem thirteenTest : ∀ m : Fin 14, 7 ≤ m.val →
    14 * min 28 (4*(m.val-5).choose 2) < ways (2*m.val-13) (13-m.val) 7 := by decide +kernel

/-- After fixing five labels, extensions are an unordered pair. There are at most
28 such pairs in the eight remaining points and at most four over each pair of unused labels. -/
theorem extension_bound {g : α → κ} {X Y : Finset α} (hX : X.card=13)
    (hY : Y.card=5) (cap : FiberCap g X) :
    ((sel g X 7).filter (Y⊆·)).card ≤ min 28 (4*((X.image g).card-5).choose 2) := by
  classical
  let F := (sel g X 7).filter (Y⊆·)
  by_cases exist : F.Nonempty
  · obtain ⟨S,hS⟩ := exist
    obtain ⟨hs,hys⟩ := mem_filter.mp hS
    obtain ⟨hsx,hs7,hsi⟩ := mem_sel.mp hs
    have hyx := hys.trans hsx
    have hgi : Set.InjOn g (↑Y : Set α) := hsi.mono (Finset.coe_subset.mpr hys)
    let Z := X.filter (fun z => g z∉Y.image g)
    have zsub : Z⊆X\Y := by
      intro z hz
      obtain ⟨zx,n⟩ := mem_filter.mp hz
      exact mem_sdiff.mpr ⟨zx,fun hy => n (mem_image_of_mem g hy)⟩
    have z8 : Z.card≤8 := by
      have h := card_le_card zsub
      rwa [card_sdiff_of_subset hyx,hX,hY] at h
    have range : Z.image g ⊆ X.image g \ Y.image g := by
      intro b hb
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
    have labels : (Z.image g).card ≤ (X.image g).card-5 := by
      have h := card_le_card range
      rwa [card_sdiff_of_subset (image_subset_image hyx),card_image_of_injOn hgi,hY] at h
    have sub : F ⊆ (sel g Z 2).image (fun U => Y∪U) := by
      intro V hv
      obtain ⟨hv,hyv⟩ := mem_filter.mp hv
      obtain ⟨hvx,hv7,hvi⟩ := mem_sel.mp hv
      have ss : V\Y ⊆ Z := by
        intro z hz
        obtain ⟨zv,zy⟩ := mem_sdiff.mp hz
        refine mem_filter.mpr ⟨hvx zv,?_⟩
        intro hm
        obtain ⟨y,hy,eg⟩ := mem_image.mp hm
        exact zy (hvi (hyv hy) zv eg ▸ hy)
      exact mem_image.mpr ⟨V\Y,mem_sel.mpr ⟨ss,by rw [card_sdiff_of_subset hyv,hv7,hY],
        hvi.mono (Finset.coe_subset.mpr sdiff_subset)⟩,union_sdiff_of_subset hyv⟩
    have bound := (card_le_card sub).trans card_image_le
    refine bound.trans (le_min ?_ ?_)
    · exact (card_le_card (show sel g Z 2 ⊆ Z.powersetCard 2 from filter_subset _ _)).trans
        (by rw [card_powersetCard];exact Nat.choose_le_choose 2 z8)
    · have zcap : FiberCap g Z := fun v =>
        (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (cap v)
      have lo := card_image_le (s:=Z) (f:=g)
      have hi := card_le_mul_card_image Z 2 (fun c _ => zcap c)
      rw [sel_card g Z zcap]
      exact (pairCut ⟨Z.card,by omega⟩ ⟨(Z.image g).card,by omega⟩ lo hi).trans
        (Nat.mul_le_mul_left 4 (Nat.choose_le_choose 2 labels))
  · change F.card≤_
    simp [not_nonempty_iff_eq_empty.mp exist]

/-- Among thirteen points with labels of multiplicity at most two, if every
injectively labeled seven-set contains a good five-set, there are at least fifteen good five-sets. -/
theorem thirteen_fifteen {g : α → κ} {X : Finset α} (hX : X.card=13)
    (cap : FiberCap g X) (G : Finset (Finset α)) (hg : ∀Y∈G,Y.card=5)
    (cover : ∀S∈sel g X 7,∃Y∈G,Y⊆S) : 15≤G.card := by
  classical
  let m := (X.image g).card
  let b := min 28 (4*(m-5).choose 2)
  have inc : (sel g X 7).card*1 ≤ G.card*b := by
    refine card_mul_le_card_mul (fun (S Y : Finset α) => Y⊆S) ?_ ?_
    · intro S hs
      obtain ⟨Y,hy,hys⟩ := cover S hs
      exact card_pos.mpr ⟨Y,mem_filter.mpr ⟨hy,hys⟩⟩
    · intro Y hy
      exact extension_bound hX (hg _ hy) cap
  have lo := card_le_mul_card_image X 2 (fun c _ => cap c)
  have hi := card_image_le (s:=X) (f:=g)
  change X.card≤2*m at lo
  change m≤X.card at hi
  have H := thirteenTest ⟨m,by omega⟩ (show 7 ≤ m by omega)
  rw [sel_card g X cap,hX] at inc
  change ways (2*m-13) (13-m) 7 * 1 ≤ G.card*b at inc
  change 14*b < ways (2*m-13) (13-m) 7 at H
  by_contra! small
  have hb := Nat.mul_le_mul_right b (by omega : G.card≤14)
  omega

end MagnitudeCounting
