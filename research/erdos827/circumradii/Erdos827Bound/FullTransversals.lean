import Erdos827Bound.Magnitude
/-! Extending a prescribed partial transversal among pairs. -/
open Finset
namespace MagnitudeCounting
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

private theorem ways_empty (s d : ℕ) : ∀k,s+d<k → ways s d k=0 := by
  induction d with
  | zero => intro k hk;exact Nat.choose_eq_zero_of_lt (by omega)
  | succ d ih =>
    rintro (_|k) h
    · omega
    · simp only [ways,ih (k+1) (by omega),ih k (by omega)]

private theorem ways_full (s d : ℕ) : ways s d (s+d)=2^d := by
  induction d with
  | zero => simp [ways]
  | succ d ih =>
    rw [show s+(d+1)=(s+d)+1 by omega,ways,ways_empty s d (s+d+1) (by omega),ih,pow_succ]
    omega

private theorem at_most_full {g : α → κ} {Z : Finset α} (cap : FiberCap g Z) {k : ℕ}
    (labels : (Z.image g).card≤k) : (sel g Z k).card≤2^k := by
  let m := (Z.image g).card
  have lower : m≤Z.card := card_image_le
  have upper : Z.card≤2*m := card_le_mul_card_image _ _ (fun r _ => cap r)
  let s := 2*m-Z.card
  let d := Z.card-m
  have sd : s+d=m := by dsimp [s,d];omega
  rw [sel_card g Z cap]
  change ways s d k≤2^k
  change m≤k at labels
  rcases labels.eq_or_lt with e|l
  · rw [← e,← sd,ways_full]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [ways_empty s d k (by omega)];exact Nat.zero_le _

/-- After prescribing Y in an n-label transversal, at most two choices remain per
unfilled label, even if the given Y does not extend to a transversal. -/
theorem extensions_full {g : α → κ} {X Y : Finset α} {n : ℕ} (labels : (X.image g).card=n)
    (cap : FiberCap g X) : ((sel g X n).filter (Y ⊆ ·)).card ≤ 2^(n-Y.card) := by
  classical
  let F := (sel g X n).filter (Y ⊆ ·)
  by_cases existsF : F.Nonempty
  · obtain ⟨S,hS⟩ := existsF
    obtain ⟨hs,hys⟩ := mem_filter.mp hS
    obtain ⟨hsx,_,hsi⟩ := mem_sel.mp hs
    have hyx := hys.trans hsx
    have hgi : Set.InjOn g (↑Y:Set α) := hsi.mono (Finset.coe_subset.mpr hys)
    let Z := X.filter (fun z => g z∉Y.image g)
    have range : Z.image g ⊆ X.image g \ Y.image g := by
      intro r hr
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
    have lZ := card_le_card range
    rw [card_sdiff_of_subset (image_subset_image hyx),card_image_of_injOn hgi,labels] at lZ
    have sub : F ⊆ (sel g Z (n-Y.card)).image (fun U => Y∪U) := by
      intro V hv
      obtain ⟨hv,hyv⟩ := mem_filter.mp hv
      obtain ⟨hvx,hvN,hvi⟩ := mem_sel.mp hv
      have ss : V\Y ⊆ Z := by
        intro z hz
        obtain ⟨zv,zy⟩ := mem_sdiff.mp hz
        refine mem_filter.mpr ⟨hvx zv,?_⟩
        intro hm
        obtain ⟨y,hy,eg⟩ := mem_image.mp hm
        exact zy (hvi (hyv hy) zv eg ▸ hy)
      exact mem_image.mpr ⟨V\Y,mem_sel.mpr ⟨ss,by rw [card_sdiff_of_subset hyv,hvN],
        hvi.mono (Finset.coe_subset.mpr sdiff_subset)⟩,union_sdiff_of_subset hyv⟩
    exact (card_le_card sub).trans (card_image_le.trans (at_most_full
      (fun r => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (cap r)) lZ))
  · change F.card≤_
    simp [not_nonempty_iff_eq_empty.mp existsF]

theorem full_pair_count {g : α → κ} {X : Finset α} (cap : FiberCap g X) {n : ℕ}
    (size : X.card=2*n) (labels : (X.image g).card=n) : (sel g X n).card=2^n := by
  rw [sel_card g X cap,size,labels,Nat.sub_self,show 2*n-n=n by omega]
  simpa using ways_full 0 n

end MagnitudeCounting
