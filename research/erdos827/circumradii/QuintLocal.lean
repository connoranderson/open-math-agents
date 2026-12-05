import LocalCandidates
import LinkPatterns
open Finset Classical
namespace LinkWedges.Quint
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
def A : Finset (Fin 5) := {0,1,2}
def B : Finset (Fin 5) := {0,3,4}
def C : Finset (Fin 5) := {0,1,3}
def D : Finset (Fin 5) := {0,2,4}
def E : Finset (Fin 5) := {0,1,4}
def F : Finset (Fin 5) := {0,2,3}
private theorem bareRoot_eq : bareRoot (univ : Finset (Fin 5)) 0 = {(C,{A,B}),(D,{A,B}),(E,{A,B}),(F,{A,B}),(A,{C,D}),(B,{C,D}),(E,{C,D}),(F,{C,D}),(A,{E,F}),(B,{E,F}),(C,{E,F}),(D,{E,F})} := by
  decide +kernel

private theorem sumRoot (g : Flag (Fin 5) → ℕ) :
    (∑ w ∈ bareRoot (univ : Finset (Fin 5)) 0, g w) =
    g (C,{A,B}) + g (D,{A,B}) + g (E,{A,B}) + g (F,{A,B}) + g (A,{C,D}) + g (B,{C,D}) + g (E,{C,D}) + g (F,{C,D}) + g (A,{E,F}) + g (B,{E,F}) + g (C,{E,F}) + g (D,{E,F}) := by
  rw [bareRoot_eq]
  simp +decide [Finset.sum_insert, add_assoc]

private theorem baseImage : (bareRoot (univ : Finset (Fin 5)) 0).image Prod.snd = {{A,B},{C,D},{E,F}} := by
  rw [bareRoot_eq]
  decide

private theorem sumMatch (g : Finset (Finset (Fin 5)) → ℕ) :
    (∑ p ∈ ({{A,B},{C,D},{E,F}} : Finset (Finset (Finset (Fin 5)))), g p) = g {A,B} + g {C,D} + g {E,F} := by
  simp +decide [Finset.sum_insert,add_assoc]

private theorem indicator_fibers {ι ρ : Type*} [DecidableEq ρ] (s : Finset ι) (t : Finset ρ)
    (f : ι → ρ) (h : s.image f ⊆ t) :
    (s.image f).card = ∑ p ∈ t, min 1 ((s.filter (fun w => f w=p)).card) := by
  classical
  have he : t.filter (· ∈ s.image f) = s.image f := by
    ext x
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun hx => h hx
  calc
    _ = (t.filter (· ∈ s.image f)).card := congrArg card he.symm
    _ = _ := by
      rw [card_filter]
      refine sum_congr rfl ?_
      intro p hp
      by_cases hi : p∈s.image f
      · obtain ⟨w,hw,hfw⟩ := mem_image.mp hi
        have hz := card_pos.mpr (show (s.filter (fun w => f w=p)).Nonempty from ⟨w,mem_filter.mpr ⟨hw,hfw⟩⟩)
        simp [hi,min_eq_left (show 1≤_ from hz)]
      · have he : s.filter (fun w => f w=p)=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro w hw
          obtain ⟨hw,hfw⟩ := mem_filter.mp hw
          exact hi (mem_image.mpr ⟨w,hw,hfw⟩)
        simp [hi,he]

private theorem add_matches {κ : Type*} [DecidableEq κ] (a b x y z w : κ) :
    (if a=x ∧ b=x then 1 else 0) + (if a=y ∧ b=y then 1 else 0) +
    (if a=z ∧ b=z then 1 else 0) + (if a=w ∧ b=w then 1 else 0) =
    bridgeCount a b x y z w := by
  by_cases h : a=b
  · subst b
    simp [bridgeCount, LinkWedges.hit]
  · have h1 (r : κ) : ¬(a=r ∧ b=r) := fun v => h (v.1.trans v.2.symm)
    simp [h1,bridgeCount,h]

private theorem fiber0 {κ : Type*} [DecidableEq κ] (c : Finset (Fin 5) → κ) :
    ((rooted c univ 0).filter (fun w => w.2 = {A,B})).card =
      bridgeCount (c A) (c B) (c C) (c D) (c E) (c F) := by
  classical
  rw [rooted_filter, filter_filter, card_filter, sumRoot]
  simp +decide only [FlagMono, Prod.snd, Prod.fst, forall_mem_insert, mem_singleton, forall_eq,
    and_true, and_false, if_false, add_zero, zero_add, add_matches]
private theorem fiber1 {κ : Type*} [DecidableEq κ] (c : Finset (Fin 5) → κ) :
    ((rooted c univ 0).filter (fun w => w.2 = {C,D})).card =
      bridgeCount (c C) (c D) (c A) (c B) (c E) (c F) := by
  classical
  rw [rooted_filter, filter_filter, card_filter, sumRoot]
  simp +decide only [FlagMono, Prod.snd, Prod.fst, forall_mem_insert, mem_singleton, forall_eq,
    and_true, and_false, if_false, add_zero, zero_add, add_matches]
private theorem fiber2 {κ : Type*} [DecidableEq κ] (c : Finset (Fin 5) → κ) :
    ((rooted c univ 0).filter (fun w => w.2 = {E,F})).card =
      bridgeCount (c E) (c F) (c A) (c B) (c C) (c D) := by
  classical
  rw [rooted_filter, filter_filter, card_filter, sumRoot]
  simp +decide only [FlagMono, Prod.snd, Prod.fst, forall_mem_insert, mem_singleton, forall_eq,
    and_true, and_false, if_false, add_zero, zero_add, add_matches]
theorem rooted_fin {κ : Type*} [DecidableEq κ] (c : Finset (Fin 5) → κ)
    (cap : ChordCapColors (c A) (c B) (c C) (c D) (c E) (c F)) :
    (rooted c univ 0).card ≤ ((rooted c univ 0).image Prod.snd).card +
      2*(if CyclicColors (c A) (c B) (c C) (c D) (c E) (c F) then 1 else 0) := by
  classical
  let s := rooted c univ 0
  let t := (bareRoot (univ : Finset (Fin 5)) 0).image Prod.snd
  have h : s.image Prod.snd ⊆ t := by
    apply image_mono
    show rooted c univ 0 ⊆ bareRoot univ 0
    rw [rooted_filter]
    exact filter_subset _ _
  have hsize := card_eq_sum_card_fiberwise (f:=Prod.snd) (s:=s) (t:=t)
    (fun w hw => h (mem_image_of_mem _ hw))
  have himage := indicator_fibers s t Prod.snd h
  dsimp only [s,t] at hsize himage
  rw [baseImage] at hsize himage
  rw [sumMatch] at hsize himage
  rw [fiber0,fiber1,fiber2] at hsize himage
  rw [hsize,himage]
  simpa [linkCenters,linkCovered,add_assoc] using link_centers_le _ _ _ _ _ _ cap

end LinkWedges.Quint
