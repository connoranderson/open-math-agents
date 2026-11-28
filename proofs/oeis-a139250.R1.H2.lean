import OMAReductions.R_oeis_a139250_R1

namespace ToothpickPersistence
open OMA.S_oeis_a139250 Finset

def halves (u : Stick) : Finset Stick :=
  let (x,y) := u.1
  if u.2 then {((x-1,y),true),((x,y),true)}
  else {((x,y-1),false),((x,y),false)}

def incident (p : Pt) : Finset Stick :=
  {(p,true),((p.1-1,p.2),true),(p,false),((p.1,p.2-1),false)}

private lemma wall_iff (s : Finset Stick) (e : Stick) :
    e ∈ walls s ↔ ∃ u ∈ s, e ∈ halves u := Finset.mem_biUnion

private lemma incident_occupied {p : Pt} {e u : Stick}
    (h : e ∈ halves u) (ht : e ∈ incident p) : p ∈ occupied u := by
  rcases p with ⟨x,y⟩
  rcases u with ⟨⟨a,b⟩,d⟩
  rcases e with ⟨⟨c,f⟩,o⟩
  cases d <;> cases o <;> simp_all [halves,incident,occupied,ends,Prod.mk.injEq] <;> omega

private lemma endpoint_has_one {p : Pt} {e f u : Stick} (hp : p ∈ ends u)
    (he : e ∈ halves u) (hei : e ∈ incident p) (hf : f ∈ halves u) (hfi : f ∈ incident p) :
    e=f := by
  rcases p with ⟨x,y⟩
  rcases u with ⟨⟨a,b⟩,d⟩
  cases d <;> simp [ends,halves] at hp he hf
  all_goals rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> try rfl
  all_goals simp [incident,Prod.mk.injEq] at * <;> omega

private lemma unique_incident {p : Pt} {u e f : Stick} {s : Finset Stick}
    (hp : p ∈ ends u) (hex : ∀ v ∈ s.erase u, p ∉ occupied v)
    (he : e ∈ walls s) (hei : e ∈ incident p) (hf : f ∈ walls s) (hfi : f ∈ incident p) :
    e=f := by
  obtain ⟨v,hv,hve⟩ := (wall_iff _ _).mp he
  obtain ⟨w,hw,hwf⟩ := (wall_iff _ _).mp hf
  have hvu : v = u := by
    by_contra hn
    exact hex v (mem_erase.mpr ⟨hn,hv⟩) (incident_occupied hve hei)
  have hwu : w = u := by
    by_contra hn
    exact hex w (mem_erase.mpr ⟨hn,hw⟩) (incident_occupied hwf hfi)
  subst v; subst w
  exact endpoint_has_one hp hve hei hwf hfi

private lemma has_incident {u : Stick} {p : Pt} (h : p ∈ ends u) :
    ∃ e ∈ halves u, e ∈ incident p := by
  rcases u with ⟨⟨x,y⟩,d⟩
  cases d <;> simp [ends] at h
  all_goals rcases h with rfl|rfl <;> simp [halves, incident]

private theorem rim_h {b : Box} {x y : ℤ} (hx : b.x₀ ≤ x ∧ x < b.x₁) (hy : y=b.y₀ ∨ y=b.y₁) :
    ((x,y),true) ∈ rim b := by
  apply mem_union_left
  apply mem_biUnion.mpr
  refine ⟨(x-b.x₀).toNat, mem_range.mpr (by unfold width; omega), ?_⟩
  have h : b.x₀ + ((x-b.x₀).toNat : ℤ) = x := by omega
  simp only [h, mem_insert, mem_singleton, Prod.mk.injEq]
  tauto

private theorem rim_v {b : Box} {x y : ℤ} (hx : x=b.x₀ ∨ x=b.x₁) (hy : b.y₀ ≤ y ∧ y < b.y₁) :
    ((x,y),false) ∈ rim b := by
  apply mem_union_right
  apply mem_biUnion.mpr
  refine ⟨(y-b.y₀).toNat, mem_range.mpr (by unfold height; omega), ?_⟩
  have h : b.y₀ + ((y-b.y₀).toNat : ℤ) = y := by omega
  simp only [h, mem_insert, mem_singleton, Prod.mk.injEq]
  tauto

private theorem inner_h {b : Box} {x y : ℤ} :
    ((x,y),true) ∈ interiorWalls b ↔ b.x₀ ≤ x ∧ x < b.x₁ ∧ b.y₀ < y ∧ y < b.y₁ := by
  simp only [interiorWalls, mem_union, mem_image, mem_product, mem_range, Prod.exists,
    Prod.mk.injEq, reduceCtorEq, and_false, exists_false, and_true, or_false]
  constructor
  · rintro ⟨i,j,⟨hi,hj⟩,h⟩
    simp only [width,height] at hi hj
    omega
  · rintro ⟨hx,hx',hy,hy'⟩
    refine ⟨(x-b.x₀).toNat, (y-b.y₀-1).toNat, ?_, ?_⟩
    · unfold width height
      omega
    · omega

private theorem inner_v {b : Box} {x y : ℤ} :
    ((x,y),false) ∈ interiorWalls b ↔ b.x₀ < x ∧ x < b.x₁ ∧ b.y₀ ≤ y ∧ y < b.y₁ := by
  simp only [interiorWalls, mem_union, mem_image, mem_product, mem_range, Prod.exists,
    Prod.mk.injEq, reduceCtorEq, and_false, exists_false, and_true, false_or]
  constructor
  · rintro ⟨i,j,⟨hi,hj⟩,h⟩
    simp only [width,height] at hi hj
    omega
  · rintro ⟨hx,hx',hy,hy'⟩
    refine ⟨(x-b.x₀-1).toNat, (y-b.y₀).toNat, ?_, ?_⟩
    · unfold width height
      omega
    · omega

private lemma rim_blocks_growth {b : Box} {s : Finset Stick} {u : Stick} {x y : ℤ}
    (hw : b.x₀ < b.x₁) (hh : b.y₀ < b.y₁) (hr : rim b ⊆ walls s)
    (hp : (x,y) ∈ ends u) (hex : ∀ v ∈ s.erase u, (x,y) ∉ occupied v)
    (hx : b.x₀ ≤ x ∧ x ≤ b.x₁) (hy : b.y₀ ≤ y ∧ y ≤ b.y₁)
    (hb : (x=b.x₀ ∨ x=b.x₁) ∨ (y=b.y₀ ∨ y=b.y₁)) : False := by
  have hu := fun {e f : Stick} (he : e ∈ rim b) (hi : e ∈ incident (x,y))
      (hf : f ∈ rim b) (hj : f ∈ incident (x,y)) =>
    unique_incident hp hex (hr he) hi (hr hf) hj
  by_cases hxE : x=b.x₀ ∨ x=b.x₁
  · by_cases hyE : y=b.y₀ ∨ y=b.y₁
    · let a := if x=b.x₁ then x-1 else x
      let c := if y=b.y₁ then y-1 else y
      have ha : b.x₀ ≤ a ∧ a < b.x₁ := by dsimp [a]; split <;> omega
      have hc : b.y₀ ≤ c ∧ c < b.y₁ := by dsimp [c]; split <;> omega
      have h1 : ((a,y),true) ∈ incident (x,y) := by by_cases h : x=b.x₁ <;> simp [a,h,incident]
      have h2 : ((x,c),false) ∈ incident (x,y) := by by_cases h : y=b.y₁ <;> simp [c,h,incident]
      have := hu (rim_h ha hyE) h1 (rim_v hxE hc) h2
      simp at this
    · have := hu (rim_v hxE (show b.y₀ ≤ y ∧ y < b.y₁ by omega)) (by simp [incident])
          (rim_v hxE (show b.y₀ ≤ y-1 ∧ y-1 < b.y₁ by omega)) (by simp [incident])
      simp at this
      omega
  · have hyE : y=b.y₀ ∨ y=b.y₁ := hb.resolve_left hxE
    have := hu (rim_h (show b.x₀ ≤ x ∧ x < b.x₁ by omega) hyE) (by simp [incident])
        (rim_h (show b.x₀ ≤ x-1 ∧ x-1 < b.x₁ by omega) hyE) (by simp [incident])
    simp at this
    omega

private lemma inside_blocks_growth {b : Box} {s : Finset Stick} {u : Stick} {x y : ℤ}
    (hu : u ∈ s) (hp : (x,y) ∈ ends u) (hd : Disjoint (interiorWalls b) (walls s))
    (hx : b.x₀ < x ∧ x < b.x₁) (hy : b.y₀ < y ∧ y < b.y₁) : False := by
  obtain ⟨e,he,hi⟩ := has_incident hp
  apply fun inside => Finset.disjoint_left.mp hd inside ((wall_iff _ _).mpr ⟨u,hu,he⟩)
  simp only [incident,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> first | apply inner_h.mpr; omega | apply inner_v.mpr; omega

private lemma endpoints_bounds {b : Box} {x y : ℤ} {o : Bool} {e : Stick}
    (hi : e ∈ interiorWalls b) (he : e ∈ halves ((x,y),o)) :
    (b.x₀ ≤ x ∧ x ≤ b.x₁) ∧ (b.y₀ ≤ y ∧ y ≤ b.y₁) := by
  cases o <;> simp [halves] at he
  all_goals rcases he with rfl|rfl
  all_goals first | have h := inner_h.mp hi; omega | have h := inner_v.mp hi; omega

private lemma next_preserves {s : Finset Stick} {b : Box}
    (hw : b.x₀ < b.x₁) (hh : b.y₀ < b.y₁) (hr : rim b ⊆ walls s)
    (hd : Disjoint (interiorWalls b) (walls s)) :
    rim b ⊆ walls (next s) ∧ Disjoint (interiorWalls b) (walls (next s)) := by
  constructor
  · intro e he
    obtain ⟨u,hu,he⟩ := (wall_iff _ _).mp (hr he)
    exact (wall_iff _ _).mpr ⟨u, mem_union_left _ hu, he⟩
  · apply disjoint_left.mpr
    intro e hei hew
    obtain ⟨v,hv,hev⟩ := (wall_iff _ _).mp hew
    rcases mem_union.mp hv with hv|hn
    · exact disjoint_left.mp hd hei ((wall_iff _ _).mpr ⟨v,hv,hev⟩)
    · obtain ⟨u,hu,hn⟩ := mem_biUnion.mp hn
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hn
      obtain ⟨hp,hex⟩ := mem_filter.mp hp
      obtain ⟨hx,hy⟩ := endpoints_bounds hei hev
      by_cases hb : (x=b.x₀ ∨ x=b.x₁) ∨ (y=b.y₀ ∨ y=b.y₁)
      · exact rim_blocks_growth hw hh hr hp hex hx hy hb
      · exact inside_blocks_growth hu hp hd (by omega) (by omega)

theorem face_succ {n : ℕ} {b : Box} (h : face n b) : face (n+1) b := by
  obtain ⟨hw,hh,hr,hd⟩ := h
  cases n with
  | zero =>
    have he := hr (rim_h (show b.x₀ ≤ b.x₀ ∧ b.x₀ < b.x₁ from ⟨le_rfl,hw⟩) (Or.inl (rfl : b.y₀=b.y₀)))
    simp [stage,walls] at he
  | succ n =>
    have hs : stage (n+1+1) = next (stage (n+1)) := by rw [stage, if_neg (by omega)]
    obtain ⟨hr',hd'⟩ := next_preserves hw hh hr hd
    exact ⟨hw,hh,hs ▸ hr',hs ▸ hd'⟩

theorem face_persists {n m : ℕ} {b : Box} (hnm : n ≤ m) (h : face n b) : face m b := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact face_succ ih

end ToothpickPersistence



namespace OMA.S_oeis_a139250

open Finset

/-- Every face has a horizontal bottom-left wall and a vertical upper-right wall. -/
def cornerCandidates (w : Finset Stick) : Finset Box :=
  (w.filter (fun e => e.2)).biUnion fun l =>
    (w.filter fun e => !e.2).image fun r => ⟨l.1.1, l.1.2, r.1.1, r.1.2 + 1⟩

def faceOn (w : Finset Stick) (b : Box) : Prop :=
  b.x₀ < b.x₁ ∧ b.y₀ < b.y₁ ∧ rim b ⊆ w ∧ Disjoint (interiorWalls b) w

instance (w : Finset Stick) (b : Box) : Decidable (faceOn w b) := by
  unfold faceOn
  infer_instance

/-- A finite enumeration for the rectangular faces of any finite wall system. -/
def enclosed (w : Finset Stick) : Finset Box := (cornerCandidates w).filter (faceOn w)

theorem mem_enclosed (w : Finset Stick) (b : Box) : b ∈ enclosed w ↔ faceOn w b := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  rcases h with ⟨hx,hy,hr,-⟩
  have hw : 0 < width b := by unfold width; omega
  have hh : 0 < height b := by unfold height; omega
  have hyend : b.y₀ + ((height b - 1 : ℕ) : ℤ) = b.y₁-1 := by unfold height; omega
  have hl : ((b.x₀,b.y₀),true) ∈ w := by
    apply hr
    apply mem_union_left
    apply mem_biUnion.mpr
    exact ⟨0, mem_range.mpr hw, by simp⟩
  have hu : ((b.x₁,b.y₁-1),false) ∈ w := by
    apply hr
    apply mem_union_right
    apply mem_biUnion.mpr
    exact ⟨height b - 1, mem_range.mpr (by omega), by simp [hyend]⟩
  apply mem_biUnion.mpr
  refine ⟨((b.x₀,b.y₀),true), mem_filter.mpr ⟨hl, rfl⟩, mem_image.mpr ?_⟩
  exact ⟨((b.x₁,b.y₁-1),false), mem_filter.mpr ⟨hu, rfl⟩, by simp⟩

theorem stage_face_iff (n : ℕ) (b : Box) : face n b ↔ b ∈ enclosed (walls (stage n)) :=
  (mem_enclosed _ _).symm

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem four_faces : enclosed (walls (stage 4)) = central 1 := by decide +kernel

theorem stage_four_decomposition :
    ∃ groups : Finset (Finset Box), CrossDecomposition 2 groups ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ 2-1 →
        (groups.filter fun g => g.card = 4*(2-m)).card = 4^(m-1)) ∧
      groups.card = (4^(2-1)-1)/3 := by
  refine ⟨{central 1}, ⟨by simp, ?_, ?_, ?_⟩, ?_, by decide⟩
  · intro b
    rw [show (2:ℕ)^2 = 4 by decide, stage_face_iff, four_faces]
    simp
  · simp
  · intro g hg
    rw [mem_singleton] at hg
    subst g
    exact ⟨1, by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩
  · intro m hm hm'
    have he : m=1 := by omega
    subst m
    decide

end OMA.S_oeis_a139250


namespace OMA.S_oeis_a139250
open Finset

private theorem bottom_edges {w : Finset Stick} {b : Box} (h : faceOn w b) :
    ((b.x₀,b.y₀),true) ∈ w ∧ ((b.x₀,b.y₀),false) ∈ w ∧
    ((b.x₁,b.y₀),false) ∈ w ∧ ((b.x₀,b.y₁),true) ∈ w := by
  rcases h with ⟨hx,hy,hr,-⟩
  have hw : 0 < width b := by unfold width; omega
  have hh : 0 < height b := by unfold height; omega
  have hz₁ : ∀ u ∈ ({((b.x₀,b.y₀),true),((b.x₀,b.y₁),true)} : Finset Stick), u ∈ w := by
    intro u hu
    exact hr (mem_union_left _ (mem_biUnion.mpr ⟨0, mem_range.mpr hw, by simpa using hu⟩))
  have hz₂ : ∀ u ∈ ({((b.x₀,b.y₀),false),((b.x₁,b.y₀),false)} : Finset Stick), u ∈ w := by
    intro u hu
    exact hr (mem_union_right _ (mem_biUnion.mpr ⟨0, mem_range.mpr hh, by simpa using hu⟩))
  exact ⟨hz₁ _ (by simp), hz₂ _ (by simp), hz₂ _ (by simp), hz₁ _ (by simp)⟩

private theorem corner_endpoint_le {w : Finset Stick} {b c : Box} (hb : faceOn w b) (hc : faceOn w c)
    (hx : b.x₀ = c.x₀) (hy : b.y₀ = c.y₀) : b.x₁ ≤ c.x₁ ∧ b.y₁ ≤ c.y₁ := by
  obtain ⟨_,_,hr,ht⟩ := bottom_edges hc
  have bx := hb.1
  have by' := hb.2.1
  have cx := hc.1
  have cy := hc.2.1
  have hclear := Finset.disjoint_left.mp hb.2.2.2
  constructor
  · by_contra! hz
    apply hclear (a := ((c.x₁,c.y₀),false)) ?_ hr
    apply mem_union_right
    apply mem_image.mpr
    refine ⟨((c.x₁-b.x₀-1).toNat,0), mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, ?_⟩
    · unfold width; omega
    · unfold height; omega
    · dsimp; congr 2 <;> omega
  · by_contra! hz
    apply hclear (a := ((c.x₀,c.y₁),true)) ?_ ht
    apply mem_union_left
    apply mem_image.mpr
    refine ⟨(0,(c.y₁-b.y₀-1).toNat), mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, ?_⟩
    · unfold width; omega
    · unfold height; omega
    · dsimp; congr 2 <;> omega

/-- In any finite wall system, the bottom-left corner uniquely determines a rectangular face. -/
theorem faceOn_same_corner {w : Finset Stick} {b c : Box} (hb : faceOn w b) (hc : faceOn w c)
    (hx : b.x₀=c.x₀) (hy : b.y₀=c.y₀) : b=c := by
  obtain ⟨h₁,h₂⟩ := corner_endpoint_le hb hc hx hy
  obtain ⟨h₃,h₄⟩ := corner_endpoint_le hc hb hx.symm hy.symm
  have hxe := le_antisymm h₁ h₃
  have hye := le_antisymm h₂ h₄
  cases b; cases c; simp_all

def starts (w : Finset Stick) : Finset Pt :=
  (w.filter fun l => l.2 = true ∧ (l.1,false) ∈ w ∧
    ∃ r ∈ w, r.2 = false ∧ l.1.2 = r.1.2 ∧ l.1.1 < r.1.1).image Prod.fst

theorem complete_faces {w : Finset Stick} {S : Finset Box}
    (hgood : ∀ b ∈ S, faceOn w b)
    (hcover : starts w ⊆ S.image (fun b => (b.x₀,b.y₀))) : enclosed w = S := by
  ext b
  rw [mem_enclosed]
  refine ⟨fun hb => ?_, fun h => hgood b h⟩
  have ⟨hl,hv,hr,_⟩ := bottom_edges hb
  have hp : (b.x₀,b.y₀) ∈ starts w := mem_image.mpr ⟨((b.x₀,b.y₀),true),
    mem_filter.mpr ⟨hl,rfl,hv,((b.x₁,b.y₀),false),hr,rfl,rfl,hb.1⟩, rfl⟩
  obtain ⟨c,hc,hcorn⟩ := mem_image.mp (hcover hp)
  obtain ⟨hx,hy⟩ := Prod.mk.inj hcorn
  exact (faceOn_same_corner (hgood c hc) hb hx hy) ▸ hc

end OMA.S_oeis_a139250


namespace OMA.S_oeis_a139250
open Finset

private def quadrant (x y : Bool) : Finset Box :=
  ((range 1).biUnion hiddenLayer).image (place false x y (if x then -1 else 1, if y then 3 else -3))

private def groups8 : Finset (Finset Box) :=
  {central 2, quadrant false false, quadrant false true, quadrant true false, quadrant true true}

private def walls8 : Finset Stick := {((-4,-4),true),
    ((-4,4),true),
    ((-3,-4),false),
    ((-3,-4),true),
    ((-3,-3),false),
    ((-3,-3),true),
    ((-3,-2),false),
    ((-3,-1),false),
    ((-3,-1),true),
    ((-3,0),false),
    ((-3,1),false),
    ((-3,1),true),
    ((-3,2),false),
    ((-3,3),false),
    ((-3,3),true),
    ((-3,4),true),
    ((-2,-4),true),
    ((-2,-3),false),
    ((-2,-3),true),
    ((-2,-2),false),
    ((-2,-2),true),
    ((-2,-1),true),
    ((-2,1),false),
    ((-2,1),true),
    ((-2,2),false),
    ((-2,2),true),
    ((-2,3),true),
    ((-2,4),true),
    ((-1,-4),false),
    ((-1,-4),true),
    ((-1,-3),false),
    ((-1,-2),false),
    ((-1,-2),true),
    ((-1,-1),false),
    ((-1,-1),true),
    ((-1,0),false),
    ((-1,1),false),
    ((-1,1),true),
    ((-1,2),false),
    ((-1,2),true),
    ((-1,3),false),
    ((-1,4),true),
    ((0,-4),true),
    ((0,-2),true),
    ((0,-1),false),
    ((0,-1),true),
    ((0,0),false),
    ((0,1),true),
    ((0,2),true),
    ((0,4),true),
    ((1,-4),false),
    ((1,-4),true),
    ((1,-3),false),
    ((1,-3),true),
    ((1,-2),false),
    ((1,-2),true),
    ((1,-1),false),
    ((1,-1),true),
    ((1,0),false),
    ((1,1),false),
    ((1,1),true),
    ((1,2),false),
    ((1,2),true),
    ((1,3),false),
    ((1,3),true),
    ((1,4),true),
    ((2,-4),true),
    ((2,-3),false),
    ((2,-3),true),
    ((2,-2),false),
    ((2,-1),true),
    ((2,1),false),
    ((2,1),true),
    ((2,2),false),
    ((2,3),true),
    ((2,4),true),
    ((3,-4),false),
    ((3,-4),true),
    ((3,-3),false),
    ((3,-2),false),
    ((3,-1),false),
    ((3,0),false),
    ((3,1),false),
    ((3,2),false),
    ((3,3),false),
    ((3,4),true)}

set_option maxRecDepth 100000 in
private theorem walls8_eq : walls (stage 8) = walls8 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem eight_faces : enclosed (walls (stage 8)) = groups8.biUnion id := by
  rw [walls8_eq]
  apply complete_faces
  · decide +kernel
  · decide +kernel

private theorem quad_spec (x y : Bool) : IsHidden 1 (quadrant x y) :=
  ⟨false,x,y,_,rfl⟩

set_option maxRecDepth 50000 in
theorem eight_decomposition :
    ∃ groups : Finset (Finset Box), CrossDecomposition 3 groups ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ 3-1 →
        (groups.filter fun g => g.card = 4*(3-m)).card = 4^(m-1)) ∧
      groups.card = (4^(3-1)-1)/3 := by
  refine ⟨groups8, ⟨by decide, ?_, ?_, ?_⟩, ?_, by decide⟩
  · intro b
    rw [show (2:ℕ)^3=8 by decide, stage_face_iff, eight_faces]
    exact mem_biUnion
  · decide +kernel
  · intro g hg
    simp only [groups8, mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩
    all_goals exact ⟨1, by decide, by decide, Or.inr (quad_spec _ _)⟩
  · intro m h1 h2
    interval_cases m <;> decide

end OMA.S_oeis_a139250

theorem OMA.solution : OMA.R_oeis_a139250_R1.H2 := by
  exact fun _ _ h => ToothpickPersistence.face_succ h
