import WedgeRooted
import WedgeTransport
import LinkPatterns

open Finset Classical
set_option linter.unusedSectionVars false
namespace LinkWedges
variable {α β κ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq κ]

theorem rooted_map (c : Finset β → κ) (e : α ↪ β) (Y : Finset α) (a : α) :
    rooted c (Y.map e) (e a) = (rooted (fun s => c (s.map e)) Y a).map
      ((liftEmb e).prodMap (liftEmb (liftEmb e))) := by
  classical
  unfold rooted
  rw [flags_map,filter_map]
  apply Finset.map_inj.mpr
  apply filter_congr
  rintro ⟨T,p⟩ _
  change ((support (p.map (liftEmb e))).card=5 ∧ e a∈T.map e ∧
    ∀ U∈p.map (liftEmb e),e a∈U) ↔ _
  simp

theorem rooted_image_map (c : Finset β → κ) (e : α ↪ β) (Y : Finset α) (a : α) :
    ((rooted c (Y.map e) (e a)).image Prod.snd).card =
      ((rooted (fun s => c (s.map e)) Y a).image Prod.snd).card := by
  classical
  rw [rooted_map]
  let R := rooted (fun s => c (s.map e)) Y a
  have he : ((R.map ((liftEmb e).prodMap (liftEmb (liftEmb e)))).image Prod.snd) =
      (R.image Prod.snd).map (liftEmb (liftEmb e)) := by
    rw [map_eq_image,map_eq_image,image_image,image_image]
    rfl
  rw [he,card_map]

private theorem cap_pull (c : Finset β → κ) (e : α ↪ β) (Y : Finset α)
    (cap : ∀ P ⊆ Y.map e, P.card=2 → ∀ r, (((Y.map e) \ P).filter (fun z => c (insert z P)=r)).card ≤ 2)
    {P : Finset α} (hp : P ⊆ Y) (h2 : P.card=2) (r : κ) :
    ((Y \ P).filter (fun z => c ((insert z P).map e)=r)).card ≤ 2 := by
  classical
  have h := cap (P.map e) (map_subset_map.mpr hp) (by simpa using h2) r
  refine le_trans ?_ h
  rw [← card_map (f:=e)]
  apply card_le_card
  intro v hv
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hv
  obtain ⟨hy,hr⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_map.mpr ⟨z,(mem_sdiff.mp hy).1,rfl⟩,
    fun h => (mem_sdiff.mp hy).2 (by simpa only [Finset.mem_map'] using h)⟩,by simpa using hr⟩

private theorem finite_star {c : Finset (Fin 5) → κ}
    (cap : ∀ P ⊆ univ, P.card=2 → ∀ r, (((univ : Finset (Fin 5)) \ P).filter (fun z => c (insert z P)=r)).card ≤ 2)
    (i x y z : Fin 5) (h1 : ({0,i} : Finset (Fin 5)).card=2)
    (h2 : ({x,y,z} : Finset (Fin 5)).card=3)
    (h3 : Disjoint ({x,y,z} : Finset (Fin 5)) {0,i}) :
    ¬(c (insert x {0,i})=c (insert y {0,i}) ∧ c (insert x {0,i})=c (insert z {0,i})) := by
  classical
  rintro ⟨hxy,hxz⟩
  have hc := cap {0,i} (subset_univ _) h1 (c (insert x {0,i}))
  have sub : ({x,y,z} : Finset (Fin 5)) ⊆ ((univ : Finset (Fin 5)) \ {0,i}).filter
      (fun t => c (insert t {0,i})=c (insert x {0,i})) := by
    intro t ht
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp h3 ht⟩,?_⟩
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> first | rfl | exact hxy.symm | exact hxz.symm
  have hh := card_le_card sub
  omega

private theorem colours_cap {c : Finset (Fin 5) → κ}
    (cap : ∀ P ⊆ univ, P.card=2 → ∀ r, (((univ : Finset (Fin 5)) \ P).filter (fun z => c (insert z P)=r)).card ≤ 2) :
    ChordCapColors (c {0,1,2}) (c {0,3,4}) (c {0,1,3}) (c {0,2,4}) (c {0,1,4}) (c {0,2,3}) := by
  refine ⟨?_,?_,?_,?_⟩
  · have h := finite_star cap 1 2 3 4 (by decide) (by decide) (by decide)
    rwa [show (insert 2 {0,1} : Finset (Fin 5)) = {0,1,2} from by decide,
      show (insert 3 {0,1} : Finset (Fin 5)) = {0,1,3} from by decide,
      show (insert 4 {0,1} : Finset (Fin 5)) = {0,1,4} from by decide] at h
  · have h := finite_star cap 2 1 4 3 (by decide) (by decide) (by decide)
    rwa [show (insert 1 {0,2} : Finset (Fin 5)) = {0,1,2} from by decide,
      show (insert 4 {0,2} : Finset (Fin 5)) = {0,2,4} from by decide,
      show (insert 3 {0,2} : Finset (Fin 5)) = {0,2,3} from by decide] at h
  · have h := finite_star cap 3 4 1 2 (by decide) (by decide) (by decide)
    rwa [show (insert 4 {0,3} : Finset (Fin 5)) = {0,3,4} from by decide,
      show (insert 1 {0,3} : Finset (Fin 5)) = {0,1,3} from by decide,
      show (insert 2 {0,3} : Finset (Fin 5)) = {0,2,3} from by decide] at h
  · have h := finite_star cap 4 3 2 1 (by decide) (by decide) (by decide)
    rwa [show (insert 3 {0,4} : Finset (Fin 5)) = {0,3,4} from by decide,
      show (insert 2 {0,4} : Finset (Fin 5)) = {0,2,4} from by decide,
      show (insert 1 {0,4} : Finset (Fin 5)) = {0,1,4} from by decide] at h

private theorem cycle_map (c : Finset α → κ) (e : Fin 5 ↪ α)
    (cy : CyclicColors (c (({0,1,2} : Finset (Fin 5)).map e)) (c (({0,3,4} : Finset (Fin 5)).map e))
      (c (({0,1,3} : Finset (Fin 5)).map e)) (c (({0,2,4} : Finset (Fin 5)).map e))
      (c (({0,1,4} : Finset (Fin 5)).map e)) (c (({0,2,3} : Finset (Fin 5)).map e))) :
    cycleApex c (((univ : Finset (Fin 5)).map e).erase (e 0)) (e 0) := by
  classical
  have hr : ((univ : Finset (Fin 5)).map e).erase (e 0) = (({1,2,3,4} : Finset (Fin 5)).map e) := by
    rw [← map_erase]
    congr 1
  refine ⟨notMem_erase _ _,?_⟩
  rw [hr]
  have triple (i j k l : Fin 5) (h : ({0,i,j} : Finset (Fin 5)) = {0,k,l}) :
      ({e 0,e i,e j} : Finset α) = ({0,k,l} : Finset (Fin 5)).map e := by rw [← h]; simp
  rcases cy with ⟨hab,hcd,hac⟩|⟨hab,hef,hae⟩|⟨hcd,hef,hce⟩
  · refine ⟨e 1,e 2,e 4,e 3,?_,?_,?_,?_⟩
    · rw [show ({1,2,3,4} : Finset (Fin 5))={1,2,4,3} from by decide]
      simp
    · rw [triple 1 2 1 2 (by decide), triple 2 4 2 4 (by decide)]
      grind
    · rw [triple 2 4 2 4 (by decide), triple 4 3 3 4 (by decide)]
      grind
    · rw [triple 4 3 3 4 (by decide), triple 3 1 1 3 (by decide)]
      grind
  · refine ⟨e 1,e 2,e 3,e 4,?_,?_,?_,?_⟩
    · rw [show ({1,2,3,4} : Finset (Fin 5))={1,2,3,4} from by decide]
      simp
    · rw [triple 1 2 1 2 (by decide), triple 2 3 2 3 (by decide)]
      grind
    · rw [triple 2 3 2 3 (by decide), triple 3 4 3 4 (by decide)]
      grind
    · rw [triple 3 4 3 4 (by decide), triple 4 1 1 4 (by decide)]
      grind
  · refine ⟨e 1,e 3,e 2,e 4,?_,?_,?_,?_⟩
    · rw [show ({1,2,3,4} : Finset (Fin 5))={1,3,2,4} from by decide]
      simp
    · rw [triple 1 3 1 3 (by decide), triple 3 2 2 3 (by decide)]
      grind
    · rw [triple 3 2 2 3 (by decide), triple 2 4 2 4 (by decide)]
      grind
    · rw [triple 2 4 2 4 (by decide), triple 4 1 1 4 (by decide)]
      grind

theorem rooted_bound_of_fin {c : Finset α → κ} {Y : Finset α}
    (cap : ∀ P ⊆ Y, P.card=2 → ∀ r, ((Y \ P).filter (fun z => c (insert z P)=r)).card ≤ 2)
    (hY : Y.card=5) (a : α) (ha : a∈Y)
    (fin_bound : ∀ d : Finset (Fin 5) → κ,
      ChordCapColors (d {0,1,2}) (d {0,3,4}) (d {0,1,3}) (d {0,2,4}) (d {0,1,4}) (d {0,2,3}) →
      (rooted d univ 0).card ≤ ((rooted d univ 0).image Prod.snd).card +
        2*(if CyclicColors (d {0,1,2}) (d {0,3,4}) (d {0,1,3}) (d {0,2,4}) (d {0,1,4}) (d {0,2,3}) then 1 else 0)) :
    (rooted c Y a).card ≤ ((rooted c Y a).image Prod.snd).card +
      2*(if cycleApex c (Y.erase a) a then 1 else 0) := by
  classical
  have ha' : a∈(univ : Finset (Fin 5)).map (enum hY) := by simpa [map_enum] using ha
  obtain ⟨j,_,rfl⟩ := mem_map.mp ha'
  let p := Equiv.swap (0 : Fin 5) j
  let e := p.toEmbedding.trans (enum hY)
  have e0 : e 0=enum hY j := by simp [e,p]
  have eY : (univ : Finset (Fin 5)).map e = Y := by
    rw [show e = p.toEmbedding.trans (enum hY) from rfl,← map_map]
    have hu : (univ : Finset (Fin 5)).map p.toEmbedding = univ := by ext i; simp
    rw [hu,map_enum]
  let d : Finset (Fin 5) → κ := fun T => c (T.map e)
  have hp := fun (P : Finset (Fin 5)) (hP : P ⊆ univ) (h2 : P.card=2) r =>
    cap_pull c e univ (eY.symm ▸ cap) hP h2 r
  have bnd := fin_bound d (colours_cap hp)
  rw [← e0,← eY,rooted_image_map,rooted_map,card_map]
  change (rooted d univ 0).card ≤ ((rooted d univ 0).image Prod.snd).card + _
  refine bnd.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 ?_) _)
  split_ifs with h h' h' <;> first | decide | exact False.elim (h' (cycle_map c e h))

end LinkWedges
