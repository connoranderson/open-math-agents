import Erdos827Bound.StableBudget
/-! The near-maximal links of a 59-point set have a common palette. -/
open Finset LinkWedges
namespace FanStability
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

def fullColors (c : Finset α → κ) (X : Finset α) (a : α) :=
  (colors c X).filter (fun r => (star c X a r).card=58)

structure LinkProfile (c : Finset α → κ) (X : Finset α) (a : α) where
  half : κ
  present : half∈colors c X
  halfSize : (star c X a half).card=29
  others : ∀r∈colors c X,r≠half → (star c X a r).card=0 ∨ (star c X a r).card=58
  fullSize : (fullColors c X a).card=28
  chords : ∀b∈X,b≠a → (edgesOn c X {a,b} half).card=1 ∧
    ∀r∈colors c X,r≠half → (edgesOn c X {a,b} r).card≠1

theorem edge_le_star (c : Finset α → κ) (X : Finset α) (a b : α) (r : κ) :
    (edgesOn c X {a,b} r).card ≤ (star c X a r).card := by
  apply card_le_card
  intro T hT
  obtain ⟨tri,sub,col⟩ := mem_filter.mp hT
  exact mem_filter.mpr ⟨tri,sub (mem_insert_self ..),col⟩

theorem profile_exists {X : Finset α} {c : Finset α → κ} (cap : Erdos827Bound.PairCap c X)
    (sz : X.card=59) {a : α} (ha : a∈X) (close : 46663 ≤ fanSum c X a) :
    Nonempty (LinkProfile c X a) := by
  classical
  let m (r : κ) := (star c X a r).card
  let K := colors c X
  have mass := star_mass c ha
  rw [sz] at mass
  change (∑r∈K,m r)=1653 at mass
  obtain ⟨r,hr,h29,all⟩ := local_rigidity K m (fun k _ => by
    have h := Erdos827Bound.fan_count_le cap ha k;rwa [sz] at h) mass close
  obtain ⟨s,hs,ch⟩ := unique_partial_chord cap sz ha close
  have same : s=r := by
    by_contra different
    obtain ⟨b,hb⟩ := card_pos.mp (show 0<(X.erase a).card by rw [card_erase_of_mem ha,sz];decide)
    obtain ⟨ba,bx⟩ := mem_erase.mp hb
    have one := (ch b bx ba).1
    rcases all s hs different with z|f
    · have le := edge_le_star c X a b s
      change _ ≤ m s at le
      omega
    · have two := stars_touch_twice cap sz ha bx ba s f
      omega
  subst s
  have vals (j : κ) (hj : j∈K) : m j = 58*(if m j=58 then 1 else 0)+29*(if j=r then 1 else 0) := by
    by_cases eq : j=r
    · subst j;simp [h29]
    · rcases all j hj eq with h|h <;> simp [h,eq]
  have tot := sum_congr rfl vals
  simp only [sum_add_distrib,← mul_sum,sum_boole,mass] at tot
  have one : (K.filter (·=r)).card=1 := by
    have eq : K.filter (·=r)={r} := by ext j;simp only [mem_filter,mem_singleton];exact ⟨fun h => h.2,fun e => ⟨e ▸ hr,e⟩⟩
    rw [eq,card_singleton]
  rw [one] at tot
  have full : (fullColors c X a).card=28 := by
    change (K.filter (fun j => m j=58)).card=28
    change 1653=58*(K.filter (fun j => m j=58)).card+29*1 at tot
    omega
  exact ⟨⟨r,hr,h29,all,full,ch⟩⟩

theorem profile_agree {X : Finset α} {c : Finset α → κ} (cap : Erdos827Bound.PairCap c X)
    (sz : X.card=59) {a b : α} (ha : a∈X) (hb : b∈X) (A : LinkProfile c X a) (B : LinkProfile c X b) :
    A.half=B.half ∧ fullColors c X a=fullColors c X b := by
  classical
  by_cases ne : a=b
  · subst b
    have m := A.halfSize
    have eq : A.half=B.half := by
      by_contra different
      rcases B.others _ A.present different with h|h <;> omega
    exact ⟨eq,rfl⟩
  have eq : A.half=B.half := by
    by_contra different
    have one := (A.chords b hb (Ne.symm ne)).1
    have ex := (B.chords a ha ne).2 A.half A.present different
    exact ex (by rwa [Finset.pair_comm a b] at one)
  refine ⟨eq,eq_of_subset_of_card_le ?_ (by rw [A.fullSize,B.fullSize])⟩
  intro k hk
  obtain ⟨mem,full⟩ := mem_filter.mp hk
  have nh : k≠B.half := by
    intro e
    have ss := A.halfSize
    rw [← eq] at e
    rw [e] at full
    omega
  have two := stars_touch_twice cap sz ha hb (Ne.symm ne) k full
  have le := edge_le_star c X b a k
  rw [Finset.pair_comm b a] at le
  rcases B.others k mem nh with zero|other
  · omega
  · exact mem_filter.mpr ⟨mem,other⟩

end FanStability
