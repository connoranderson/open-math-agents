import Erdos827Bound.QuantitativePalette
/-! Bounds for the exceptional links, obtained by counting chords to a common
set of at least 36 vertices carrying the same near-maximal palette. -/
open Finset LinkWedges
namespace FanStability
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]
theorem incident_sum {X : Finset α} (c : Finset α → κ) (r : κ) (a : α) :
    (∑z∈X.erase a,(edgesOn c X {a,z} r).card)=2*(star c X a r).card := by
  classical
  let G := star c X a r
  have e (z : α) : edgesOn c X {a,z} r=G.filter (z∈·) := by
    ext T;simp [G,star,edgesOn,insert_subset_iff,and_left_comm,and_assoc,and_comm]
  simp_rw [e]
  have swap : (∑z∈X.erase a,(G.filter (z∈·)).card)=∑T∈G,((X.erase a).filter (·∈T)).card := by
    simp_rw [card_eq_sum_ones,sum_filter];exact sum_comm
  rw [swap]
  have two (T : Finset α) (ht : T∈G) : ((X.erase a).filter (·∈T)).card=2 := by
    obtain ⟨tr,atT,_⟩ := mem_filter.mp ht
    obtain ⟨tx,t3⟩ := mem_powersetCard.mp tr
    have e : (X.erase a).filter (·∈T)=T.erase a := by
      ext z;simp only [mem_filter,mem_erase]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,tx h.2⟩,h.2⟩⟩
    rw [e,card_erase_of_mem atT,t3]
  rw [sum_const_nat two,Nat.mul_comm]


theorem color_star_sum {X : Finset α} (c : Finset α → κ) (k : κ) :
    (∑a∈X,(star c X a k).card)=3*(triangles c X k).card := by
  classical
  let T := triangles c X k
  have e (a : α) : star c X a k=T.filter (a∈·) := by ext t;simp [T,triangles,star,and_left_comm,and_comm,and_assoc]
  simp_rw [e]
  have swap : (∑a∈X,(T.filter (a∈·)).card)=∑t∈T,(X.filter (·∈t)).card := by
    simp_rw [card_eq_sum_ones,sum_filter];exact sum_comm
  rw [swap]
  have three (t : Finset α) (ht : t∈T) : (X.filter (·∈t)).card=3 := by
    obtain ⟨tx,t3⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
    have e : X.filter (·∈t)=t := by ext z;exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨tx h,h⟩⟩
    rwa [e]
  rw [sum_const_nat three,Nat.mul_comm]

theorem palette_control {X B : Finset α} {c : Finset α → κ} (cap : Erdos827Bound.PairCap c X)
    (sz : X.card=59) (bX : B⊆X) (b23 : B.card=23)
    (normal : ∀g∈X,g∉B → Nonempty (LinkProfile c X g)) :
    ∃ A⊆colors c X,A.card=28 ∧ ∃r∈colors c X,r∉A ∧
      ∀a∈X,(∀k∈A,36 ≤ (star c X a k).card) ∧ (star c X a r).card ≤ 40 ∧
        ∀k∈colors c X,k∉A → k≠r → (star c X a k).card ≤ 22 := by
  classical
  let G := X\B
  have gc : G.card=36 := by dsimp [G];rw [card_sdiff_of_subset bX,sz,b23]
  obtain ⟨ref,refG⟩ := card_pos.mp (show 0<G.card by omega)
  obtain ⟨refX,refB⟩ := mem_sdiff.mp refG
  obtain ⟨p⟩ := normal ref refX refB
  let A := fullColors c X ref
  have notFull : p.half∉A := by
    intro h
    have full := (mem_filter.mp h).2
    have half := p.halfSize
    omega
  refine ⟨A,filter_subset _ _,p.fullSize,p.half,p.present,notFull,?_⟩
  intro a ha
  by_cases good : a∈G
  · obtain ⟨q⟩ := normal a ha (mem_sdiff.mp good).2
    obtain ⟨eq,common⟩ := profile_agree cap sz refX ha p q
    refine ⟨?_,?_,?_⟩
    · intro k hk
      change k∈fullColors c X ref at hk
      rw [common] at hk
      have full := (mem_filter.mp hk).2
      omega
    · rw [eq,q.halfSize];decide
    · intro k hk no nh
      rcases q.others k hk (fun e => nh (e.trans eq.symm)) with z|f
      · omega
      · have fin : k∈fullColors c X a := mem_filter.mpr ⟨hk,f⟩
        exact (no (by change k∈fullColors c X ref; rwa [common])).elim
  have ab : a∈B := by simpa [G,ha] using good
  have GV : G⊆X.erase a := by
    intro z hz
    obtain ⟨zX,zB⟩ := mem_sdiff.mp hz
    exact mem_erase.mpr ⟨fun e => zB (e ▸ ab),zX⟩
  have onEdge {z : α} (hz : z∈G) :
      (edgesOn c X {a,z} p.half).card=1 ∧ ∀k∈A,(edgesOn c X {a,z} k).card=2 := by
    obtain ⟨zX,zB⟩ := mem_sdiff.mp hz
    have az : a≠z := fun e => zB (e ▸ ab)
    obtain ⟨q⟩ := normal z zX zB
    obtain ⟨half,common⟩ := profile_agree cap sz refX zX p q
    rw [Finset.pair_comm a z]
    refine ⟨half ▸ (q.chords a ha az).1,?_⟩
    intro k hk
    change k∈fullColors c X ref at hk
    rw [common] at hk
    exact stars_touch_twice cap sz zX ha az k (mem_filter.mp hk).2
  refine ⟨?_,?_,?_⟩
  · intro k hk
    let f (z : α) := (edgesOn c X {a,z} k).card
    have tot := incident_sum (X:=X) c k a
    change (∑z∈X.erase a,f z)=_ at tot
    have subtotal := sum_const_nat (s:=G) (f:=f) (m:=2) (fun z hz => (onEdge hz).2 k hk)
    have sub := sum_le_sum_of_subset_of_nonneg (f:=f) GV (fun i _ _ => Nat.zero_le _)
    rw [subtotal,gc,tot] at sub
    omega
  · let E := (X.erase a)\G
    have ec : E.card=22 := by dsimp [E];rw [card_sdiff_of_subset GV,gc,card_erase_of_mem ha,sz]
    let f (z : α) := (edgesOn c X {a,z} p.half).card
    have tot := incident_sum (X:=X) c p.half a
    change (∑z∈X.erase a,f z)=_ at tot
    have part := sum_const_nat (s:=G) (f:=f) (m:=1) (fun z hz => (onEdge hz).1)
    have capE (z : α) (hz : z∈E) : f z ≤ 2 := by
      obtain ⟨ne,zX⟩ := mem_erase.mp (mem_sdiff.mp hz).1
      exact edge_cap cap (insert_subset ha (singleton_subset_iff.mpr zX)) (card_pair ne.symm) p.half
    have upper := sum_le_sum capE
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,ec] at upper
    have split := sum_sdiff GV (f:=f)
    change (∑z∈E,f z)+(∑z∈G,f z)=_ at split
    rw [part,gc,tot] at split
    omega
  · intro k hk notA notR
    have sub : star c X a k ⊆ star c B a k := by
      intro T ht
      obtain ⟨tri,atT,col⟩ := mem_filter.mp ht
      obtain ⟨tx,tc⟩ := mem_powersetCard.mp tri
      have tB : T⊆B := by
        intro z zt
        by_contra zb
        obtain ⟨q⟩ := normal z (tx zt) zb
        obtain ⟨half,common⟩ := profile_agree cap sz refX (tx zt) p q
        rcases q.others k hk (fun e => notR (e.trans half.symm)) with zero|full
        · have pos := card_pos.mpr (show (star c X z k).Nonempty from ⟨T,mem_filter.mpr ⟨tri,zt,col⟩⟩)
          omega
        · have member : k∈fullColors c X z := mem_filter.mpr ⟨hk,full⟩
          exact notA (by change k∈fullColors c X ref; rwa [common])
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨tB,tc⟩,atT,col⟩
    have upper := Erdos827Bound.fan_count_le (Erdos827Bound.pairCap_restrict cap bX) ab k
    change (star c B a k).card ≤ B.card-1 at upper
    rw [b23] at upper
    exact (card_le_card sub).trans upper

end FanStability
