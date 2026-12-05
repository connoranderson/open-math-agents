import Erdos827Bound.PaletteDeficit
/-! With at most 38 exceptional vertices, a surviving set of 21 complete
vertices bounds the number of missing triangles in each full color. -/
open Finset LinkWedges Erdos827Bound
namespace FanStability
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]
theorem control38 {X B : Finset α} {c : Finset α → κ} (cap : Erdos827Bound.PairCap c X)
    (sz : X.card=59) (bX : B⊆X) (b38 : B.card=38)
    (normal : ∀g∈X,g∉B → Nonempty (LinkProfile c X g)) :
    ∃ A⊆colors c X,A.card=28 ∧ ∃r∈colors c X,r∉A ∧
      ∀a∈X,(∀k∈A,21 ≤ (star c X a k).card) ∧ 8 ≤ (star c X a r).card ∧ (star c X a r).card ≤ 47 ∧
        ∀k∈colors c X,k∉A → k≠r → (star c X a k).card ≤ 37 := by
  classical
  let G := X\B
  have gc : G.card=21 := by dsimp [G];rw [card_sdiff_of_subset bX,sz,b38]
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
    refine ⟨?_,?_,?_,?_⟩
    · intro k hk
      change k∈fullColors c X ref at hk
      rw [common] at hk
      have full := (mem_filter.mp hk).2
      omega
    · rw [eq,q.halfSize];decide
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
  refine ⟨?_,?_,?_,?_⟩
  · intro k hk
    let f (z : α) := (edgesOn c X {a,z} k).card
    have tot := incident_sum (X:=X) c k a
    change (∑z∈X.erase a,f z)=_ at tot
    have subtotal := sum_const_nat (s:=G) (f:=f) (m:=2) (fun z hz => (onEdge hz).2 k hk)
    have sub := sum_le_sum_of_subset_of_nonneg (f:=f) GV (fun i _ _ => Nat.zero_le _)
    rw [subtotal,gc,tot] at sub
    omega
  · let f (z : α) := (edgesOn c X {a,z} p.half).card
    have tot := incident_sum (X:=X) c p.half a
    change (∑z∈X.erase a,f z)=_ at tot
    have subtotal := sum_const_nat (s:=G) (f:=f) (m:=1) (fun z hz => (onEdge hz).1)
    have sub := sum_le_sum_of_subset_of_nonneg (f:=f) GV (fun i _ _ => Nat.zero_le _)
    rw [subtotal,gc,tot] at sub
    omega
  · let E := (X.erase a)\G
    have ec : E.card=37 := by dsimp [E];rw [card_sdiff_of_subset GV,gc,card_erase_of_mem ha,sz]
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
    rw [b38] at upper
    exact (card_le_card sub).trans upper


end FanStability
