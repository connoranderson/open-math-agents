import Erdos827Bound.ConflictCover
import Erdos827Bound.FanBudget

open Finset LinkWedges
namespace Erdos827Bound
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

private theorem swapInc {A B : Type*} (s : Finset A) (t : Finset B) (p : A → B → Prop)
    [∀ a b, Decidable (p a b)] : (∑ a ∈ s, #(t.filter (p a))) = ∑ b ∈ t, #(s.filter (p · b)) := by
  simp_rw [card_eq_sum_ones,sum_filter]
  exact sum_comm

theorem shadow61 {X : Finset α} {F : Finset (Finset α)}
    (hX : #X=61) (hf : F ⊆ X.powersetCard 4) :
    56 * #(upperShadow X F) ≤ 48 * 57 * #F + 6 * 61 * 34220 := by
  classical
  let E := X.powersetCard 60
  let G := upperShadow X F
  let down (S : Finset α) := F.filter (· ⊆ S)
  have from60 (S : Finset α) (hS : S∈E) : #(G.filter (· ⊆ S)) ≤ 48*#(down S)+6*34220 := by
    obtain ⟨hs,h60⟩ := mem_powersetCard.mp hS
    have sub : down S ⊆ S.powersetCard 4 := by
      intro Q hQ
      exact mem_powersetCard.mpr ⟨(mem_filter.mp hQ).2,(mem_powersetCard.mp (hf (mem_filter.mp hQ).1)).2⟩
    have h := shadow60 h60 sub
    have comp : G.filter (· ⊆ S) ⊆ upperShadow S (down S) := by
      intro Y hY
      obtain ⟨hy,hys⟩ := mem_filter.mp hY
      obtain ⟨hY,Q,hQ,hqy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hys,(mem_powersetCard.mp hY).2⟩,
        Q,mem_filter.mpr ⟨hQ,hqy.trans hys⟩,hqy⟩
    rw [card_powersetCard,h60] at h
    exact (card_le_card comp).trans h
  have mult {k : ℕ} {B : Finset (Finset α)} (hb : B ⊆ X.powersetCard k) (hk : k≤60) :
      (∑ S∈E,#(B.filter (· ⊆ S))) = #B * (61-k) := by
    rw [swapInc E B (fun S Q => Q ⊆ S)]
    apply sum_const_nat
    intro Q hQ
    obtain ⟨hqx,hq⟩ := mem_powersetCard.mp (hb hQ)
    dsimp [E]
    rw [card_filter_powersetCard_subset Q X 60 hqx (by omega),hq,hX]
    have hnum : 61-k = (60-k)+1 := by omega
    rw [hnum,Nat.choose_succ_self_right]
  have g := mult (B:=G) (k:=5) (filter_subset _ _) (by decide)
  have d := mult hf (by decide)
  have allb := sum_le_sum (s:=E) from60
  rw [sum_add_distrib,← mul_sum] at allb
  change (∑ S∈E,#(G.filter (· ⊆ S))) ≤ 48*(∑ S∈E,#(F.filter (· ⊆ S)))+_ at allb
  rw [d,g] at allb
  have hcnt : #E=61 := by dsimp [E];rw [card_powersetCard,hX];rfl
  simp only [sum_const,nsmul_eq_mul,hcnt] at allb
  change 56*#G ≤ _
  omega

private theorem pairEnds {c : Finset α → κ} {X : Finset α} {k : ℕ}
    {p : Finset (Finset α)} (hp : p∈samePairs c X k) {T : Finset α} (ht : T∈p) :
    ∃ U, U∈X.powersetCard 3 ∧ U≠T ∧ c U=c T ∧ p={T,U} ∧ #(T∪U)=k := by
  obtain ⟨htr,h2,hm,hk⟩ := mem_samePairs.mp hp
  have h1 : #(p.erase T)=1 := by rw [card_erase_of_mem ht,h2]
  obtain ⟨U,eu⟩ := card_eq_one.mp h1
  have hu : U ∈ p.erase T := eu ▸ mem_singleton_self U
  have e : p={T,U} := by rw [← eu,insert_erase ht]
  exact ⟨U,mem_powersetCard.mpr (htr U (mem_erase.mp hu).2),(mem_erase.mp hu).1,
    hm U (mem_erase.mp hu).2 T ht,e,by simpa [e,support] using hk⟩

/-- An upper bound for collisions whose two triangles meet in exactly one vertex. -/
theorem singleton_budget {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) :
    2*#(samePairs c X 5) ≤ #(X.powersetCard 3)*(3*(#X-3)) := by
  classical
  let P := samePairs c X 5
  let Tr := X.powersetCard 3
  have h : #P*2 ≤ #Tr*(3*(#X-3)) := by
    refine card_mul_le_card_mul (fun (p : Finset (Finset α)) (T : Finset α) => T∈p) ?_ ?_
    · intro p hp
      have hh := mem_samePairs.mp hp
      have e : Tr.bipartiteAbove (fun p T => T∈p) p = p := by
        ext T
        exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powersetCard.mpr (hh.1 T h),h⟩⟩
      rw [e,hh.2.1]
    · intro T ht
      obtain ⟨htx,ht3⟩ := mem_powersetCard.mp ht
      let B := Tr.filter (fun U => #(T∩U)=1 ∧ c U=c T)
      refine (card_le_card (t:=B.image (fun U => ({T,U} : Finset (Finset α)))) ?_).trans
        (card_image_le.trans (card_vertex_sharing_le cap htx ht3))
      intro p hp
      obtain ⟨hpp,htp⟩ := mem_filter.mp hp
      obtain ⟨U,hu,_,hc,he,hs⟩ := pairEnds hpp htp
      have hU := (mem_powersetCard.mp hu).2
      have h := card_union_add_card_inter T U
      exact mem_image.mpr ⟨U,mem_filter.mpr ⟨hu,by omega,hc⟩,he.symm⟩
  exact (Nat.mul_comm ..) ▸ h

private noncomputable def chordPairs (c : Finset α → κ) (X P : Finset α) := by
  classical
  exact (samePairs c X 4).filter (fun p => ∀ T∈p,P⊆T)

private theorem chord_bound {X P : Finset α} {c : Finset α → κ} (cap : PairCap c X)
    (hp : P⊆X) (h2 : #P=2) : 2*#(chordPairs c X P) ≤ #X-2 := by
  classical
  let F := chordPairs c X P
  let V := X \ P
  let r := fun (p : Finset (Finset α)) (z : α) => insert z P∈p
  have h : #F*2 ≤ #V*1 := by
    refine card_mul_le_card_mul r ?_ ?_
    · intro p hp'
      obtain ⟨hpair,hsub⟩ := mem_filter.mp hp'
      obtain ⟨htr,hp2,_,_⟩ := mem_samePairs.mp hpair
      have h : p ⊆ (V.bipartiteAbove r p).image (fun z => insert z P) := by
        intro T ht
        obtain ⟨htx,ht3⟩ := htr T ht
        have hpt := hsub T ht
        have h1 : #(T \ P)=1 := by rw [card_sdiff_of_subset hpt,ht3,h2]
        obtain ⟨z,hz⟩ := card_eq_one.mp h1
        have hm : z∈T \ P := hz ▸ mem_singleton_self z
        have he : insert z P=T := by rw [insert_eq,← hz,sdiff_union_of_subset hpt]
        exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr ⟨htx (mem_sdiff.mp hm).1,
          (mem_sdiff.mp hm).2⟩,show insert z P ∈ p from he ▸ ht⟩,he⟩
      exact hp2 ▸ (card_le_card h).trans card_image_le
    · intro z hz
      rw [Finset.card_le_one]
      intro p hp' q hq'
      let T := insert z P
      obtain ⟨⟨hp4,hpall⟩,htp⟩ := (mem_filter.mp hp').imp (fun h => mem_filter.mp h) id
      obtain ⟨⟨hq4,hqall⟩,htq⟩ := (mem_filter.mp hq').imp (fun h => mem_filter.mp h) id
      obtain ⟨U,hu,hne,huc,hep,_⟩ := pairEnds hp4 htp
      obtain ⟨W,hw,hnf,hwc,heq,_⟩ := pairEnds hq4 htq
      change U≠T at hne
      change W≠T at hnf
      have gen (A : Finset α) (hA : A∈X.powersetCard 3) (hPA : P⊆A) (hk : c A=c T) :
          A∈(((X \ P).filter (fun y => c (insert y P)=c T)).image (fun y => insert y P)) := by
        obtain ⟨hx,h3⟩ := mem_powersetCard.mp hA
        have h1 : #(A \ P)=1 := by rw [card_sdiff_of_subset hPA,h3,h2]
        obtain ⟨y,hy⟩ := card_eq_one.mp h1
        have hm : y∈A \ P := hy ▸ mem_singleton_self y
        have e : insert y P=A := by rw [insert_eq,← hy,sdiff_union_of_subset hPA]
        exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx (mem_sdiff.mp hm).1,(mem_sdiff.mp hm).2⟩,e ▸ hk⟩,e⟩
      by_cases e : U=W
      · exact hep.trans (by simpa [e] using heq.symm)
      have hT := (mem_samePairs.mp hp4).1 T htp
      have su : ({T,U,W} : Finset (Finset α)) ⊆ (((X \ P).filter
          (fun y => c (insert y P)=c T)).image (fun y => insert y P)) := by
        intro A ha
        simp only [mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl|rfl
        · exact gen _ (mem_powersetCard.mpr hT) (subset_insert ..) rfl
        · exact gen _ hu (hpall _ (by simp [hep])) huc
        · exact gen _ hw (hqall _ (by simp [heq])) hwc
      have count := (card_le_card su).trans (card_image_le.trans (cap P hp h2 (c T)))
      simp [hne.symm,hnf.symm,e] at count
  have hc : #V = #X-2 := by dsimp [V];rw [card_sdiff_of_subset hp,h2]
  change 2*#F ≤ _
  omega

/-- At an odd order, every chord has an unmatched third vertex. -/
theorem edge_parity {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) :
    #(samePairs c X 4) ≤ #(X.powersetCard 2)*((#X-2)/2) := by
  classical
  let A := X.powersetCard 2
  have h : samePairs c X 4 ⊆ A.biUnion (chordPairs c X) := by
    intro p hp
    obtain ⟨ht,h2,hm,hs⟩ := mem_samePairs.mp hp
    obtain ⟨T,U,ne,e⟩ := card_eq_two.mp h2
    have hT := ht T (by simp [e])
    have hU := ht U (by simp [e])
    have hu : #(T∪U)=4 := by simpa [e,support] using hs
    have col := card_union_add_card_inter T U
    apply mem_biUnion.mpr
    refine ⟨T∩U,mem_powersetCard.mpr ⟨inter_subset_left.trans hT.1,by omega⟩,mem_filter.mpr ⟨hp,?_⟩⟩
    intro Z hZ
    simp only [e,mem_insert,mem_singleton] at hZ
    rcases hZ with rfl|rfl
    · exact inter_subset_left
    · exact inter_subset_right
  refine (card_le_card h).trans (card_biUnion_le_card_mul A _ _ ?_)
  intro P hP
  obtain ⟨hp,h2⟩ := mem_powersetCard.mp hP
  have H := chord_bound cap hp h2
  omega

/-- Every triangle coloring on 61 points with at most two completions of any chord in each color
contains a rainbow five-set. This uses both types of triangle collisions. -/
theorem rainbow61 {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) (hX : #X=61) :
    ∃ Y⊆X, #Y=5 ∧ ∀ T⊆Y, ∀ U⊆Y,#T=3 → #U=3 → c T=c U → T=U := by
  classical
  by_contra! hbad
  have cover := no_rainbow_coverage hbad
  have sh := shadow61 hX (poor4_subset (c:=c))
  have ed := edge_parity cap
  have si := singleton_budget cap
  have D : #(poor4 c X) ≤ #(samePairs c X 4) := card_image_le
  rw [card_powersetCard,hX] at cover ed si
  change 5949147 + _ ≤ _ at cover
  change _ ≤ 53070 at ed
  change 2*_ ≤ 6262260 at si
  omega

end Erdos827Bound
