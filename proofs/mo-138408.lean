import OMAStatements.S_mo_138408

namespace OMA.S_mo_138408
open Finset SimpleGraph Function
noncomputable section

private theorem prefix_distance {α : Type*} {G : SimpleGraph α} {s t : α} {p : G.Walk s t}
    (hp : p.length=G.dist s t) {i : ℕ} (hi : i≤p.length) : G.dist s (p.getVert i)=i := by
  rw [← length_eq_dist_of_subwalk hp (p.isSubwalk_take i), Walk.take_length, inf_eq_left.mpr hi]

private theorem sperner_bound {n : ℕ} (w : Fin n → ℕ) (k c : ℕ) (s t : V n) :
    (graph w k c).dist s t ≤ n.choose (n/2) := by
  classical
  let G := graph w k c
  by_cases hr : G.Reachable s t
  · obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
    let F := univ.filter fun a : V n => Minimal (fun b => k≤weight w b) a
    have hA : IsAntichain (· ⊆ ·) (F : Set (V n)) := by
      intro a ha b hb hne hsub
      have hm : Minimal (fun u => k≤weight w u) b := (mem_filter.mp hb).2
      exact hne (le_antisymm hsub (hm.2 (mem_filter.mp ha).2.1 hsub))
    have core (i : Fin p.length) : ∃ a ∈ F, a⊆p.getVert i ∩ p.getVert (i+1) := by
      have he := p.adj_getVert_succ i.isLt
      obtain ⟨a,ha,hm⟩ := exists_minimal_le_of_wellFoundedLT (fun b : V n => k≤weight w b)
        (p.getVert i ∩ p.getVert (i+1)) he.2.2.2
      exact ⟨a,mem_filter.mpr ⟨mem_univ _,hm⟩,ha⟩
    choose f hF hsub using core
    have sep {i j : Fin p.length} (h : i<j) (he : f i=f j) : False := by
      let a := p.getVert (i : ℕ)
      let b := p.getVert ((j : ℕ)+1)
      have hi : G.dist s a=i := prefix_distance hp i.isLt.le
      have hj : G.dist s b=(j:ℕ)+1 := prefix_distance hp j.isLt
      have hin : f i⊆a := (hsub i).trans inter_subset_left
      have hjn : f i⊆b := he ▸ (hsub j).trans inter_subset_right
      have hab : a≠b := by intro e; rw [e,hj] at hi; omega
      have hac := (p.adj_getVert_succ i.isLt).2.1
      have hbc := (p.adj_getVert_succ j.isLt).2.2.1
      have hadj : G.Adj a b := ⟨hab,hac,hbc,
        ((mem_filter.mp (hF i)).2.1).trans (sum_le_sum_of_subset_of_nonneg (subset_inter hin hjn)
          (fun _ _ _ => Nat.zero_le _))⟩
      have htri := hadj.reachable.dist_triangle_right s
      rw [hi,hj,dist_eq_one_iff_adj.mpr hadj] at htri
      omega
    have inj : Injective f := by
      intro i j h
      rcases lt_trichotomy i j with hij|hij|hij
      · exact (sep hij h).elim
      · exact hij
      · exact (sep hij h.symm).elim
    have hle := Fintype.card_le_of_injective (fun i : Fin p.length => (⟨f i,hF i⟩ : F))
      (fun i j h => inj (congrArg Subtype.val h))
    change G.dist s t ≤ _
    rw [←hp]
    exact (by simpa using hle : p.length ≤ F.card).trans (by simpa using hA.sperner)
  · change G.dist s t ≤ _
    simp [dist_eq_zero_of_not_reachable hr]
end
end OMA.S_mo_138408

namespace OMA.S_mo_138408
open Finset SimpleGraph Function
noncomputable section

private abbrev Profile {n q : ℕ} (l : Fin n → Fin q) (t : V n) :=
  (b : Fin q × Bool) → Fin ((bucket l t b).card+1)
private def profile {n q : ℕ} (l : Fin n → Fin q) (t s : V n) : Profile l t := fun b =>
  ⟨((bucket l t b).filter (·∈s)).card, Nat.lt_succ_of_le (card_filter_le _ _)⟩

private theorem relabel {n q : ℕ} (l : Fin n → Fin q) (t s u : V n)
    (h : profile l t s=profile l t u) :
    ∃ e : Equiv.Perm (Fin n), (∀ i, l (e i)=l i) ∧
      t.map e.toEmbedding=t ∧ s.map e.toEmbedding=u := by
  classical
  let key (v : V n) (i : Fin n) := ((l i,decide (i∈t)),decide (i∈v))
  have pos (b : Fin q × Bool) : ((bucket l t b).filter (·∈s)).card =
      ((bucket l t b).filter (·∈u)).card := congrArg Fin.val (congrFun h b)
  have neg (b : Fin q × Bool) : ((bucket l t b).filter (·∉s)).card =
      ((bucket l t b).filter (·∉u)).card := by
    have h₁ := card_filter_add_card_filter_not (s := bucket l t b) (fun i => i∈s)
    have h₂ := card_filter_add_card_filter_not (s := bucket l t b) (fun i => i∈u)
    have := pos b
    omega
  have counts (v : V n) (b : Fin q × Bool) (z : Bool) :
      Fintype.card {i // key v i=(b,z)} = ((bucket l t b).filter (fun i => decide (i∈v)=z)).card := by
    rw [Fintype.card_subtype]
    simp only [key, Prod.mk.injEq, bucket, filter_filter]
  have eqcard (b : (Fin q × Bool) × Bool) :
      Fintype.card {i // key s i=b} = Fintype.card {i // key u i=b} := by
    rcases b with ⟨b,z⟩
    rw [counts,counts]
    cases z
    · simpa using neg b
    · simpa using pos b
  let f := fun b => Fintype.equivOfCardEq (eqcard b)
  let e := Equiv.ofFiberEquiv f
  have keep (i : Fin n) : key u (e i)=key s i := Equiv.ofFiberEquiv_map f i
  have fixed (i : Fin n) : e i ∈ t ↔ i∈t := by
    have hh := congrArg (fun x : (Fin q × Bool) × Bool => x.1.2) (keep i)
    simpa [key] using hh
  have send (i : Fin n) : e i ∈ u ↔ i∈s := by
    have hh := congrArg Prod.snd (keep i)
    simpa [key] using hh
  refine ⟨e, fun i => congrArg (fun x : (Fin q × Bool) × Bool => x.1.1) (keep i), ?_, ?_⟩
  · ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simpa using (fixed i).symm
  · ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simpa using (send i).symm

private def mapHom {n : ℕ} {w : Fin n → ℕ} {k c : ℕ} (e : Equiv.Perm (Fin n))
    (hw : ∀ i, w (e i)=w i) : graph w k c →g graph w k c where
  toFun := fun s => s.map e.toEmbedding
  map_rel' := by
    intro s t h
    have same (s : V n) : weight w (s.map e.toEmbedding)=weight w s := by simp [weight,hw]
    exact ⟨fun ht => h.1 (Finset.map_injective _ ht), (same s) ▸ h.2.1, (same t) ▸ h.2.2.1,
      by rw [←map_inter,same]; exact h.2.2.2⟩

private theorem profile_bound {n q : ℕ} (l : Fin n → Fin q) (value : Fin q → ℕ) (k c : ℕ) (s t : V n) :
    (graph (value ∘ l) k c).dist s t < profileBound l t ∧ profileBound l t ≤ (n+1)^(2*q) := by
  classical
  let G := graph (value ∘ l) k c
  have hcount : Fintype.card (Profile l t)=profileBound l t := by simp [Profile,profileBound,Fintype.card_pi]
  constructor
  · change G.dist s t < _
    rw [dist_comm,←hcount]
    by_cases hr : G.Reachable t s
    · obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
      let idx (i : Fin (p.length+1)) := profile l t (p.getVert i)
      have sep {i j : Fin (p.length+1)} (hlt : i<j) (he : idx i=idx j) : False := by
        obtain ⟨e,hl,ht,hs⟩ := relabel l t _ _ he
        let f : G →g G := mapHom e (fun i => congrArg value (hl i))
        have hh := G.dist_le ((p.take i).map f)
        change G.dist (t.map e.toEmbedding) ((p.getVert i).map e.toEmbedding)≤_ at hh
        rw [ht,hs, prefix_distance hp (by omega : (j:ℕ)≤p.length), Walk.length_map, Walk.take_length,
          inf_eq_left.mpr (by omega : (i:ℕ)≤p.length)] at hh
        omega
      have inj : Injective idx := by
        intro i j h
        rcases lt_trichotomy i j with hij|hij|hij
        · exact (sep hij h).elim
        · exact hij
        · exact (sep hij h.symm).elim
      have hh := Fintype.card_le_of_injective idx inj
      simpa [hp] using hh
    · rw [dist_eq_zero_of_not_reachable hr]
      exact Fintype.card_pos
  · unfold profileBound
    calc _ ≤ ∏ _ : Fin q × Bool, (n+1) := by
           apply prod_le_prod'
           intro b _
           exact Nat.add_le_add_right (by simpa using (bucket l t b).card_le_univ) 1
         _ = _ := by simp [Nat.mul_comm]
end
end OMA.S_mo_138408

namespace OMA.S_mo_138408
open Finset SimpleGraph Function
noncomputable section

private def exW : Fin 8 → ℕ := ![4,5,7,10,11,11,14,14]
private def code (s : V 8) := ∑ i ∈ s, 2^(i.val)
private def table : Array ℕ := #[
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,8,8,8,
  0,0,0,0,0,0,0,0,0,0,0,0,0,8,8,8,
  0,0,0,6,0,7,7,6,7,7,7,6,7,7,7,0,
  0,0,0,0,0,0,0,0,0,0,0,4,3,3,3,3,
  0,0,0,5,4,4,4,4,4,4,4,4,3,0,0,0,
  0,0,0,5,4,4,4,4,4,4,4,4,3,0,0,0,
  5,5,5,5,4,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,4,3,3,3,3,
  0,0,0,5,4,4,4,4,4,4,4,4,3,0,0,0,
  0,0,0,5,4,4,4,4,4,4,4,4,3,0,0,0,
  5,5,5,5,4,0,0,0,0,0,0,0,0,0,0,0,
  0,2,1,1,2,2,1,1,2,2,1,0,2,0,0,0,
  2,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,
  1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def rank (s : V 8) := table[code s]?.getD 0
private theorem short_step (s t : V 8) (h : (graph exW 31 45).Adj s t) :
    rank t≤rank s+1 := by
  have allSteps : ∀ s t : V 8, weight exW s≤45 → weight exW t≤45 →
      31≤weight exW (s∩t) → rank t≤rank s+1 := by
    set_option maxRecDepth 100000 in
    set_option maxHeartbeats 0 in
    decide +kernel
  exact allSteps s t h.2.1 h.2.2.1 h.2.2.2

set_option maxRecDepth 20000 in
private theorem example_distance :
    ∃ (w : Fin 8 → ℕ) (s t : V 8), (∀ i, 0 < w i) ∧ (graph w 31 45).dist s t=8 := by
  let G := graph exW 31 45
  let v0 : V 8 := {1,5,6,7}
  let v1 : V 8 := {1,2,6,7}
  let v2 : V 8 := {2,3,6,7}
  let v3 : V 8 := {0,1,2,3,6}
  let v4 : V 8 := {0,1,3,4,6}
  let v5 : V 8 := {0,1,4,5,6}
  let v6 : V 8 := {0,1,2,4,5}
  let v7 : V 8 := {1,2,3,4,5}
  let v8 : V 8 := {1,2,3,5}
  refine ⟨exW,v0,v8,by decide,?_⟩
  have e0 : G.Adj v0 v1 := by
    dsimp only [G,graph,v0,v1]
    decide
  have e1 : G.Adj v1 v2 := by
    dsimp only [G,graph,v1,v2]
    decide
  have e2 : G.Adj v2 v3 := by
    dsimp only [G,graph,v2,v3]
    decide
  have e3 : G.Adj v3 v4 := by
    dsimp only [G,graph,v3,v4]
    decide
  have e4 : G.Adj v4 v5 := by
    dsimp only [G,graph,v4,v5]
    decide
  have e5 : G.Adj v5 v6 := by
    dsimp only [G,graph,v5,v6]
    decide
  have e6 : G.Adj v6 v7 := by
    dsimp only [G,graph,v6,v7]
    decide
  have e7 : G.Adj v7 v8 := by
    dsimp only [G,graph,v7,v8]
    decide
  let p : G.Walk v0 v8 := .cons e0 <| .cons e1 <| .cons e2 <| .cons e3 <| .cons e4 <| .cons e5 <| .cons e6 <| .cons e7 <| .nil
  have bound {a b : V 8} (p : G.Walk a b) : rank b ≤ rank a+p.length := by
    induction p with
    | nil => simp
    | cons h p ih =>
      have := short_step _ _ h
      simp only [Walk.length_cons]
      omega
  have hu : G.dist v0 v8 ≤ 8 := G.dist_le p
  obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
  have hb := bound q
  have h0 : rank v0=0 := by change rank {1,5,6,7}=0; decide
  have h8 : rank v8=8 := by change rank {1,2,3,5}=8; decide
  rw [h0,h8,hq,zero_add] at hb
  exact le_antisymm hu hb
end
end OMA.S_mo_138408

open OMA.S_mo_138408 in
theorem OMA.solution : type_of% @OMA.S_mo_138408.main :=
  ⟨fun _ => sperner_bound, fun _ _ => profile_bound, example_distance⟩
