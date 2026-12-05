import Geom

open OMA.S_mo_511219
open scoped Classical
namespace EarDistance

theorem only_spokes {n : ℕ} (U : Tri n) (z : raw U=0) : U.val=fan n := by
  have all : ∀ d∈U.val, d.1.val=0 := by
    have empty := Finset.card_eq_zero.mp z
    intro d hd
    by_contra neg
    have mem : d∈U.val.filter (fun d => d.1.val≠0) := Finset.mem_filter.mpr ⟨hd,neg⟩
    rw [empty] at mem
    exact Finset.notMem_empty _ mem
  ext d
  constructor
  · intro hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, U.prop.1 d hd, all d hd⟩
  · intro hf
    obtain ⟨dg,fst⟩ := (Finset.mem_filter.mp hf).2
    by_contra miss
    obtain ⟨e,he,hc⟩ := U.prop.2.2 d dg miss
    have ef := all e he
    simp only [Crosses,Fin.lt_def,fst,ef] at hc
    omega

theorem near_is_adj {n : ℕ} [NeZero n] {j l r : Fin n} (hl : l.val+1=j.val)
    (hj : IsDiag n (0,j)) (T U : Tri n) (root : T.val=insert (l,r) ((fan n).erase (0,j)))
    (uf : U.val=fan n) : (assoc n).Adj U T := by
  have hle := not_leftzero hl hj
  have mem : (0,j)∈fan n := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,rfl⟩
  have neq : (0,j)≠(l,r) := by
    intro eq
    have h := congrArg (fun z : Fin n × Fin n => z.1.val) eq
    exact hle h.symm
  have miss : (0,j)∉T.val := by simp [root,neq]
  have diff : U.val \ T.val = {(0,j)} := by
    ext d
    by_cases e : d=(0,j)
    · subst d
      simp [uf,mem,miss]
    · simp [uf,root,e]
      tauto
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  constructor
  · intro eq
    exact miss (eq ▸ uf ▸ mem)
  · exact Or.inl (by rw [diff]; simp)

theorem descending_from_moves {n : ℕ} [NeZero n] {j l r : Fin n} (hl : l.val+1=j.val)
    (hj : IsDiag n (0,j)) (T : Tri n) (root : T.val=insert (l,r) ((fan n).erase (0,j)))
    (ear : ∀ U : Tri n, (l,r)∈U.val ↔ deg j U=0)
    (greedy : ∀ U : Tri n, 0<raw U → ∃ V, (assoc n).Adj U V ∧ raw V<raw U)
    (keep : ∀ U : Tri n, U≠T → (l,r)∈U.val →
      ∃ V, (assoc n).Adj U V ∧ (l,r)∈V.val ∧ raw V<raw U)
    (add : ∀ U : Tri n, (0,j)∉U.val → deg j U=1 →
      ∃ V, (assoc n).Adj U V ∧ (l,r)∈V.val ∧ raw V≤raw U)
    (U : Tri n) (ne : U≠T) : ∃ V, (assoc n).Adj U V ∧ score j V<score j U := by
  have forEar (V : Tri n) (mem : (l,r)∈V.val) : score j V=(raw V:ℤ)-1 := by
    have zero := (ear V).mp mem
    have missedSpoke : (0,j)∉V.val := by
      intro hit
      have pos : 0 < deg j V := Finset.card_pos.mpr
        ⟨(0,j), Finset.mem_filter.mpr ⟨hit,Or.inr rfl⟩⟩
      omega
    simp [score,missedSpoke,zero]
    omega
  by_cases hasEar : (l,r)∈U.val
  · obtain ⟨V,hv,hmem,hraw⟩ := keep U ne hasEar
    exact ⟨V,hv,by rw [forEar V hmem,forEar U hasEar];omega⟩
  · by_cases single : (0,j)∉U.val ∧ deg j U=1
    · obtain ⟨V,hv,hmem,hraw⟩ := add U single.1 single.2
      refine ⟨V,hv,?_⟩
      rw [forEar V hmem]
      simp [score,single.1,single.2]
      omega
    · have big : score j U=(raw U:ℤ)+1 := by
        have nd : deg j U≠0 := fun x => hasEar ((ear U).mpr x)
        by_cases hit : (0,j)∈U.val
        · simp [score,hit]
        · have other : deg j U≠1 := fun x => single ⟨hit,x⟩
          simp [score,hit, show 2-deg j U=0 by omega]
      by_cases z : raw U=0
      · refine ⟨T,near_is_adj hl hj T U root (only_spokes U z),?_⟩
        rw [big,z,at_near hl hj T root (ear T)]
        decide
      · obtain ⟨V,hv,small⟩ := greedy U (by omega)
        refine ⟨V,hv,?_⟩
        rw [big]
        unfold score
        split_ifs <;> omega

end EarDistance
