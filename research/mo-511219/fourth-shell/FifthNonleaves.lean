import FourthNativeMedium

open Classical Finset SimpleGraph OMA.S_mo_511219 AssocFar AssocThird.Tree
namespace PolygonShell.Fifth

private theorem branch_lower {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (tree : G.IsTree) (cap : ∀v,G.degree v≤3) :
    2*((G.edgeFinset.card:ℤ)-branchCount G-2)≤twicePaths G := by
  classical
  let leaf (v : V) : ℤ:=if G.degree v=1 then 1 else 0
  have lo (u : V) : 1≤G.degree u:=G.degree_pos_iff_exists_adj u |>.mpr (tree.connected.preconnected.exists_adj_of_nontrivial u)
  have ll (u : V) : (G.degree u:ℤ)*leaf u=leaf u := by
    by_cases h : G.degree u=1 <;> simp [leaf,h]
  have deg (u : V) : (G.degree u:ℤ)=2+branch G u-leaf u := by
    have a:=lo u
    have b:=cap u
    unfold branch;dsimp only [leaf]
    interval_cases z : G.degree u <;> decide
  have sumD : (∑u,(G.degree u:ℤ))=2*(G.edgeFinset.card:ℤ) := by exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have sz : (G.edgeFinset.card:ℤ)+1=Fintype.card V:=by exact_mod_cast tree.card_edgeFinset
  have sb : ∑u,branch G u=(branchCount G:ℤ):=by simp [branch,branchCount]
  have leafNum : ∑u,leaf u=(branchCount G:ℤ)+2 := by
    have eq:=sum_congr (s₁:=(univ:Finset V)) rfl (fun u _=>deg u)
    simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sb,sumD] at eq
    linarith only [eq,sz]
  have fst : (∑u,∑_v∈G.neighborFinset u,leaf u)=∑u,leaf u := by
    simp only [sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul,ll]
  have snd : (∑u,∑v∈G.neighborFinset u,leaf v)=∑u,leaf u := by
    rw [←fst]
    simp_rw [neighborFinset_eq_filter,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl (fun u _=>sum_congr rfl (fun v _=>by simp only [G.adj_comm v u]))
  have one : (∑u,∑_v∈G.neighborFinset u,(1:ℤ))=2*(G.edgeFinset.card:ℤ) := by
    simpa only [sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul,mul_one] using sumD
  have lower : (∑u,∑v∈G.neighborFinset u,(1-leaf u-leaf v))≤twicePaths G := by
    apply sum_le_sum;intro u _
    apply sum_le_sum;intro v _
    have au:=lo u
    have bu:=cap u
    have av:=lo v
    have bv:=cap v
    dsimp [leaf]
    interval_cases a : G.degree u <;> interval_cases b : G.degree v <;> decide
  simp only [sum_sub_distrib,one,fst,snd,leafNum] at lower
  linarith

theorem native_path_lower {n : ℕ} (hn : 4≤n) (T : Tri n) :
    T.val.card≤tripleClass T 2+tripleClass T 3+2 := by
  classical
  let G:=AssocDual.graph T
  have : Nontrivial (AssocDual.Face T):=Fintype.one_lt_card_iff_nontrivial.mp (by rw [AssocDual.face_count (by omega : 3≤n) T];omega)
  have tree:=AssocDual.isTree (by omega : 3≤n) T
  have bound:=branch_lower G tree (AssocDual.subcubic T)
  rw [←count_three G tree] at bound
  have t3 : totalLayer G 3=2*tripleClass T 2:=by rw [AssocDual.tripleClass_eq];exact three_path_count G tree
  have b : branchCount G=tripleClass T 3:=(AssocDual.native_stars (by omega) T).symm
  have e : G.edgeFinset.card=T.val.card:=G.edgeFinset_card.trans (AssocDual.edge_count T)
  rw [t3,b,e] at bound
  omega
end PolygonShell.Fifth
#print axioms PolygonShell.Fifth.native_path_lower
