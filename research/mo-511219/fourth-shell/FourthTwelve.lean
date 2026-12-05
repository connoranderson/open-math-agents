import FourthThirteen
import FifthLeafBudget
import FifthBipartite
import FifthExactAssembly
import FourthNineScalar

open Classical Finset OMA.S_mo_511219 AssocFar
namespace PolygonShell.Fifth

theorem native_nine {n : ℕ} (hn : 4≤n) (T : Tri n) (d : T.val.card=9) :
    s n T 3*s n T 5<s n T 4^2 := by
  let a:=(conflictPairs T).card
  let b:=tripleClass T 3
  let w:=tripleClass T 2
  let f:=fourPaths T
  let p:=connectedClass T 5 4
  let e:=totalE T
  let z:=totalZ T
  have h3 : 3≤n:=by omega
  have tree:=dual_tree_budget h3 T (by omega)
  have ha : a=8+b := by simpa only [d] using tree.pairs
  have hb : 2*b≤8 := by simpa only [d] using tree.stars
  have hw : w≤7+3*b := by simpa only [d] using tree.paths
  have lw : 9≤w+b+2:=d ▸ native_path_lower hn T
  have lb : 9+b≤w+4:=d ▸ native_leaf_lower hn T
  have ep : p+f+w+a≤(9:ℕ).choose 2:=d ▸ fifth_endpoint_budget h3 T
  have odd : 4*(9+w+p)≤100 := by simpa only [d,show ((9:ℕ)+1)^2=100 by decide,w,p] using fifth_odd_budget h3 T
  have grow : f≤2*w:=tree.extensions
  have chain : b=0 → f≤w:=tree.chain
  have shape : f≤(9:ℕ).choose 4:=d ▸ four_paths_small T
  have cap : f≤AssocThird.Small.pathCap 9 b w := by
    unfold AssocThird.Small.pathCap AssocThird.Small.adjacent
    change f ≤ min _ (min (if b=0 then w else 2*w) ((9:ℕ).choose 2-(8+b)-w))
    rw [←ha];refine le_min shape (le_min ?_ (by omega));split <;> omega
  have forks:=four_forks_le h3 T
  have double:=double_forks_le h3 T
  change connectedClass T 4 4≤6*b at forks
  change connectedClass T 5 6≤b at double
  have zl : -6*(b:ℤ)≤z := by have h:=totalZ_lower h3 T;change -(connectedClass T 4 4:ℤ)≤z at h;omega
  have exact3 : (s n T 3:ℤ)=AssocFourth.Small.third 9 a e:=d ▸ shell_three_exact h3 T (by omega)
  have exact4 : (s n T 4:ℤ)=AssocFourth.Small.fourth 9 a b w e+z:=d ▸ shell_four_exact h3 T (by omega)
  have bound :=shell_five_refined h3 T (by omega : 5≤T.val.card)
  rw [d] at bound
  change (s n T 5:ℤ)≤_+_+_+_+_+_+5*f+connectedClass T 4 4+
    (((a:ℤ)-2)*e)+7*b+14*p+2*connectedClass T 5 6 at bound
  have upper : (s n T 5:ℤ)≤AssocFourth.Small.fifth 9 a b w 0 e-6*(b:ℤ)+5*f+14*p+4*z := by
    unfold AssocFourth.Small.fifth
    change (s n T 5:ℤ)≤((9:ℕ).choose 5:ℤ)+(((9:ℕ)-2).choose 3:ℤ)*a+(((9:ℕ)-3).choose 2:ℤ)*e+
      ((9:ℤ)-4)*((a.choose 2:ℤ)-w-3*b)+((9:ℤ)-3)*(2*(w:ℤ)-e)+((9:ℤ)-5)*z+
      5*f+connectedClass T 4 4+(((a:ℤ)-2)*e)+7*b+14*p+2*connectedClass T 5 6 at bound
    have l : (connectedClass T 4 4:ℤ)≤6*b:=by exact_mod_cast forks
    have m : (connectedClass T 5 6:ℤ)≤b:=by exact_mod_cast double
    norm_num at bound ⊢
    linarith only [bound,l,m]
  rw [ha] at exact3 exact4 ep upper
  have res:=AssocFourth.Nine.strict b w f p e z (s n T 3) (s n T 4) (s n T 5)
    hb hw lw lb ep odd cap (five_paths_le h3 T) (fifth_chain h3 T) (sum_E_lower h3 T) (sum_E_bounds h3 T).2
    zl (sum_quartic_bound h3 T) (by positivity) exact3 exact4 upper
  exact_mod_cast res

theorem fourth_from_twelve {n : ℕ} (hn : 12≤n) (T : Tri n) :
    s n T 3*s n T 5<s n T 4^2 := by
  by_cases big : 13≤n
  · exact fourth_from_thirteen big T
  · have sz:=AssocEnum.size_tri (by omega : 2≤n) T
    exact native_nine (by omega) T (by omega)
end PolygonShell.Fifth
#print axioms PolygonShell.Fifth.fourth_from_twelve
