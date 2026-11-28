import OMAStatements.S_mo_331428

/-!
The source's universal assertion fails for x³(x−1). More generally, a real
quartic has the requested representation exactly when it has no triple root
together with a distinct simple root. The identity is checked on the actual
domain of its fractional-linear substitution. After extending the cleared
identity across a possible pole, the obstruction follows from the first and
third odd coefficients.

For ordered real roots we construct the transformation by rescaling the
coordinate (x-a)/(x-b), and handle two double roots by translation.
For a nonreal root pair we explicitly diagonalize one definite quadratic
and rotate to diagonalize the second one. The simultaneous-diagonalization
approach is described by Stanley Yao Xiao at https://mathoverflow.net/a/331434 .
Iosif Pinelis treats the real-root problem by matching pairs in
https://mathoverflow.net/a/331430 . The classification here includes all
multiplicities.
-/

namespace OMA.S_mo_331428

/-- The homogeneous transformed factors corresponding to four specified real roots. -/
def RootReducible (a b c d : ℝ) : Prop :=
  ∃ α β γ M₁ N₁ M₂ N₂ : ℝ, α-β*γ ≠ 0 ∧ ∀ t : ℝ,
    ((α*t+β)-a*(γ*t+1))*((α*t+β)-b*(γ*t+1))*
      ((α*t+β)-c*(γ*t+1))*((α*t+β)-d*(γ*t+1)) =
    (M₁+N₁*t^2)*(M₂+N₂*t^2)

private lemma extend_across_pole {γ : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, γ*t+1 ≠ 0 → f t=g t) : ∀ t, f t=g t := by
  by_cases hγ : γ=0
  · simpa [hγ] using h
  have eq := Continuous.ext_on (dense_compl_singleton (-1/γ)) hf hg (by
    intro t ht
    apply h
    intro he
    apply ht
    apply (eq_div_iff hγ).mpr
    linarith)
  exact congrFun eq

private lemma clear_roots (a b c d u v E : ℝ) (hv : v ≠ 0) :
    (u-a*v)*(u-b*v)*(u-c*v)*(u-d*v)=E ↔
    1*((u/v)^2+(-(a+b))*(u/v)+a*b)*((u/v)^2+(-(c+d))*(u/v)+c*d)=E/v^4 := by
  have f (j k : ℝ) : (u/v)^2+(-(j+k))*(u/v)+j*k=(u-j*v)*(u-k*v)/v^2 := by
    field_simp;ring
  rw [f,f,one_mul,div_mul_div_comm,show v^2*v^2=v^4 by ring,div_left_inj' (pow_ne_zero _ hv)]
  ring_nf

theorem rootReducible_iff (a b c d : ℝ) :
    RootReducible a b c d ↔ ReducibleQuartic 1 (-(a+b)) (a*b) (-(c+d)) (c*d) := by
  constructor
  · rintro ⟨α,β,γ,M,N,U,V,hd,h⟩
    refine ⟨α,β,γ,M,N,U,V,hd,?_⟩
    intro t ht
    exact (clear_roots _ _ _ _ _ _ _ ht).mp (h t)
  · rintro ⟨α,β,γ,M,N,U,V,hd,h⟩
    refine ⟨α,β,γ,M,N,U,V,hd,?_⟩
    apply extend_across_pole (γ:=γ) (by fun_prop) (by fun_prop)
    intro t ht
    exact (clear_roots _ _ _ _ _ _ _ ht).mpr (h t ht)

/-- An even homogeneous quartic cannot have a triple root and a distinct simple root. -/
theorem not_rootReducible_triple (a b : ℝ) (hab : a ≠ b) : ¬RootReducible a a a b := by
  rintro ⟨α,β,γ,M,N,U,V,hd,h⟩
  let A := α-a*γ
  let B := β-a
  let C := α-b*γ
  let D := β-b
  have det : A*D-B*C ≠ 0 := by
    have e : A*D-B*C=(a-b)*(α-β*γ) := by dsimp [A,B,C,D];ring
    rw [e];exact mul_ne_zero (sub_ne_zero.mpr hab) hd
  have e (t : ℝ) : (A*t+B)^3*(C*t+D) = (M+N*t^2)*(U+V*t^2) := by
    dsimp [A,B,C,D]
    linear_combination h t
  have e₁ : B^2*(3*A*D+B*C)=0 := by
    linear_combination (8*(e 1-e (-1))-(e 2-e (-2)))/12
  have e₃ : A^2*(A*D+3*B*C)=0 := by
    linear_combination ((e 2-e (-2))-2*(e 1-e (-1)))/12
  by_cases hA : A=0
  · rw [hA] at e₁ det
    by_cases hB : B=0
    · simp [hB] at det
    · have hBC := (mul_eq_zero.mp e₁).resolve_left (pow_ne_zero _ hB)
      apply det;linear_combination -hBC
  by_cases hB : B=0
  · rw [hB] at e₃ det
    have hAD := (mul_eq_zero.mp e₃).resolve_left (pow_ne_zero _ hA)
    apply det;linear_combination hAD
  have h₁ := (mul_eq_zero.mp e₁).resolve_left (pow_ne_zero _ hB)
  have h₃ := (mul_eq_zero.mp e₃).resolve_left (pow_ne_zero _ hA)
  apply det;linear_combination (h₁-h₃)/2

end OMA.S_mo_331428

namespace OMA.S_mo_331428

private lemma roots_of_diagonal_pairs (a b c d α β γ : ℝ) (hdet : α-β*γ ≠ 0)
    (hab : (α-a*γ)*(β-b)+(α-b*γ)*(β-a)=0)
    (hcd : (α-c*γ)*(β-d)+(α-d*γ)*(β-c)=0) : RootReducible a b c d := by
  refine ⟨α,β,γ,(β-a)*(β-b),(α-a*γ)*(α-b*γ),(β-c)*(β-d),(α-c*γ)*(α-d*γ),hdet,?_⟩
  intro t
  have e (i j : ℝ) (h : (α-i*γ)*(β-j)+(α-j*γ)*(β-i)=0) :
      (α*t+β-i*(γ*t+1))*(α*t+β-j*(γ*t+1)) = (β-i)*(β-j)+(α-i*γ)*(α-j*γ)*t^2 := by
    linear_combination t*h
  rw [mul_assoc (_*_) _ _,e a b hab,e c d hcd]

/-- Pair two single roots by a fractional-linear substitution. The positive quantity is
the product of the coordinates of the other two roots in the chart (x-a)/(x-b). -/
private theorem roots_of_positive_ratio (a b c d : ℝ) (hab : a ≠ b)
    (hpos : 0 < ((a-c)*(a-d))/((b-c)*(b-d))) : RootReducible a b c d := by
  let s := Real.sqrt (((a-c)*(a-d))/((b-c)*(b-d)))
  have hs : 0<s := Real.sqrt_pos.mpr hpos
  have hden : (b-c)*(b-d) ≠ 0 := fun h => by simp [h] at hpos
  have hsq : s^2*((b-c)*(b-d))=(a-c)*(a-d) := by
    rw [show s^2 = ((a-c)*(a-d))/((b-c)*(b-d)) from Real.sq_sqrt hpos.le,div_mul_cancel₀ _ hden]
  have hn : s+1 ≠ 0 := by linarith
  let α := (b*s-a)/(s+1)
  let β := (b*s+a)/(s+1)
  let γ := (s-1)/(s+1)
  apply roots_of_diagonal_pairs a b c d α β γ
  · have eq : α-β*γ = (2*s*(b-a))/(s+1)^2 := by dsimp [α,β,γ]; field_simp;ring
    rw [eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hs.ne') (sub_ne_zero.mpr hab.symm)) (pow_ne_zero _ hn)
  · dsimp [α,β,γ];field_simp;ring
  · dsimp [α,β,γ];field_simp;linear_combination 2*hsq

private theorem two_double_roots (a b : ℝ) : RootReducible a a b b := by
  refine ⟨1,(a+b)/2,0,-((a-b)/2)^2,1,-((a-b)/2)^2,1,by norm_num,?_⟩
  intro t
  ring

private theorem root_permute {a b c d e f g h : ℝ}
    (eq : ∀ U V : ℝ, (U-a*V)*(U-b*V)*(U-c*V)*(U-d*V) =
      (U-e*V)*(U-f*V)*(U-g*V)*(U-h*V)) :
    RootReducible a b c d ↔ RootReducible e f g h := by
  constructor <;> rintro ⟨α,β,γ,M,N,U,V,hd,hv⟩ <;> refine ⟨α,β,γ,M,N,U,V,hd,?_⟩ <;>
    intro t
  · rw [← eq];exact hv t
  · rw [eq];exact hv t

/-- The exact classification when all four roots are real and ordered: a triple root
with a different fourth root is the only obstruction. -/
theorem ordered_real_roots (a b c d : ℝ) (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ d) :
    RootReducible a b c d ↔ (a<c ∧ b<d) ∨ a=d := by
  constructor
  · intro h
    by_cases had : a=d
    · exact Or.inr had
    left
    constructor
    · by_contra! hca
      have hba : b=a := by linarith
      have hca' : c=a := by linarith
      subst b;subst c;exact not_rootReducible_triple _ _ had h
    · by_contra! hdb
      have hcb : c=b := by linarith
      have hdb' : d=b := by linarith
      subst c;subst d
      have hh : RootReducible b b b a := (root_permute (a:=a) (b:=b) (c:=b) (d:=b) (by intros;ring)).mp h
      exact not_rootReducible_triple _ _ (Ne.symm had) hh
  · rintro (⟨hac,hbd⟩|had)
    · rcases h₁.eq_or_lt with eab|hab
      · subst b
        rcases h₃.eq_or_lt with ecd|hcd
        · subst d;exact two_double_roots a c
        · have h' : RootReducible c d a a := roots_of_positive_ratio _ _ _ _ hcd.ne
            (div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith)))
          exact (root_permute (by intros;ring)).mp h'
      · rcases h₂.eq_or_lt with ebc|hbc
        · subst c
          have h' : RootReducible a d b b := roots_of_positive_ratio _ _ _ _ (by linarith)
            (div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith)))
          exact (root_permute (by intros;ring)).mp h'
        · exact roots_of_positive_ratio _ _ _ _ hab.ne
            (div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
              (mul_pos_of_neg_of_neg (by linarith) (by linarith)))
    · have hb : b=a := by linarith
      have hc : c=a := by linarith
      subst b;subst c;subst d;exact two_double_roots _ _

end OMA.S_mo_331428
namespace OMA.S_mo_331428

private lemma exists_rotation (K J : ℝ) : ∃ t : ℝ, K*(1-t^2)+2*J*t=0 := by
  by_cases hK : K=0
  · exact ⟨0,by simp [hK]⟩
  let s := Real.sqrt (J^2+K^2)
  have hsq : s^2=J^2+K^2 := Real.sq_sqrt (by positivity)
  refine ⟨(J+s)/K,?_⟩
  field_simp
  linear_combination -hsq

private lemma cleared_quadratic (u v p q : ℝ) (hv : v≠0) :
    (u/v)^2+p*(u/v)+q=(u^2+p*u*v+q*v^2)/v^2 := by field_simp

private lemma scaled_pair (a n₁ m₁ n₂ m₂ t v : ℝ) (hv : v≠0) :
    a*((m₁+n₁*t^2)/v^2)*((m₂+n₂*t^2)/v^2)=
      ((a*m₁+a*n₁*t^2)*(m₂+n₂*t^2))/v^4 := by field_simp

private lemma reducible_of_diagonal (a p₁ q₁ p₂ q₂ α β γ : ℝ) (hdet : α-β*γ ≠ 0)
    (h₁ : 2*α*β+p₁*(α+β*γ)+2*q₁*γ=0)
    (h₂ : 2*α*β+p₂*(α+β*γ)+2*q₂*γ=0) : ReducibleQuartic a p₁ q₁ p₂ q₂ := by
  let m (p q : ℝ) := β^2+p*β+q
  let n (p q : ℝ) := α^2+p*α*γ+q*γ^2
  have diag (t p q : ℝ) (h : 2*α*β+p*(α+β*γ)+2*q*γ=0) :
      (α*t+β)^2+p*(α*t+β)*(γ*t+1)+q*(γ*t+1)^2=m p q+n p q*t^2 := by
    dsimp [m,n];linear_combination t*h
  refine ⟨α,β,γ,a*m p₁ q₁,a*n p₁ q₁,m p₂ q₂,n p₂ q₂,hdet,?_⟩
  intro t ht; dsimp only
  rw [cleared_quadratic _ _ _ _ ht,cleared_quadratic _ _ _ _ ht,diag _ _ _ h₁,diag _ _ _ h₂]
  exact scaled_pair _ _ _ _ _ _ _ ht

/-- If the first real quadratic factor has no real root, a rotation after a real affine
change of coordinate diagonalizes both factors. -/
theorem reducible_of_negative_discriminant (a p₁ q₁ p₂ q₂ : ℝ) (hneg : p₁^2-4*q₁<0) :
    ReducibleQuartic a p₁ q₁ p₂ q₂ := by
  let h := -p₁/2
  let b := Real.sqrt (q₁-h^2)
  have hpos : 0 < q₁-h^2 := by dsimp [h];nlinarith
  have hb : 0 < b := Real.sqrt_pos.mpr hpos
  have hb₂ : b^2=q₁-h^2 := Real.sq_sqrt hpos.le
  obtain ⟨γ,hγ⟩ := exists_rotation (b*(2*h+p₂)) (h^2+p₂*h+q₂-b^2)
  let α := h*γ+b
  let β := h-b*γ
  have cross (p q : ℝ) : 2*α*β+p*(α+β*γ)+2*q*γ =
      (b*(2*h+p))*(1-γ^2)+2*(h^2+p*h+q-b^2)*γ := by dsimp [α,β];ring
  apply reducible_of_diagonal a p₁ q₁ p₂ q₂ α β γ
  · have he : α-β*γ=b*(1+γ^2) := by dsimp [α,β];ring
    rw [he]; positivity
  · rw [cross,hb₂];dsimp [h];ring
  · rw [cross];exact hγ

theorem reducible_swap_factors (a p₁ q₁ p₂ q₂ : ℝ) :
    ReducibleQuartic a p₁ q₁ p₂ q₂ ↔ ReducibleQuartic a p₂ q₂ p₁ q₁ := by
  constructor <;> rintro ⟨α,β,γ,M,N,U,V,hd,h⟩ <;> refine ⟨α,β,γ,M,N,U,V,hd,?_⟩ <;>
    intro t ht <;> simpa only [mul_right_comm a] using h t ht

end OMA.S_mo_331428
namespace OMA.S_mo_331428

private lemma scale_quartic {a p q s t : ℝ} (k : ℝ) (h : ReducibleQuartic a p q s t) :
    ReducibleQuartic (k*a) p q s t := by
  obtain ⟨α,β,γ,M,N,U,V,hd,he⟩ := h
  refine ⟨α,β,γ,k*M,k*N,U,V,hd,?_⟩
  intro y hy
  let x := (α*y+β)/(γ*y+1)
  change (k*a)*(x^2+p*x+q)*(x^2+s*x+t)=_
  have e : a*(x^2+p*x+q)*(x^2+s*x+t)=_ := he y hy
  calc
    _ = k*(a*(x^2+p*x+q)*(x^2+s*x+t)) := by ring
    _ = _ := by rw [e];ring

private lemma shape_to_roots (p q s t a b c d : ℝ)
    (h : ∀ x : ℝ, (x^2+p*x+q)*(x^2+s*x+t)=(x-a)*(x-b)*(x-c)*(x-d)) :
    ReducibleQuartic 1 p q s t ↔ RootReducible a b c d := by
  rw [rootReducible_iff]
  have hh (x : ℝ) : (x^2+p*x+q)*(x^2+s*x+t)=
      (x^2+(-(a+b))*x+a*b)*(x^2+(-(c+d))*x+c*d) := by linear_combination h x
  constructor <;> rintro ⟨α,β,γ,M,N,U,V,hd,he⟩ <;> refine ⟨α,β,γ,M,N,U,V,hd,?_⟩ <;>
    intro y hy <;> have f := he y hy
  · dsimp only at f ⊢;simp only [one_mul] at f ⊢;rwa [hh] at f
  · dsimp only at f ⊢;simp only [one_mul] at f ⊢;rwa [hh]

private lemma factor_quadratic {p q : ℝ} (h : 0 ≤ p^2-4*q) :
    ∃ a b : ℝ, ∀ x : ℝ, x^2+p*x+q=(x-a)*(x-b) := by
  let s := Real.sqrt (p^2-4*q)
  have hs : s^2=p^2-4*q := Real.sq_sqrt h
  refine ⟨(-p-s)/2,(-p+s)/2,?_⟩
  intro x;linear_combination hs/4

private lemma list_length_four {l : List ℝ} (hl : l.length=4) : ∃ a b c d, l=[a,b,c,d] := by
  rcases l with _|⟨a,l⟩; · simp at hl
  rcases l with _|⟨b,l⟩; · simp at hl
  rcases l with _|⟨c,l⟩; · simp at hl
  rcases l with _|⟨d,l⟩; · simp at hl
  simp at hl;subst l;exact ⟨a,b,c,d,rfl⟩

private lemma order_four (a b c d : ℝ) : ∃ A B C D : ℝ, A≤B ∧ B≤C ∧ C≤D ∧
    ∀ x : ℝ, (x-a)*(x-b)*(x-c)*(x-d)=(x-A)*(x-B)*(x-C)*(x-D) := by
  let bag : Multiset ℝ := ([a,b,c,d] : List ℝ)
  let l := bag.sort (· ≤ ·)
  have len : l.length=4 := by simp [l,bag]
  obtain ⟨A,B,C,D,hl⟩ := list_length_four len
  have sort : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort ..
  rw [hl] at sort
  simp at sort
  refine ⟨A,B,C,D,by tauto,by tauto,by tauto,?_⟩
  have e : (([A,B,C,D]:List ℝ) : Multiset ℝ) = bag := hl ▸ Multiset.sort_eq bag (· ≤ ·)
  intro x
  have he := congrArg (fun u : Multiset ℝ => (u.map (x-·)).prod) e
  simpa [bag,mul_assoc] using he.symm

/-- For an arbitrary real quartic in the form asked in the question, a nonconstant
fractional-linear reduction exists if and only if the monic quartic is not the
product of a triple real root and a different simple real root. -/
theorem exact_criterion (A p q s t : ℝ) (hA : A≠0) :
    ReducibleQuartic A p q s t ↔ ¬∃ a b : ℝ, a≠b ∧
      ∀ x : ℝ, (x^2+p*x+q)*(x^2+s*x+t)=(x-a)^3*(x-b) := by
  constructor
  · rintro h ⟨a,b,hab,he⟩
    have hm : ReducibleQuartic 1 p q s t := by simpa [hA] using scale_quartic A⁻¹ h
    apply not_rootReducible_triple a b hab
    apply (shape_to_roots p q s t a a a b (by intro x;linear_combination he x)).mp hm
  · intro h
    by_cases h₁ : p^2-4*q<0
    · exact reducible_of_negative_discriminant _ _ _ _ _ h₁
    by_cases h₂ : s^2-4*t<0
    · exact (reducible_swap_factors ..).mpr (reducible_of_negative_discriminant _ _ _ _ _ h₂)
    obtain ⟨a,b,hab⟩ := factor_quadratic (not_lt.mp h₁)
    obtain ⟨c,d,hcd⟩ := factor_quadratic (not_lt.mp h₂)
    obtain ⟨a',b',c',d',h₁',h₂',h₃',hsort⟩ := order_four a b c d
    have shape (x : ℝ) : (x^2+p*x+q)*(x^2+s*x+t)=(x-a')*(x-b')*(x-c')*(x-d') := by
      rw [hab,hcd,← hsort];ring
    have good : (a'<c' ∧ b'<d') ∨ a'=d' := by
      by_contra! bad
      have had : a'≠d' := bad.2
      by_cases hac : a'<c'
      · have hdb := bad.1 hac
        have ec : c'=b' := by linarith
        have ed : d'=b' := by linarith
        apply h
        refine ⟨b',a',by linarith,?_⟩
        intro x;rw [shape,ed,ec];ring
      · have eb : b'=a' := by linarith
        have ec : c'=a' := by linarith
        apply h
        refine ⟨a',d',had,?_⟩
        intro x;rw [shape,ec,eb];ring
    have hm := (shape_to_roots _ _ _ _ _ _ _ _ shape).mpr
      ((ordered_real_roots _ _ _ _ h₁' h₂' h₃').mpr good)
    simpa using scale_quartic A hm

end OMA.S_mo_331428

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331428.main) := by
  intro hall
  have h := (OMA.S_mo_331428.exact_criterion 1 0 0 (-1) 0 one_ne_zero).mp
    (hall 1 0 0 (-1) 0 one_ne_zero)
  exact h ⟨0,1,zero_ne_one,by intro x;ring⟩
