import OMAStatements.S_mo_481469
namespace OMA.S_mo_481469
private noncomputable def pack (u v : Pair) (w : ℂ) : X :=
  (u,⟨(v,WithLp.toLp 1 ((v.1+v.2)/2,w)),rfl⟩)
private def last (x : X) : ℂ := (WithLp.ofLp x.2.val.2).2
private lemma eta (x : X) : pack x.1 x.2.val.1 (last x)=x := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  apply (WithLp.ofLp_injective 1)
  exact Prod.ext x.2.property.symm rfl

private lemma pack_add (u v u' v' : Pair) (w w' : ℂ) :
    pack u v w+pack u' v' w'=pack (u+u') (v+v') (w+w') := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  apply (WithLp.ofLp_injective 1)
  refine Prod.ext ?_ ?_
  swap
  · rfl
  change (v.1+v.2)/2+(v'.1+v'.2)/2=(v.1+v'.1+(v.2+v'.2))/2
  ring

private lemma pack_smul (c : ℂ) (u v : Pair) (w : ℂ) :
    c • pack u v w=pack (c • u) (c • v) (c*w) := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  apply (WithLp.ofLp_injective 1)
  refine Prod.ext ?_ ?_
  swap
  · rfl
  change c*((v.1+v.2)/2)=(c*v.1+c*v.2)/2;ring

private lemma pack_norm (u v : Pair) (w : ℂ) :
    ‖pack u v w‖=max ‖u‖ (max ‖v‖ (‖(v.1+v.2)/2‖+‖w‖)) := by
  change max ‖u‖ (max ‖v‖ ‖WithLp.toLp 1 ((v.1+v.2)/2,w)‖)=_
  rw [WithLp.prod_norm_eq_of_L1];rfl

private noncomputable def chart : (Pair × (Pair × ℂ)) ≃ₗ[ℂ] X where
  toFun x := pack x.1 x.2.1 x.2.2
  invFun x := (x.1,x.2.val.1,last x)
  left_inv _ := rfl
  right_inv := eta
  map_add' _ _ := (pack_add _ _ _ _ _ _).symm
  map_smul' _ _ := (pack_smul _ _ _ _).symm

private lemma model_dim : Module.finrank ℂ X=5 := by
  rw [←chart.finrank_eq]
  simp [Module.finrank_prod,Pair]

private lemma complete_model : CompleteSpace X := FiniteDimensional.complete ℂ X

private def firstCoord (u : Pair) : Pair := (u.1,0)
private noncomputable def a : Op := LinearMap.toContinuousLinearMap
  ({ toFun := fun x : X => pack 0 x.1 0
     map_add' := fun x y => by rw [pack_add];simp
     map_smul' := fun c x => by rw [pack_smul];simp } : X →ₗ[ℂ] X)
private noncomputable def g : Op := LinearMap.toContinuousLinearMap
  ({ toFun := fun x : X => pack x.2.val.1 0 0
     map_add' := fun x y => by rw [pack_add];simp
     map_smul' := fun c x => by rw [pack_smul];simp } : X →ₗ[ℂ] X)
private noncomputable def b : Op := LinearMap.toContinuousLinearMap
  ({ toFun := fun x : X => pack (firstCoord x.1) 0 0
     map_add' := fun x y => by rw [pack_add];simp [firstCoord]
     map_smul' := fun c x => by rw [pack_smul];simp [firstCoord] } : X →ₗ[ℂ] X)
private lemma a_apply (u v : Pair) (w : ℂ) : a (pack u v w)=pack 0 u 0 := rfl
private lemma g_apply (u v : Pair) (w : ℂ) : g (pack u v w)=pack v 0 0 := rfl
private lemma b_apply (u v : Pair) (w : ℂ) : b (pack u v w)=pack (firstCoord u) 0 0 := rfl

private lemma avg_le (v : Pair) : ‖(v.1+v.2)/2‖≤‖v‖ := by
  rw [norm_div, show ‖(2:ℂ)‖=2 by norm_num]
  change ‖v.1+v.2‖/2 ≤ max ‖v.1‖ ‖v.2‖
  linarith [norm_add_le v.1 v.2,le_max_left ‖v.1‖ ‖v.2‖,le_max_right ‖v.1‖ ‖v.2‖]

private lemma contract : ‖a‖≤1 ∧ ‖g‖≤1 := by
  constructor <;> apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one <;> intro x <;>
    obtain ⟨⟨u,v,w⟩,rfl⟩ := chart.surjective x
  · change ‖a (pack u v w)‖≤1*‖pack u v w‖
    rw [a_apply,pack_norm,pack_norm]
    simp only [norm_zero,add_zero,one_mul,max_eq_left (avg_le u),max_eq_right (norm_nonneg u)]
    exact le_max_left _ _
  · change ‖g (pack u v w)‖≤1*‖pack u v w‖
    rw [g_apply,pack_norm,pack_norm]
    simp [norm_nonneg]

end OMA.S_mo_481469
namespace OMA.S_mo_481469
private lemma phase_exp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (P : A) (hP : P*P=P) (z : ℂ) :
    NormedSpace.exp (z • P)=1+(Complex.exp z-1) • P := by
  have hp (n : ℕ) : P^(n+1)=P := by
    induction n with
    | zero => simp
    | succ n h => rw [pow_succ _ (n+1),h,hP]
  have h := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const P).add
    (hasSum_ite_eq (0:ℕ) (1-P))
  have e := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • P)
  have eq := e.unique (h.congr_fun (by
    intro n
    cases n with
    | zero => simp
    | succ n => simp [smul_pow,hp,smul_smul]))
  rw [←Complex.exp_eq_exp_ℂ] at eq
  rw [eq,sub_smul,one_smul]
  abel
end OMA.S_mo_481469
namespace OMA.S_mo_481469
private lemma op_eq {T U : Op} (h : ∀ u v w, T (pack u v w)=U (pack u v w)) : T=U := by
  apply ContinuousLinearMap.ext
  intro x
  rw [←eta x];exact h _ _ _
private lemma herm_of_phase (P : Op) (hP : P*P=P)
    (h : ∀ (c : ℂ), ‖c‖=1 → ∀ u v w,
      ‖pack u v w+(c-1) • P (pack u v w)‖=‖pack u v w‖) : herm P := by
  let := complete_model
  intro t
  rw [phaseNorm,phase_exp P hP]
  let c := Complex.exp ((t:ℂ)*Complex.I)
  have hc : ‖c‖=1 := by simp [c,Complex.norm_exp]
  let F : Op := 1+(c-1) • P
  change ‖F‖=1
  have hf (u v : Pair) (w : ℂ) : ‖F (pack u v w)‖=‖pack u v w‖ := h c hc u v w
  apply le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by rw [←eta x,one_mul];exact (hf _ _ _).le))
  have hle := F.le_opNorm (pack 0 0 1)
  rw [hf,pack_norm] at hle
  norm_num at hle
  exact hle
private lemma join_smul (c : ℂ) (u : Pair) : u+(c-1) • u=c • u := by
  rw [sub_smul,one_smul];abel
private lemma first_join (c : ℂ) (u : Pair) :
    u+(c-1) • firstCoord u=(c*u.1,u.2) := by
  apply Prod.ext
  · change u.1+(c-1)*u.1=c*u.1;ring
  · change u.2+(c-1)*0=u.2;ring
private lemma first_first (u : Pair) : firstCoord (firstCoord u)=firstCoord u := rfl
private lemma phase_data : mp a g ∧ herm b := by
  have aga : a*g*a=a := op_eq (by intros;rfl)
  have gag : g*a*g=g := op_eq (by intros;rfl)
  have ha : herm (a*g) := by
    apply herm_of_phase _ (op_eq (by intros;rfl))
    intro c hc u v w
    change ‖pack u v w+(c-1) • pack 0 v 0‖=_
    rw [pack_smul,pack_add];simp only [smul_zero,add_zero,mul_zero,join_smul,pack_norm,norm_smul,hc,one_mul]
    change max _ (max _ (‖(c*v.1+c*v.2)/2‖+_))=_
    rw [show (c*v.1+c*v.2)/2=c*((v.1+v.2)/2) by ring,norm_mul,hc,one_mul]
  have hg : herm (g*a) := by
    apply herm_of_phase _ (op_eq (by intros;rfl))
    intro c hc u v w
    change ‖pack u v w+(c-1) • pack u 0 0‖=_
    rw [pack_smul,pack_add];simp only [smul_zero,add_zero,mul_zero,join_smul,pack_norm,norm_smul,hc,one_mul]
  refine ⟨⟨aga,gag,ha,hg,contract⟩,?_⟩
  apply herm_of_phase _ (op_eq (by intros;rfl))
  intro c hc u v w
  change ‖pack u v w+(c-1) • pack (firstCoord u) 0 0‖=_
  rw [pack_smul,pack_add];simp only [smul_zero,add_zero,mul_zero,first_join,pack_norm]
  simp only [Prod.norm_def,norm_mul,hc,one_mul]

private lemma phase_failure : 2 ≤ phaseNorm (a*b*g) Real.pi := by
  let := complete_model
  rw [phaseNorm,phase_exp _ (op_eq (by intros;rfl)),Complex.exp_pi_mul_I]
  let F : Op := 1+((-1:ℂ)-1) • (a*b*g)
  have hle := F.le_opNorm (pack 0 (1,-1) 1)
  change ‖pack 0 (1,-1) 1+((-1:ℂ)-1) • pack 0 (1,0) 0‖ ≤ ‖F‖*‖pack 0 (1,-1) 1‖ at hle
  rw [pack_smul,pack_add,pack_norm,pack_norm] at hle
  norm_num [Prod.norm_def, Prod.smul_fst, Prod.smul_snd] at hle
  exact hle
end OMA.S_mo_481469
namespace OMA.S_mo_481469
private theorem solution : type_of% @main := by
  let := complete_model
  obtain ⟨hm,hb⟩ := phase_data
  refine ⟨inferInstance,inferInstance,model_dim,a,g,b,hm,hb,?_,phase_failure⟩
  intro he
  have h := he Real.pi
  linarith [phase_failure]
end OMA.S_mo_481469
theorem OMA.solution : type_of% @OMA.S_mo_481469.main := OMA.S_mo_481469.solution
