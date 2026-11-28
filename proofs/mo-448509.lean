import OMAStatements.S_mo_448509
namespace OMA.S_mo_448509
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mem_cand {A B : Mat ι} {p : Equiv.Perm ι} : p∈cand A B ↔
    ∀ i j,freq A (A i j)=1 → B (p i) (p j)=A i j := by
  classical
  simp [cand]

private lemma deficit (A : Mat ι) :
    (Fintype.card ι)^2-(Fintype.card ι-(free A).card)^2 ≤
      2*((Fintype.card ι)^2-(labels A).card) := by
  classical
  let S := (labels A).filter (fun v => freq A v=1)
  let T := (univ : Finset (ι×ι)).filter (fun p => freq A (entry A p)=1)
  let V := (free A)ᶜ
  have hsum : ∑ v ∈ labels A, freq A v=(Fintype.card ι)^2 := by
    simpa [labels,freq,pow_two] using (Finset.card_eq_sum_card_image (entry A) univ).symm
  have hf (v : ℕ) (hv : v ∈ labels A) : 0<freq A v := by
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp hv
    exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  have hineq : 2*(labels A).card ≤ (Fintype.card ι)^2+S.card := by
    have h := Finset.sum_le_sum (s:=labels A) (f:=fun _ => 2) (g:=fun v => freq A v + if freq A v=1 then 1 else 0)
      (fun v hv => by have hp:=hf v hv;split_ifs <;> omega)
    simpa [Finset.sum_add_distrib,hsum,Finset.sum_boole,S,mul_comm] using h
  have him : T.image (entry A)=S := by
    ext v;constructor
    · rintro hv
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),(Finset.mem_filter.mp hp).2⟩
    · intro hv
      obtain ⟨hv,hh⟩ := Finset.mem_filter.mp hv
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
  have hsub : T ⊆ V ×ˢ V := by
    rintro ⟨i,j⟩ h
    have h' : freq A (A i j)=1 := (Finset.mem_filter.mp h).2
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_compl.mpr (fun hi => ((Finset.mem_filter.mp hi).2 j).1 h')
    · exact Finset.mem_compl.mpr (fun hj => ((Finset.mem_filter.mp hj).2 i).2 h')
  have hlt : S.card ≤ (Fintype.card ι-(free A).card)^2 := by
    calc
      _ ≤ T.card := by rw [←him];exact Finset.card_image_le
      _ ≤ (V ×ˢ V).card := Finset.card_le_card hsub
      _ = _ := by simp [V,pow_two,Finset.card_compl]
  omega

private lemma similar_cand (A B : Mat ι) :
    similar A B ↔ ∃ p ∈ cand A B, ∀ i j,B (p i) (p j)=A i j := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p,mem_cand.mpr (fun i j _ => h i j),h⟩
  · rintro ⟨p,_,h⟩;exact ⟨p,h⟩

private lemma agree_forced {A B : Mat ι} (hist : ∀ v,freq A v=freq B v)
    {p q : Equiv.Perm ι} (hp : p ∈ cand A B) (hq : q ∈ cand A B)
    {i : ι} (hi : i ∉ free A) : p i=q i := by
  classical
  have atPos {i j : ι} (h : freq A (A i j)=1) : (p i,p j)=(q i,q j) := by
    apply (Finset.card_le_one_iff (s:=univ.filter (fun x => entry B x=A i j))).mp
      (show freq B (A i j)≤1 by rw [←hist,h])
    · exact Finset.mem_filter.mpr ⟨mem_univ _,mem_cand.mp hp i j h⟩
    · exact Finset.mem_filter.mpr ⟨mem_univ _,mem_cand.mp hq i j h⟩
  by_contra hn
  apply hi
  refine Finset.mem_filter.mpr ⟨mem_univ _,?_⟩
  intro j
  exact ⟨fun h => hn (congrArg Prod.fst (atPos h)),fun h => hn (congrArg Prod.snd (atPos h))⟩

private lemma complete_cand {A B : Mat ι} (hist : ∀ v,freq A v=freq B v)
    {p : Equiv.Perm ι} (hp : p ∈ cand A B) (q : Equiv.Perm ι) :
    q ∈ cand A B ↔ ∀ i ∉ free A,q i=p i := by
  refine ⟨fun h _ hi => agree_forced hist h hp hi,?_⟩
  intro h
  apply mem_cand.mpr
  intro i j hv
  have hi : i ∉ free A := fun hh => ((Finset.mem_filter.mp hh).2 j).1 hv
  have hj : j ∉ free A := fun hh => ((Finset.mem_filter.mp hh).2 i).2 hv
  rw [h i hi,h j hj]
  exact mem_cand.mp hp i j hv

private lemma candidate_size (A B : Mat ι) (hist : ∀ v,freq A v=freq B v)
    {p : Equiv.Perm ι} (hp : p ∈ cand A B) : (cand A B).card=(free A).card.factorial := by
  classical
  let S := free A
  let f (t : Equiv.Perm S) : Equiv.Perm ι := (Equiv.Perm.ofSubtype t).trans p
  have hfit (t : Equiv.Perm S) : f t ∈ cand A B := by
    apply (complete_cand hist hp _).2
    intro i hi
    simp [f,Equiv.Perm.ofSubtype_apply_of_not_mem _ hi]
  have hinj : Function.Injective f := by
    intro a b hab
    ext x
    have h := congrArg (fun e : Equiv.Perm ι => e x.val) hab
    change p (Equiv.Perm.ofSubtype a x.val) = p (Equiv.Perm.ofSubtype b x.val) at h
    simpa only [Equiv.Perm.ofSubtype_apply_of_mem _ x.property] using p.injective h
  have hsur (q : Equiv.Perm ι) (hq : q ∈ cand A B) : ∃ t : Equiv.Perm S, f t=q := by
    let g : Equiv.Perm ι := q.trans p.symm
    have hg {x : ι} (hx : x ∉ S) : g x=x := by
      change p.symm (q x)=x;rw [(complete_cand hist hp _).1 hq x hx,p.symm_apply_apply]
    have hs (x : ι) : g x ∈ S ↔ x ∈ S := by
      by_cases hx : x ∈ S
      · refine ⟨fun _ => hx,fun _ => ?_⟩
        by_contra hn
        exact hn ((g.injective (hg hn)).symm ▸ hx)
      · simp [hg hx,hx]
    let t := g.subtypePerm hs
    refine ⟨t,?_⟩
    ext i
    change p (Equiv.Perm.ofSubtype t i)=q i
    by_cases hi : i∈S
    · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hi]
      exact p.apply_symm_apply _
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi,(complete_cand hist hp _).1 hq i hi]
  have him : univ.image f=cand A B := by ext q;simp only [mem_image,mem_univ,true_and];exact ⟨by rintro ⟨t,rfl⟩;exact hfit t,hsur q⟩
  rw [←him,Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_perm,Fintype.card_coe]

end OMA.S_mo_448509
namespace OMA.S_mo_448509
open Finset
private lemma pad_tags {m : ℕ} {p q : Fin m × Fin m} (h : 3+(finProdFinEquiv p).val=3+(finProdFinEquiv q).val) : p=q :=
  finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel h))

private lemma pad_size {n : ℕ} (A : Mat (Fin n)) (m : ℕ) : m^2 ≤ (labels (padded A m)).card := by
  let f (p : Fin m × Fin m) := 3+(finProdFinEquiv p).val
  have hi : Function.Injective f := fun _ _ h => pad_tags h
  have hs : univ.image f ⊆ labels (padded A m) := by
    rintro z hz
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨(Sum.inr i,Sum.inr j),mem_univ _,rfl⟩
  simpa [Finset.card_image_of_injective _ hi,pow_two] using Finset.card_le_card hs

private lemma pad_deficit {n : ℕ} (A : Mat (Fin n)) (h : ℕ) :
    ((n+n^h)^2-(labels (padded A (n^h))).card)^h ≤ 2^h*(n+n^h)^(h+1) := by
  let m := n^h
  have hh := pad_size A m
  have h0 : (n+m)^2-(labels (padded A m)).card ≤ 2*n*(n+m) := by
    apply Nat.sub_le_of_le_add
    nlinarith
  calc
    _ ≤ (2*n*(n+m))^h := Nat.pow_le_pow_left h0 h
    _ = 2^h*m*(n+m)^h := by rw [mul_pow,mul_pow]
    _ ≤ 2^h*(n+m)*(n+m)^h := by gcongr;omega
    _ = _ := by ring

private lemma pad_iff {n : ℕ} (A B : Mat (Fin n)) (hb : ∀ i, B i i≤1) (m : ℕ) :
    similar (padded A m) (padded B m) ↔ similar A B := by
  constructor
  · rintro ⟨q,hq⟩
    have hfix (j : Fin m) : q (.inr j)=.inr j := by
      have h:=hq (.inr j) (.inr j)
      cases hqj : q (.inr j) with
      | inl i =>
        rw [hqj] at h
        change B i i = 3+_ at h
        have := hb i;omega
      | inr i =>
        rw [hqj] at h
        have he : (i,i)=(j,j) := pad_tags h
        simpa using congrArg (fun p : Fin m × Fin m => (Sum.inr p.1 : Fin n ⊕ Fin m)) he
    have hold (i : Fin n) : ∃ j : Fin n,q (.inl i)=.inl j := by
      cases hqi : q (.inl i) with
      | inl j => exact ⟨j,rfl⟩
      | inr j => exact False.elim (Sum.inl_ne_inr (q.injective (hqi.trans (hfix j).symm)))
    choose p hp using hold
    have hinj : Function.Injective p := by
      intro i j h
      exact Sum.inl.inj (q.injective ((hp i).trans ((congrArg Sum.inl h).trans (hp j).symm)))
    let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj)
    refine ⟨e,?_⟩
    intro i j
    have h := hq (.inl i) (.inl j)
    rw [hp i,hp j] at h
    exact h
  · rintro ⟨p,hp⟩
    refine ⟨Equiv.sumCongr p (Equiv.refl _),?_⟩
    intro i j;cases i <;> cases j <;> simp [padded,hp]

end OMA.S_mo_448509
namespace OMA.S_mo_448509
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma all_forced {A B : Mat ι} (hist : ∀ v,freq A v=freq B v) {p : Equiv.Perm ι}
    (hp : p∈cand A B) {i t : ι} (h : forced A B i t) : p i=t := by
  have aux {i j t u : ι} (hs : freq A (A i j)=1) (hh : B t u=A i j) : (p i,p j)=(t,u) := by
    apply (Finset.card_le_one_iff (s:=univ.filter (fun x => entry B x=A i j))).mp
      (show freq B (A i j)≤1 by rw [←hist,hs])
    · exact Finset.mem_filter.mpr ⟨mem_univ _,mem_cand.mp hp i j hs⟩
    · exact Finset.mem_filter.mpr ⟨mem_univ _,hh⟩
  rcases h with ⟨j,u,hs,hh⟩|⟨j,u,hs,hh⟩
  · exact congrArg Prod.fst (aux hs hh)
  · exact congrArg Prod.snd (aux hs hh)

private lemma exists_cand (A B : Mat ι) (hist : ∀ v,freq A v=freq B v) :
    (cand A B).Nonempty ↔ consistent A B := by
  classical
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨fun i t u ht hu => (all_forced hist hp ht).symm.trans (all_forced hist hp hu),
      fun i j t hi hj => p.injective ((all_forced hist hp hi).trans (all_forced hist hp hj).symm)⟩
  · rintro ⟨single,inj⟩
    have pos {i j : ι} (h : freq A (A i j)=1) : ∃ t u,B t u=A i j := by
      have h' : 0<freq B (A i j) := by rw [←hist,h];decide
      obtain ⟨⟨t,u⟩,hh⟩ := Finset.card_pos.mp h'
      exact ⟨t,u,(Finset.mem_filter.mp hh).2⟩
    have has (a : {i : ι // i ∉ free A}) : ∃ t,forced A B a.val t := by
      by_contra! h
      apply a.property
      refine Finset.mem_filter.mpr ⟨mem_univ _,?_⟩
      intro j
      constructor
      · intro hs
        obtain ⟨t,u,hh⟩ := pos hs
        exact h t (Or.inl ⟨j,u,hs,hh⟩)
      · intro hs
        obtain ⟨u,t,hh⟩ := pos hs
        exact h t (Or.inr ⟨j,u,hs,hh⟩)
    choose f hf using has
    have hfInj : Function.Injective f := by
      intro i j h
      exact Subtype.ext (inj i j (f j) (h ▸ hf i) (hf j))
    obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair Subtype.val f Subtype.val_injective hfInj
    refine ⟨p,mem_cand.mpr ?_⟩
    intro i j hs
    obtain ⟨t,u,h⟩ := pos hs
    have hi : i ∉ free A := fun hh => ((Finset.mem_filter.mp hh).2 j).1 hs
    have hj : j ∉ free A := fun hh => ((Finset.mem_filter.mp hh).2 i).2 hs
    have h1 := (hp ⟨i,hi⟩).trans (single i _ t (hf ⟨i,hi⟩) (Or.inl ⟨j,u,hs,h⟩))
    have h2 := (hp ⟨j,hj⟩).trans (single j _ u (hf ⟨j,hj⟩) (Or.inr ⟨i,t,hs,h⟩))
    rw [show p i=t from h1,show p j=u from h2]
    exact h

end OMA.S_mo_448509
namespace OMA.S_mo_448509
open Finset
private lemma hist_of_similar {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι}
    (h : similar A B) (v : ℕ) : freq A v=freq B v := by
  classical
  obtain ⟨p,hp⟩ := h
  let e := Equiv.prodCongr p p
  have he (x : ι × ι) : entry B (e x)=entry A x := hp x.1 x.2
  have hm : (univ.filter (fun x => entry A x=v)).map e.toEmbedding =
      (univ.filter (fun x => entry B x=v)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨mem_univ _,(he y).trans (Finset.mem_filter.mp hy).2⟩
    · intro hx
      refine Finset.mem_map.mpr ⟨e.symm x,Finset.mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply x⟩
      rw [←he,e.apply_symm_apply];exact (Finset.mem_filter.mp hx).2
  exact (Finset.card_map _).symm.trans (congrArg Finset.card hm)

private lemma free_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Mat ι) (h : 0<Fintype.card ι) :
    (free A).card ≤ 2*((Fintype.card ι)^2-(labels A).card)/(Fintype.card ι) := by
  let n := Fintype.card ι
  let u := (free A).card
  have hu : u≤n := Finset.card_le_univ _
  have hd := deficit A
  change n^2-(n-u)^2 ≤ _ at hd
  apply (Nat.le_div_iff_mul_le h).mpr
  apply le_trans _ hd
  have hsm : n-u+u=n := Nat.sub_add_cancel hu
  rw [Nat.le_sub_iff_add_le (Nat.pow_le_pow_left (Nat.sub_le n u) 2)]
  nlinarith [Nat.zero_le (u*(n-u))]

end OMA.S_mo_448509
theorem OMA.solution : type_of% @OMA.S_mo_448509.main := by
  constructor
  · intro ι _ _ A B
    refine ⟨OMA.S_mo_448509.deficit A,OMA.S_mo_448509.free_bound A,⟨?_,?_⟩,?_⟩
    · intro h;exact ⟨OMA.S_mo_448509.hist_of_similar h,(OMA.S_mo_448509.similar_cand A B).1 h⟩
    · rintro ⟨_,h⟩;exact (OMA.S_mo_448509.similar_cand A B).2 h
    · intro hist
      exact ⟨OMA.S_mo_448509.exists_cand A B hist,fun p hp => ⟨OMA.S_mo_448509.candidate_size A B hist hp,
        OMA.S_mo_448509.complete_cand hist hp⟩⟩
  · intro n m A B _ hb
    exact ⟨OMA.S_mo_448509.pad_iff A B (fun i => hb i i) m,OMA.S_mo_448509.pad_size A m,
      OMA.S_mo_448509.pad_deficit A⟩
