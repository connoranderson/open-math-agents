import OMAStatements.S_mo_387203

namespace OMA.S_mo_387203

private lemma reaches_cons {G : Type*} [AddCommGroup G] (x t : G) (v : List G) :
    reaches (x::v) t ↔ reaches v t ∨ ∃ s, reaches v s ∧ x+s=t := by
  constructor
  · rintro ⟨l,hl,ht⟩
    rcases List.sublist_cons_iff.mp hl with h | ⟨r,rfl,h⟩
    · exact Or.inl ⟨l,h,ht⟩
    · exact Or.inr ⟨r.sum,⟨r,h,rfl⟩,ht⟩
  · rintro (⟨l,hl,ht⟩ | ⟨s,⟨l,hl,rfl⟩,ht⟩)
    · exact ⟨l,hl.cons _,ht⟩
    · exact ⟨x::l,hl.cons_cons _,ht⟩

private lemma sum_mem (v : List Vec) (c : Vec) : c ∈ sums v ↔ reaches v c := by
  induction v generalizing c with
  | nil => simp [sums,reaches,eq_comm]
  | cons x v ih =>
    simp only [sums,List.mem_append,List.mem_map,reaches_cons,ih]

private lemma reaches_add {G : Type*} [AddCommGroup G] (u v : List G) (c : G) :
    reaches (u++v) c ↔ ∃ b, reaches v b ∧ reaches u (c-b) := by
  constructor
  · rintro ⟨l,hl,ht⟩
    obtain ⟨s,t,rfl,hs,ht'⟩ := List.sublist_append_iff.mp hl
    rw [List.sum_append] at ht
    exact ⟨t.sum,⟨t,ht',rfl⟩,s,hs,eq_sub_of_add_eq ht⟩
  · rintro ⟨b,⟨t,ht,rfl⟩,⟨s,hs,he⟩⟩
    exact ⟨s++t,hs.append ht,by rw [List.sum_append,he,sub_add_cancel]⟩

private lemma query_iff (v : List Vec) (c : Vec) : query v c = true ↔ reaches v c := by
  calc
    _ ↔ reaches (v.take (v.length/2) ++ v.drop (v.length/2)) c := by
      let _ : Ord Vec := lexOrd
      rw [reaches_add]
      simp [query,sum_mem]
    _ ↔ _ := by rw [List.take_append_drop]

private lemma table_size (v : List Vec) : (sums v).length=2^v.length := by
  induction v with
  | nil => simp [sums]
  | cons x v ih => simp [sums,ih,pow_succ,Nat.mul_two]

private lemma complement {G : Type*} [AddCommGroup G] {v : List G} {c : G}
    (h : reaches v c) : reaches v (v.sum-c) := by
  obtain ⟨s,hs,rfl⟩ := h
  induction hs with
  | slnil => exact ⟨[],List.Sublist.refl _,by simp⟩
  | cons x h ih =>
    obtain ⟨l,hl,he⟩ := ih
    exact ⟨x::l,hl.cons_cons _,by simp only [List.sum_cons,he]; abel⟩
  | cons_cons x h ih =>
    obtain ⟨l,hl,he⟩ := ih
    exact ⟨l,hl.cons _,by simp only [List.sum_cons,he]; abel⟩

private lemma targets (v : List Vec) : reaches v (vert v) ↔ reaches v (horiz v) := by
  constructor <;> intro h <;> convert complement h using 1 <;> ext <;> simp [vert,horiz]

private lemma map_sum (v : List ℤ) : (v.map (fun x => (x,(0:ℤ)))).sum = (v.sum,0) := by
  induction v with
  | nil => rfl
  | cons a v h => simp [h]

private lemma map_reaches (v : List ℤ) (c : Vec) :
    reaches (v.map (fun x => (x,0))) c ↔ ∃ b, reaches v b ∧ (b,0)=c := by
  constructor
  · rintro ⟨s,hs,ht⟩
    obtain ⟨z,hz,rfl⟩ := List.sublist_map_iff.mp hs
    exact ⟨z.sum,⟨z,hz,rfl⟩,(map_sum z).symm.trans ht⟩
  · rintro ⟨b,⟨s,hs,rfl⟩,rfl⟩
    exact ⟨_,hs.map _,map_sum s⟩

private lemma reduction (v : List ℤ) (t : ℤ) :
    reaches v t ↔ reaches (encode v t) (vert (encode v t)) := by
  have he : vert (encode v t) = (0,1) := by simp [vert,encode,map_sum]
  rw [he,encode,reaches_cons,map_reaches]
  constructor
  · intro h
    exact Or.inr ⟨(t,0),(map_reaches _ _).mpr ⟨t,h,rfl⟩,by ext <;> simp⟩
  · rintro (⟨b,_,hb⟩ | ⟨z,hz,heq⟩)
    · have hh := congrArg Prod.snd hb
      norm_num at hh
    · obtain ⟨b,h,rfl⟩ := (map_reaches _ _).mp hz
      have hh := congrArg Prod.fst heq
      change -t+b=0 at hh
      rwa [show t=b by omega]

private lemma encode_nodup {v : List ℤ} (t : ℤ) (h : v.Nodup) : (encode v t).Nodup := by
  rw [encode,List.nodup_cons]
  refine ⟨?_, h.map (f := fun x : ℤ => (x,(0:ℤ))) (fun x y he => congrArg Prod.fst he)⟩
  simp

end OMA.S_mo_387203

open OMA.S_mo_387203 in
theorem OMA.solution : type_of% @OMA.S_mo_387203.main := by
  refine ⟨query_iff,?_,targets,?_⟩
  · intro v
    simp [table_size,Nat.min_eq_left (Nat.div_le_self _ _)]
  · intro v t
    exact ⟨encode_nodup t, reduction v t, (reduction v t).trans (targets _)⟩
