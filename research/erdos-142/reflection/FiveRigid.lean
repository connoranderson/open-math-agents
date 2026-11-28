import CenterGeometry

namespace Erdos142FiveRigid
open Finset Erdos142Centers

noncomputable def core (M : ℕ) : Finset ℤ := (Icc 1 117).filter (fun z : ℤ => M.testBit z.toNat)

def digit (table i : ℕ) : ℕ := (table >>> (7*i)) % 128

theorem rigid (M starts steps : ℕ)
    (h1 : (1:ℤ)∈core M) (h117 : (117:ℤ)∈core M)
    (lookup : ∀ x : Fin 118, 0<x.val → M.testBit x.val=false →
      let a := digit starts x.val
      let d := digit steps x.val
      0<d ∧ ∀ j : Fin 5, 1≤a+j.val*d ∧ a+j.val*d≤117 ∧
        (a+j.val*d=x.val ∨ M.testBit (a+j.val*d)=true))
    (A : Finset ℤ) (hf : free 5 A) (hd : diameterLE A 116)
    (hc : core M ⊆ A) : A=core M := by
  apply Subset.antisymm _ hc
  intro z hz
  have left := hd z hz 117 (hc h117)
  have right := hd 1 (hc h1) z hz
  have hbounds : z∈Icc (1:ℤ) 117 := mem_Icc.mpr ⟨by omega,by omega⟩
  apply mem_filter.mpr
  refine ⟨hbounds,?_⟩
  by_contra hbit
  have no : M.testBit z.toNat=false := by simpa using hbit
  let x : Fin 118 := ⟨z.toNat,by omega⟩
  let a := digit starts x.val
  let d := digit steps x.val
  have data := lookup x (by dsimp [x]; omega) no
  change 0<d ∧ _ at data
  obtain ⟨hd',prog⟩ := data
  obtain ⟨j,missing⟩ := hf (a:ℤ) (d:ℤ) (by exact_mod_cast hd')
  apply missing
  obtain ⟨lo,hi,mem⟩ := prog j
  let y := a+j.val*d
  change 1≤y at lo
  change y≤117 at hi
  change y=x.val ∨ M.testBit y=true at mem
  have eq : (y:ℤ)=(a:ℤ)+(j.val:ℤ)*(d:ℤ) := by simp [y]
  rw [← eq]
  rcases mem with h | h
  · have hy : (y:ℤ)=z := by change y=z.toNat at h; omega
    simpa only [hy] using hz
  · apply hc
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩,by simpa using h⟩

def mask1 : ℕ := 310867238560465139254178105736543726

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
theorem maximal1 (A : Finset ℤ) (hf : free 5 A) (hd : diameterLE A 116)
    (hc : core mask1 ⊆ A) : A=core mask1 :=
  rigid mask1 183370396909290192527698826136231684521423212459252073614010992147878282107443884228994979744075869548966633567928930595860219168820203997120868315888633676113759905758917337737914669354229281746708994450390028410358172656143453311206449741824 1667003608268479758905772108883116879766819403218379930410563994187079474558622725245176337534660079947534974977164970327906471963815543582080972089522667730348934822113575608302825868219019717515647061342767197989203191668926510903349739520 (by decide) (by decide) (by decide) A hf hd hc

theorem card1 : (core mask1).card=68 := by decide

def mask2 : ℕ := 310867239024692653986195707213102574

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
theorem maximal2 (A : Finset ℤ) (hf : free 5 A) (hd : diameterLE A 116)
    (hc : core mask2 ⊆ A) : A=core mask2 :=
  rigid mask2 183370396909290192527698826136231684481291560379807102409617833781748796918303834787030689588125092310635319664815045091015096886818582611381923830987542813806134683973800285922946011116076719312729207745252943101966920628629853979550328815616 1667003608268479758905772108883116877258591147796825318476954025909764757261122394754948598640370332697787520812531263012876522029253268244774670253955939515192479737054650103789902309893135395276141071388569867554216689183515389927591247872 (by decide) (by decide) (by decide) A hf hd hc

theorem card2 : (core mask2).card=68 := by decide

end Erdos142FiveRigid

#print axioms Erdos142FiveRigid.maximal1
#print axioms Erdos142FiveRigid.maximal2
