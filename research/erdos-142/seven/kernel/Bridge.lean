import Cover
import Seven

namespace Erdos142Cover
open Finset

def shape (a d : ℕ) := 2^a ||| 2^(a+d) ||| 2^(a+2*d) ||| 2^(a+3*d) |||
  2^(a+4*d) ||| 2^(a+5*d) ||| 2^(a+6*d)

def geo (N e : ℕ) :=
  let a := e%N
  let d := e/N+1
  if a+6*d<N then shape a d else shape 0 1

private lemma shape_bit (a d i : ℕ) (hi : i<7) :
    (shape a d).testBit (a+i*d) = true := by
  interval_cases i <;> simp [shape,Nat.testBit_or,Nat.testBit_two_pow]

theorem root_hit {N : ℕ} (hN : 7≤N) (s : Finset ℕ)
    (hf : (s:Set ℕ).IsAPOfLengthFree 7) :
    Hits (geo N) (2^N-1) 0 ((range N).filter (fun x => x+1∉s)) := by
  intro e _
  have each (a d : ℕ) (hd : 0<d) (hfit : a+6*d<N) :
      ∃ x ∈ (range N).filter (fun x => x+1∉s),
          (shape a d).testBit x=true ∧ (2^N-1).testBit x=true := by
    have h := (Erdos142Seven.free_iff (k:=7) (by decide) _).mp hf (a+1) d hd
    push Not at h
    obtain ⟨i,hi,hx⟩ := h
    have hb : a+i*d<N := by nlinarith [Nat.mul_le_mul_right d (show i≤6 by omega)]
    have hmiss : a+i*d+1∉s := by
      change a+1+i*d∉s at hx
      simpa only [Nat.add_right_comm] using hx
    exact ⟨a+i*d,mem_filter.mpr ⟨mem_range.mpr hb,hmiss⟩,shape_bit a d i hi,by simpa using hb⟩
  by_cases h : e%N+6*(e/N+1)<N
  · simpa only [geo,if_pos h] using each (e%N) (e/N+1) (Nat.zero_lt_succ _) h
  · simpa only [geo,if_neg h] using each 0 1 (by decide) (by omega)

theorem upper_of_impossible {N b : ℕ} (hg : 7≤N) (hb : b≤N)
    (hu : ∀ H : Finset ℕ, H.card ≤ N-b → Hits (geo N) (2^N-1) 0 H → False) :
    Set.IsAPOfLengthFree.maxCard 7 N < b := by
  have hpos : 0<b := by
    by_contra! h
    have hh := root_hit hg ∅ (by
      apply (Erdos142Seven.free_iff (k:=7) (by decide) _).mpr
      intro a d hd ha
      simpa using ha 0 (by decide))
    have hcard := card_le_card (filter_subset (fun x => x+1∉(∅:Finset ℕ)) (range N))
    simp only [card_range] at hcard
    exact hu _ (by omega) hh
  suffices Set.IsAPOfLengthFree.maxCard 7 N ≤ b-1 by omega
  unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨s,hs,hf,rfl⟩
  by_contra! ht
  let B := (range N).filter (fun x => x+1∈s)
  have him : B.image (·+1) = s := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      have hi := mem_Icc.mp (hs hx)
      exact mem_image.mpr ⟨x-1,mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa [show x-1+1=x by omega] using hx⟩,by omega⟩
  have hc : B.card=s.card := by
    rw [← him,card_image_of_injective _ (fun i j h => by omega)]
  have hsum : B.card+((range N).filter (fun x => x+1∉s)).card = N := by
    simpa [B] using (card_filter_add_card_filter_not (fun x => x+1∈s) (s:=range N))
  exact hu _ (by omega) (root_hit hg s hf)

end Erdos142Cover
