module

public import RankCompetition.NR01.GaleFlagRectangle
public import RankCompetition.NR01.GaleChecks

/-!
# Testing four supports with a common singleton intersection
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology


variable {S S' T T' : Face} {a b c d : ℕ}

def FullRect (S S' T T' : Face) : Prop :=
  ∃ k, k ∈ S ∧ k ∈ S' ∧ k ∈ T ∧ k ∈ T' ∧ (S ∪ S') ∩ (T ∪ T') ⊆ {k}

theorem FullRect.single (h : FullRect S S' T T') : SingleRect S S' T T' := by
  obtain ⟨k,_,_,_,_,hk⟩ := h
  exact ⟨k,hk⟩

theorem FullRect.transpose (h : FullRect S S' T T') : FullRect T T' S S' := by
  obtain ⟨k,h₁,h₂,h₃,h₄,hk⟩ := h
  exact ⟨k,h₃,h₄,h₁,h₂,by rwa [inter_comm]⟩

def rectTest (a b c d : ℕ) (k : Fin 9) : Bool :=
  (((a ||| b) &&& (c ||| d)) == 1 <<< k.val) &&
  ((a &&& b &&& c &&& d) == 1 <<< k.val)

theorem unpack_inter (a b : ℕ) : unpack (a &&& b) = unpack a ∩ unpack b := by
  ext
  simp [Nat.testBit_and]

theorem rectTest_sound {k : Fin 9} (h : rectTest a b c d k) :
    FullRect (unpack a) (unpack b) (unpack c) (unpack d) := by
  simp only [rectTest,Bool.and_eq_true,beq_iff_eq] at h
  have hk := congrArg unpack h.1
  have hh := congrArg unpack h.2
  simp only [unpack_inter,unpack_join,unpack_one] at hk hh
  have he : k ∈ unpack a ∩ unpack b ∩ unpack c ∩ unpack d := by rw [hh];simp
  simp only [mem_inter] at he
  exact ⟨k,he.1.1.1,he.1.1.2,he.1.2,he.2,hk.subset⟩

def dualMask (a b : ℕ) := (a ||| b) ^^^ (2^9-1)

theorem unpack_dualMask (a b : ℕ) : unpack (dualMask a b) = (unpack a ∪ unpack b)ᶜ := by
  rw [← unpack_join]
  ext i
  rw [in_unpack,dualMask,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    decide_eq_true i.isLt,Bool.xor_true,mem_compl,in_unpack]
  simp

variable {n : ℕ} [NeZero n]

def encodedX (n w : ℕ) (i : Fin n) := unpack (Bits.get 9 w i.val)

def encodedY (n : ℕ) [NeZero n] (w : ℕ) (j : Fin n) :=
  (encodedX n w j ∪ encodedX n w (j+1))ᶜ

def readY (w : ℕ) (j : Fin n) := dualMask (Bits.get 9 w j.val) (Bits.get 9 w (j+1).val)

def spot (w : ℕ) (a b i j : Fin n) (k : Fin 9) : Bool :=
  rectTest (Bits.get 9 w a.val) (Bits.get 9 w b.val) (readY w i) (readY w j) k

theorem spot_sound {w : ℕ} {a b i j : Fin n} {k : Fin 9} (h : spot w a b i j k) :
    FullRect (encodedX n w a) (encodedX n w b) (encodedY n w i) (encodedY n w j) := by
  simpa only [encodedX,encodedY,readY,unpack_dualMask] using rectTest_sound h


end RankCompetition.NR01.Gale.Flag
