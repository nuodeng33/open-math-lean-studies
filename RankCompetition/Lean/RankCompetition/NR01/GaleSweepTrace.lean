module

public import RankCompetition.NR01.GaleSweepRoute

/-!
A bit records the existence of an ordered subsequence of length one, two or three. Four steps would violate a strict chord inequality.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

open Bits

variable {E : Board} {L i j k l t r : ℕ} {X : ℕ → ℕ}

structure Trace where
  one : ℕ
  two : ℕ
  three : ℕ

def empty : Trace := ⟨0,0,0⟩

def advance (s : Trace) (a b : ℕ) : Trace :=
  ⟨s.one ||| a, s.two ||| (s.one &&& b), s.three ||| (s.two &&& a)⟩

structure Tracks (E : Board) (X : ℕ → ℕ) (t : ℕ) (s : Trace) : Prop where
  one : ∀ r, s.one.testBit r → ∃ i < t, (lhs E X i).testBit r
  two : ∀ r, s.two.testBit r → ∃ i j, i < j ∧ j < t ∧ (lhs E X i).testBit r ∧
    (rhs E X j).testBit r
  three : ∀ r, s.three.testBit r → ∃ i j k, i < j ∧ j < k ∧ k < t ∧
    (lhs E X i).testBit r ∧ (rhs E X j).testBit r ∧ (lhs E X k).testBit r

variable {s : Trace}

theorem Tracks.init (E : Board) (X : ℕ → ℕ) : Tracks E X 0 empty := by
  constructor <;> intro r h <;> simp [empty] at h

theorem Tracks.step (h : Tracks E X t s) :
    Tracks E X (t+1) (advance s (lhs E X t) (rhs E X t)) := by
  constructor <;> intro r hr <;>
    simp only [advance,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at hr
  · rcases hr with hl|hr
    · obtain ⟨i,hi,he⟩ := h.one r hl
      exact ⟨i,by omega,he⟩
    exact ⟨t,by omega,hr⟩
  · rcases hr with hl|⟨hu,hv⟩
    · obtain ⟨i,j,hij,hj,hh⟩ := h.two r hl
      exact ⟨i,j,hij,by omega,hh⟩
    obtain ⟨i,hi,he⟩ := h.one r hu
    exact ⟨i,t,hi,by omega,he,hv⟩
  rcases hr with hl|⟨hu,hv⟩
  · obtain ⟨i,j,k,hij,hjk,hk,hh⟩ := h.three r hl
    exact ⟨i,j,k,hij,hjk,by omega,hh⟩
  obtain ⟨i,j,hij,hj,hh,he⟩ := h.two r hu
  exact ⟨i,j,t,hij,hj,by omega,hh,he,hv⟩

theorem Tracks.safe (h : Tracks E X t s) (H : Route E L X) (h₁ : t ≤ l) (h₂ : l < L)
    (hs : s.three.testBit r) (he : (rhs E X l).testBit r) : False := by
  obtain ⟨i,j,k,hij,hjk,hkt,ha,hb,hc⟩ := h.three r hs
  exact H.signs i j k l r hij hjk (hkt.trans_le h₁) h₂ ha hb hc he

theorem Tracks.open_edge (h : Tracks E X t s) (H : Route E L X) (ht : t < L) :
    s.three &&& rhs E X t = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  simp only [Nat.testBit_and,Nat.zero_testBit,Bool.eq_false_iff,Ne,Bool.and_eq_true]
  exact fun h' => h.safe H le_rfl ht h'.1 h'.2

theorem Tracks.keep (h : Tracks E X t s) (H : Route E L X) (h₁ : t < l) (h₂ : l < L) :
    (s.two &&& lhs E X t) &&& E.last (E.tile (X l)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  simp only [Nat.testBit_and,Nat.zero_testBit,Bool.eq_false_iff,Ne,Bool.and_eq_true]
  rintro ⟨hr,he⟩
  refine h.step.safe H h₁ h₂ ?_ (H.carry l h₂ r he)
  simp only [advance,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
  exact Or.inr hr

end RankCompetition.NR01.Gale.Sweep
