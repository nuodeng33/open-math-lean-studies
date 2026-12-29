module

public import LogRank.AbundantLimits
public import LogRank.AbundantScale

/-! Spending O(2^j) bits rules out low-depth prediction at 4^j times the inverse rank scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

variable [Fintype X] [Fintype Y] {S U : Finset X} {T V : Finset Y}

def Square (f : X → Y → Bool) (s j h : ℕ) :=
  Limits f h (scale s j) ∧
  (∀ g : X → Y → Bool, detCommComplexity g+2 ≤ h →
    4^j*(Fintype.card X*Fintype.card Y) < 8*(s+1)*changes f g) ∧
  ∀ (l : ℕ) (E : Matrix X Y ℝ), 8*l+3 ≤ h →
    512*(s+1)*nnz E ≤ 4^j*(Fintype.card X*Fintype.card Y) →
    Survives f E l (scale s j)

theorem Limits.square (hh : Limits f h (scale s j)) (hj : 4^j ≤ s+1) :
    Square f s j h := by
  refine ⟨hh,fun g hd => lower_error hj ?_,fun l E hl he => hh.erasures l E hl (edit_rate hj he)⟩
  simpa only [pow_one] using hh.protocols g 1 hd

def Robust (f : X → Y → Bool) (s c : ℕ) :=
  Spectrum.Tests f s c ∧
  (∀ h, h+4 ≤ c → Limits f h s) ∧
  ∀ j h, 4^j ≤ s+1 → h+SparsePhase.areaCost j+4 ≤ c → Square f s j h

theorem robust (hc : Core f s c S T) (hs : U ⊆ S) (ht : V ⊆ T)
    (hx : S.card ≤ 2^q*U.card) (hy : T.card ≤ 2^q*V.card) (hq : q < c) :
    Robust (block f U V) s (c-q) := by
  have hu := (hc.left.inherit hs hx (show q+0 ≤ c by omega)).nonempty
  have hv := (hc.right.inherit ht hy (show q+0 ≤ c by omega)).nonempty
  have hh := hc.high
  refine ⟨Spectrum.tests hc hs ht hx hy hq,?_,?_⟩
  · intro h hl
    exact (direct hc (q := q+h) (by omega)).limits (by omega) hs ht hx hy hu hv
  intro j h hj hl
  have hb := boosted hc (Nat.succ_pos _) (budget s j) (q := q+h) (by omega)
  exact Limits.square (hb.limits (Nat.mul_pos (by decide) (Nat.succ_pos _)) hs ht hx hy hu hv) hj

end LogRank.Abundant
