module

public import LogRank.BrookEmitComm
public import LogRank.BrookEmitWick

/-! Exchange of arbitrary words and the adjoint on a bounded polynomial space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d k n m : ℕ}
    {T : Matrix I (V × J) ℝ} {δ : ℝ}

variable {h : ℕ} {X : Tape I n → FieldOf I} {Y : Tape I h → FieldOf I}

theorem raiseMany_adjoint {q : FieldOf I} (hx : ∀ x, Within k (X x))
    (hq : Within m q) (hk : k+n ≤ d) (hm : m ≤ d) :
    bracket d (raiseMany X) q = ∑ x, bracket d (X x) (wordPart x q) := by
  induction n generalizing m q with
  | zero => rw [raiseMany_zero,Fintype.sum_unique,wordPart_zero]
  | succ n ih =>
    have h (i : I) := within_raiseMany (fun x => hx (Match.cons i x))
    rw [raiseMany_succ,raiseOne_adjoint h hq hk hm,Match.sum_cons]
    refine sum_congr rfl fun i _ => ?_
    rw [ih (fun x => hx (Match.cons i x)) (hq.part i) (by omega) (by omega)]
    exact sum_congr rfl fun x _ => by rw [wordPart_cons]

def wordCross (d : ℕ) (X : Tape I n → FieldOf I) (Y : Tape I h → FieldOf I) :=
  ∑ x, ∑ y, bracket d (wordPart y (X x)) (wordPart x (Y y))

theorem wordCross_zero {X : Tape I 0 → FieldOf I} (hx : ∀ x, Within k (X x))
    (hy : ∀ y, Within m (Y y)) (hk : k ≤ d) (hm : m+h ≤ d) :
    wordCross d X Y = bracket d (raiseMany X) (raiseMany Y) := by
  rw [wordCross,Fintype.sum_unique,raiseMany_zero,bracket_symm,
    raiseMany_adjoint hy (hx _) hm hk]
  exact sum_congr rfl fun y _ => bracket_symm d _ _

theorem wordCross_succ (d : ℕ) (X : Tape I (n+1) → FieldOf I) (Y : Tape I h → FieldOf I) :
    wordCross d X Y = ∑ i, wordCross d (fun x => X (Match.cons i x))
      (fun y => part i (Y y)) := by
  rw [wordCross,Match.sum_cons]
  simp only [wordCross,wordPart_cons]

end LogRank.Square.Fast.Brook
