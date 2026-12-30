module

public import LogRank.BrookRotateStream

/-! Letter creation and the derivative sequence for a whole word. -/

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

/-- Creation of one letter followed by summing its index. -/
def raiseOne (X : I → FieldOf I) : FieldOf I :=
  ∑ i, variableAt i * X i

/-- Simultaneous creation of the letters of a word. -/
def raiseMany (X : Tape I n → FieldOf I) : FieldOf I :=
  ∑ x, mono x * X x

/-- The adjoint sequence of derivatives. -/
def wordPart : {n : ℕ} → Tape I n → FieldOf I → FieldOf I
  | 0, _, F => F
  | _+1, x, F => wordPart (Match.tail x) (part (x 0) F)

def emitOne (T : Matrix I (V × I) ℝ) (q : FieldOf I) (v : V) :=
  raiseOne (fun j => stream T j q v)

def emitWord (T : Matrix I (V × Tape I n) ℝ) (q : FieldOf I) (v : V) :=
  raiseMany (fun x => stream T x q v)

omit [Fintype I] in
theorem wordPart_zero (x : Tape I 0) (F : FieldOf I) : wordPart x F = F := rfl

omit [Fintype I] in
theorem wordPart_cons (i : I) (x : Tape I n) (F : FieldOf I) :
    wordPart (Match.cons i x) F = wordPart x (part i F) := by
  rw [wordPart,Match.tail_cons,Match.cons_zero]

theorem raiseMany_zero (X : Tape I 0 → FieldOf I) :
    raiseMany X = X default := by
  funext g
  simp [raiseMany,mono]

theorem raiseMany_succ (X : Tape I (n+1) → FieldOf I) :
    raiseMany X = raiseOne (fun i => raiseMany (fun x => X (Match.cons i x))) := by
  funext g
  rw [raiseMany,Finset.sum_apply,csum_cons]
  simp only [raiseOne,raiseMany,Finset.sum_apply,Pi.mul_apply,mono_cons,
    variableAt,mul_assoc,Finset.mul_sum]

theorem within_raiseOne {X : I → FieldOf I} (hx : ∀ i, Within k (X i)) :
    Within (k+1) (raiseOne X) := by
  rw [Nat.add_comm]
  exact Within.sum _ fun i _ => (Within.var i).mul (hx i)

theorem within_raiseMany {X : Tape I n → FieldOf I} (hx : ∀ x, Within k (X x)) :
    Within (k+n) (raiseMany X) := by
  induction n with
  | zero => rw [raiseMany_zero]; exact hx _
  | succ n ih =>
    rw [raiseMany_succ]
    exact within_raiseOne fun i => ih fun x => hx (Match.cons i x)

end LogRank.Square.Fast.Brook
