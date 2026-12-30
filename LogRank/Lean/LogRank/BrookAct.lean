module

public import LogRank.BrookChainBase
public import LogRank.BrookEmitBase
public import LogRank.BrookNorm

/-! The differential operators for the transformed square and its marked transport. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}


/-- Contraction of an ordered branch against all derivatives on the healthy inputs. -/
def treat (A : BranchMap I n) (τ : I → ℝ) (H : I → FieldOf I) (o : I) : FieldOf I :=
  ∑ i, ∑ p : Tape I n,
    ((↑(A o (i,p) * ∏ j, τ (p j)) : ℂ)) • wordPart p (H i)

def shift (M : Matrix I (I × I) ℝ) (d : ℕ) (w τ : I → ℝ) (H : I → FieldOf I)
    (o : I) : FieldOf I :=
  ∑ n ∈ range (d+1), treat (invChain M w n) τ H o

def fire (M : Matrix I (I × I) ℝ) (d : ℕ) (w τ v : I → ℝ)
    (H : I → FieldOf I) : FieldOf I :=
  ∑ o, variableAt o * ((v o:ℂ) • shift M d w τ H o)

def start (a : I → ℝ) (p : FieldOf I) (i : I) : FieldOf I :=
  (a i:ℂ) • part i p

def countOp (a : I → ℝ) (p : FieldOf I) : FieldOf I :=
  ∑ i, variableAt i * start a p i

def nozzle (r : ℝ) (v : I → ℝ) (i : I) : ℝ := (r * v i)⁻¹

def driver (M : Matrix I (I × I) ℝ) (d : ℕ) (r : ℝ)
    (w v b a : I → ℝ) (p : FieldOf I) : FieldOf I :=
  countOp a p + fire M d w (nozzle r v) v (start (b/v) p)

def liftSeries (M : Matrix I (I × I) ℝ) (d : ℕ) (r : ℝ) (v : I → ℝ)
    (p : FieldOf I) (o : I) : FieldOf I :=
  ∑ n ∈ range d, ((↑((n+1).factorial:ℝ) : ℂ))⁻¹ •
    treat (chain M n) (nozzle r v) (start (v⁻¹) p) o

def couple (M : Matrix I (I × I) ℝ) (X Y : I → FieldOf I) (o : I) : FieldOf I :=
  ∑ i, ∑ j, (M o (i,j):ℂ) • (X i * Y j)

def surge (M : Matrix I (I × I) ℝ) (d : ℕ) (r : ℝ) (w v b : I → ℝ)
    (p : FieldOf I) (o : I) : FieldOf I :=
  let X := start (b/v) p
  let U := shift M d w (nozzle r v) X
  X o + (↑((1-w o)/r):ℂ) •
    ∑ i, ∑ j, (M o (i,j) : ℂ) • liftSeries M d r v (U i) j

def source (M : Matrix I (I × I) ℝ) (d : ℕ) (r : ℝ) (w v b : I → ℝ)
    (p : FieldOf I) (o : I) : FieldOf I :=
  (↑(2 * w o / (r * √(b o))):ℂ) •
    couple M (surge M d r w v b p) (liftSeries M d r v p) o

end LogRank.Square.Fast.Brook
