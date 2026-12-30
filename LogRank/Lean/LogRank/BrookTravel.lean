module

public import LogRank.BrookAct
public import LogRank.BrookSlope
public import LogRank.BrookDialHalf

/-! The polynomial trajectories and their two time derivatives. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J]
    {d k m n : ℕ}


/-- Transport of one square and a single family of marked fields. -/
structure Travel (M : Matrix I (I × I) ℝ) (d k : ℕ) (r T : ℝ) (β : I → ℕ)
    (F O : ℝ → FieldOf I) (Z : ℝ → I → FieldOf I) : Prop where
  small : ∀ t, Within k (F t)
  short : ∀ t i, Within (d-1) (Z t i)
  stop : Z T = 0
  meet : O T = F T * F T
  slope : ∀ t, Tangent F
    (driver M d r (fun i => W T (β i) t) (fun i => V (β i) t)
      (fun i => b (β i) t) (fun i => v (β i) t) (F t)) t
  marked : ∀ t i, Tangent (fun s => Z s i)
    (driver M d r (fun j => W T (β j) t) (fun j => V (β j) t)
      (fun j => b (β j) t) (fun j => v (β j) t) (Z t i) +
      ((↑(1 + b (β i) t / 2) : ℂ)) • Z t i -
      source M d r (fun j => W T (β j) t) (fun j => V (β j) t)
        (fun j => b (β j) t) (F t) i) t
  observe : ∀ t, O t - F t*F t =
    fire M d (fun i => W T (β i) t) (nozzle r (fun i => V (β i) t))
      (fun i => V (β i) t) (fun i => (↑√(b (β i) t) : ℂ) • Z t i)

end LogRank.Square.Fast.Brook
