module

public import RA18.JointDrift
public import RA18.ContactAlternative
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FunProp

/-! A common first-order certificate for the row derivatives and
all price equations. The chosen kernel directions can be arbitrary. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

open Filter Topology
open scoped Classical
namespace Joint

def table (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ)
    (z : ↥(tightSets A w) → Fin r → ℝ) :
    Matrix (Option ↥(tightSets A w)) (ι × Option (Fin r)) ℝ :=
  Matrix.of fun S ik => S.elim (ik.2.elim (-1) fun _ => 0) fun T =>
    ik.2.elim (((A *ᵥ z T) ik.1)^2)
      (fun k => -2 * select T.val w ik.1 * (A *ᵥ z T) ik.1 * z T k)

def rowPart (v : ι × Option (Fin r) → ℝ) : Matrix ι (Fin r) ℝ :=
  Matrix.of fun i j => v (i,some j)

theorem rate_none (z : ↥(tightSets A w) → Fin r → ℝ) (v : ι × Option (Fin r) → ℝ) :
    (table A w z *ᵥ v) none = - ∑ i, v (i,none) := by
  simp [table,mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_option]

theorem rate_some (z : ↥(tightSets A w) → Fin r → ℝ) (v : ι × Option (Fin r) → ℝ)
    (S : ↥(tightSets A w)) :
    (table A w z *ᵥ v) (some S) =
      -rate A (rowPart v) w (fun i => v (i,none)) S.val (z S) 0 := by
  rw [mulVec,dotProduct,Fintype.sum_prod_type,rate,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_option]
  have hs : (∑ j, table A w z (some S) (i,some j) * v (i,some j)) =
      -2 * select S.val w i * (A *ᵥ z S) i * ((rowPart v *ᵥ z S) i) := by
    rw [show (rowPart v *ᵥ z S) i = ∑ j, v (i,some j) * z S j by rfl, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [table,of_apply,Option.elim_some]
    ring
  rw [hs]
  simp only [table,of_apply,Option.elim_some,Option.elim_none]
  ring

theorem table_prices (hm : Minimum A w)
    (z : ↥(tightSets A w) → Fin r → ℝ)
    (hz : ∀ S, z S ≠ 0 ∧ gap A w S.val (z S) = 0) :
    ∃ p : Option ↥(tightSets A w) → ℝ, (∀ o, 0 ≤ p o) ∧ ∑ o, p o = 1 ∧
      ∀ k, ∑ o, p o * table A w z o k = 0 := by
  apply nonneg_price (table A w z)
  intro v hv
  have hu := hv none
  rw [rate_none,neg_pos] at hu
  refine no_descent hm z hz (rowPart v) _ hu ?_
  intro S
  have hs := hv (some S)
  rwa [rate_some,neg_pos] at hs

end Joint
end RA18.Weight
