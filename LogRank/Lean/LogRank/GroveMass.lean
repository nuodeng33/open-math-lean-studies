module

public import LogRank.GroveShape

/-! Bound the squared Frobenius norm on the full auxiliary space simultaneously. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grove

open Finset Real
open scoped Classical
open Matrix Moment Compression Canopy
variable {H J X Y Z I : Type} [Fintype H] [Fintype J] [Fintype Z]
  {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {η ε L c : ℝ}
  {s : Finset I} {v : I → H → ℝ} {m n k b r : ℕ}


def action (Q : Matrix Z (Deck H J m) ℝ) (x : X → H → ℝ) (i : ℕ → X) :
    Matrix Z J ℝ :=
  Matrix.of fun z j => (factors Q *ᵥ branch x i (1 : Unit → ℝ) m) (z,j)

omit [Fintype Z] in
theorem action_mul (Q : Matrix Z (Deck H J m) ℝ) (x : X → H → ℝ) (i : ℕ → X)
    (v : J → ℝ) :
    action Q x i *ᵥ v = Q *ᵥ branch x i v m := by
  ext z
  rw [mulVec,mulVec,dotProduct,dotProduct,
    ← Equiv.sum_comp (positions H J m).symm
      (fun b => Q z b * branch x i v m b),Fintype.sum_prod_type,sum_comm]
  simp only [action, of_apply, mulVec, dotProduct, factors, Finset.sum_mul, separate,mul_assoc]

theorem action_mass (Q : Matrix Z (Deck H J m) ℝ) (x : X → H → ℝ) (i : ℕ → X) :
    Angle.mass (action Q x i) = test (factors Q) (branch x i (1 : Unit → ℝ) m) := by
  rw [Angle.mass_sum,test,dotProduct,Fintype.sum_prod_type]
  simp only [action,of_apply,sq]

theorem all_actions (h : SeparatedTail U x η ε) (ha : 0 ≤ η) (he : 0 ≤ ε)
    (hb : 0 < b) (Q : Matrix Z (Deck H J m) ℝ) :
    ∃ V ⊆ U, (U.card:ℝ) - V.card ≤ b * (m * ε) ∧
      ∀ i : ℕ → X, Uses V m i →
        Angle.mass (action Q x i) ≤ (1/(b:ℝ) + η^m) * Angle.mass Q := by
  obtain ⟨V,hV,hsize,hh⟩ := all_tuples h ha he hb (factors Q)
  refine ⟨V,hV,hsize,fun i hi => ?_⟩
  rw [action_mass, ← factors_mass Q]
  exact hh i hi _ (by simp [en,dotProduct])

end LogRank.Grove
