module

public import TensorFrontiers.TR10.Concrete.Basis
public import TensorFrontiers.TR10.Concrete.Pivots
public import TensorFrontiers.TR10.RationalExample

/-! A named rational tensor in dimension 9215, with a fixed list of coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Concrete

open Cubic Cubic.Instance

/-- The slot in the original 10643-coordinate cubic used at each new index. -/
def selected : Fin 9215 → Fin 10643 := coordinates.symm ∘ plan.row

/-- The same explicit restriction in all three arguments. -/
def cubic : Tensor 3 9215 := Compress.select selected tensor

theorem independent : LinearIndependent ℂ (Compress.flat tensor ∘ selected) :=
  basis exampleData coordinates plan.row plan.row_injective plan.seed seed_card
    plan.takeVertex plan.skip_seed plan.skip_label
    (plan.propagate face (Verify.present signed) pivots_valid)

/-- The concrete list of retained coordinates preserves every threshold. -/
theorem restriction :
    Symmetric cubic ∧ Concise cubic ∧
    (∃ L, Compress.liftAll L cubic = tensor) ∧
    (∀ r, Border cubic r ↔ Border tensor r) ∧
    (∀ r, SymBorder cubic r ↔ SymBorder tensor r) :=
  Compress.image_of_basis counterexample.1 independent
    (Compress.dimension_le counterexample.2.1)

/-- Both ranks here are least natural budgets for entrywise limits over the complex numbers. -/
theorem ranks :
    (∀ a, ∃ x : ℚ, (x : ℂ) = cubic a) ∧ Symmetric cubic ∧ Concise cubic ∧
      IsLeast (ordinaryBudgets cubic) 9215 ∧
      ∃ s : ℕ, IsLeast (symmetricBudgets cubic) s ∧ 9215 < s ∧ s ≤ 36860 := by
  obtain ⟨hs,hc,_,ho,hy⟩ := restriction
  have eqv (r : ℕ) : r ∈ ordinaryBudgets cubic ↔ 9215 ≤ r :=
    (ordinary_iff cubic r).trans ((ho r).trans (exact_separation.1 r))
  have hb : Border cubic 9215 := (ho _).mpr counterexample.2.1
  have ht : (36860 : ℕ) ∈ symmetricBudgets cubic :=
    (symmetric_iff cubic _).mpr (polarize hs hb)
  have hex : ∃ s, s ∈ symmetricBudgets cubic := ⟨_,ht⟩
  have hmin : IsLeast (symmetricBudgets cubic) (Nat.find hex) :=
    ⟨Nat.find_spec hex,fun _ h => Nat.find_min' hex h⟩
  refine ⟨fun a => arithmetic_witness (selected ∘ a),hs,hc,
    ⟨(eqv _).mpr le_rfl,fun i h => (eqv i).mp h⟩,_,hmin,?_,hmin.2 ht⟩
  exact lt_of_not_ge fun h =>
    counterexample.2.2 ((hy _).mp (((symmetric_iff cubic _).mp hmin.1).mono h))

end TensorFrontiers.TR10.Concrete
