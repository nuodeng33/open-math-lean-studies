module

public import TensorFrontiers.TR10.HighDegree.Boundary

/-!
# TR-10 for border rank at most the order

All ranks refer to the Euclidean closures in `TR10.Model`. The proof starts
with a convergent sequence of ordinary CP sums. It extracts uniformly bounded
coordinates for the moving spans by a maximal minor. Varying individual
slots then yields commuting endomorphisms. Symmetry identifies the actions
of compatible slots on a distinguished row. A count of independent tangent
directions and a finite recurrence suffice to transfer all diagonal moments.
A binary interpolation argument handles the exceptional dimension case.

The numerical hypothesis can also be replaced by a bound on the dimension
of first variations in any one limiting frame.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR10

variable {d n r : ℕ} {T : Tensor d n}

/-- The two border-rank sublevel predicates agree at every threshold at
most the tensor order, independently of the number of variables. -/
theorem symBorder_of_le_order (hd : 3 ≤ d) (hs : Symmetric T)
    (hr : r ≤ d) (hT : Border T r) : SymBorder T r := by
  rcases hr.eq_or_lt with rfl | hlt
  · exact HighDegree.boundary_range hd hs hT
  exact HighDegree.strict_range hd hs hlt hT

theorem border_iff_symBorder_of_le_order (hd : 3 ≤ d) (hs : Symmetric T)
    (hr : r ≤ d) : Border T r ↔ SymBorder T r :=
  ⟨symBorder_of_le_order hd hs hr, SymBorder.border (by omega)⟩

/-- In any dimension and order, an affine first-variation bound in one
limit of normalized CP frames is sufficient, even when r exceeds d. -/
theorem symBorder_of_frame_ceiling (hd : 3 ≤ d) (hs : Symmetric T) (hT : Border T r)
    (F : HighDegree.Frame T r) (hc : HighDegree.Ceiling F.m d) : SymBorder T r := by
  rcases le_total r d with hr | hr
  · exact symBorder_of_le_order hd hs hr hT
  exact F.boundary hd hs hr hc

/-- A failure of border Comon's equality requires high-dimensional
first variations in every limiting frame at that threshold. -/
theorem tr10_counterexample_constraint (hd : 3 ≤ d) (hs : Symmetric T)
    (hT : Border T r) (hne : ¬ SymBorder T r) :
    d < r ∧ ∀ F : HighDegree.Frame T r, ∃ x, F.m x ≠ 0 ∧
      d < Module.finrank ℂ (HighDegree.dirs F.m x Finset.univ) := by
  refine ⟨lt_of_not_ge fun hr => hne (symBorder_of_le_order hd hs hr hT), ?_⟩
  intro F
  by_contra! hc
  exact hne (symBorder_of_frame_ceiling hd hs hT F hc)

end TensorFrontiers.TR10
