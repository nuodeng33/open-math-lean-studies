module

public import TensorFrontiers.TR10.Binding.Small

/-!
# TR-10 under a contraction certificate

A single nonzero minor of size r of a two-slot contraction suffices.
The coefficient array on the other slots may be arbitrary. The product
case is exposed separately. The proof uses polynomial substitutions on
the original tensor space, with no division by a varying determinant.

The unconditional small-rank theorem includes the singular-slice cases.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical

namespace TensorFrontiers.TR10

variable {d n r : ℕ}

/-- Sum against a coefficient array on the contracted slots. The entries
in the two retained slots are overwritten before each evaluation, so their
weights are implicitly summed. -/
def twoSlot (T : Tensor d n) (i k : Fin d) (W : Tensor d n) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (Binding.weighted T i k W)

/-- Product weights for the usual contraction by a tuple of covectors.
Pinning the overwritten indices to zero counts each remaining word once.
The covectors supplied at positions i and k are ignored. -/
def covectorWeights (i k : Fin d) (u : Fin d → Fin n → ℂ) : Tensor d n :=
  fun w => ∏ j, if j = i ∨ j = k then (if (w j).val = 0 then 1 else 0) else u j (w j)

/-- One minor of an arbitrary two-slot contraction. -/
def HasContractionMinor (T : Tensor d n) (r : ℕ) : Prop :=
  ∃ (i k : Fin d) (W : Tensor d n) (row col : Fin r → Fin n),
    k ≠ i ∧ ((twoSlot T i k W).submatrix row col).det ≠ 0

/-- Border Comon's equality at the specified threshold under a single
two-slot minor certificate. No genericity of the approximants is assumed. -/
theorem symBorder_of_contractionMinor {T : Tensor d n}
    (hd : 3 ≤ d) (hs : Symmetric T) (hT : Border T r)
    (h : HasContractionMinor T r) : SymBorder T r := by
  obtain ⟨i, k, W, row, col, hi, hp⟩ := h
  let p : Binding.Probe d n r := ⟨k, W, row, col⟩
  exact Binding.symBorder_of_minor hd hT hs i p hi hp

/-- The special case of a tuple of covectors on the other d-2 slots. -/
theorem symBorder_of_covectorMinor {T : Tensor d n}
    (hd : 3 ≤ d) (hs : Symmetric T) (hT : Border T r)
    (i k : Fin d) (hki : k ≠ i) (u : Fin d → Fin n → ℂ)
    (row col : Fin r → Fin n)
    (hp : ((twoSlot T i k (covectorWeights i k u)).submatrix row col).det ≠ 0) :
    SymBorder T r :=
  symBorder_of_contractionMinor hd hs hT ⟨i, k, _, row, col, hki, hp⟩

/-- An alternative certificate allowing different probes for each slot.
The chosen reference slot a need not be position zero. -/
theorem symBorder_of_slotMinors {T : Tensor d n} (hs : Symmetric T) (hT : Border T r)
    (a : Fin d) (h : ∀ i, i ≠ a →
      ∃ (k : Fin d) (W : Tensor d n) (row col : Fin r → Fin n),
        k ≠ a ∧ k ≠ i ∧ ((twoSlot T i k W).submatrix row col).det ≠ 0) :
    SymBorder T r := by
  refine Binding.symBorder_of_links hT hs a ?_
  intro i hi
  obtain ⟨k, W, row, col, ha, hk, hp⟩ := h i hi
  exact ⟨⟨k, W, row, col⟩, ha, hk, hp⟩

/-- No contraction certificate is required for thresholds zero to two. -/
theorem symBorder_of_le_two {T : Tensor d n} (hd : 3 ≤ d)
    (hs : Symmetric T) (hr : r ≤ 2) (hT : Border T r) : SymBorder T r :=
  Binding.symBorder_small hd hs hr hT

end TensorFrontiers.TR10
