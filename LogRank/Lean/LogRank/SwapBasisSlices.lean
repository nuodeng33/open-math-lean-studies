module

public import LogRank.SwapBasisMatch

/-! A single output-symmetric map yields the original ordered test at every controlled anchor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapBasis

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt BlockQuad BlockComm ColumnCost
variable {s t l ρ : ℝ}

variable [Fintype I] {a : X → I → ℝ} {x : X}
  {R : Matrix (I × I) (I × I) ℝ}

/-- Only the output pair is required to be symmetric. -/
def Paired (R : Matrix (I × I) (I × I) ℝ) : Prop :=
  ∀ u w z, tensor u w ⬝ᵥ (R *ᵥ z) = tensor w u ⬝ᵥ (R *ᵥ z)

def Slices (a : X → I → ℝ) (R : Matrix (I × I) (I × I) ℝ) : Prop :=
  ∀ i u v, tensor u (a i) ⬝ᵥ (R *ᵥ tensor v (a i)) = v ⬝ᵥ u

theorem Paired.matches (hr : Paired R) (hs : Slices a R) (x : X) : Matches a a x R := by
  intro i v
  exact ⟨hs x _ _, (hr _ _ _).trans (hs i _ _)⟩

/-- The residual at the anchor need not vanish. Its squared Frobenius cost
comes from the same contraction and requires no symmetry on the input. -/
theorem Paired.solve (hr : Paired R) (hs : Slices a R)
    (ha : a x ⬝ᵥ a x = 1) (hc : Control R (a x) k) : Solves a x k := by
  let D := acts R (a x)
  let T : Matrix I I ℝ := Matrix.of fun j => (D j)ᵀ *ᵥ a x
  have he : Reads a a x D := (hr.matches hs x).reads
  refine ⟨T,D,?_,?_,hc.budget⟩
  · intro i v
    have ht : T *ᵥ v = closeAt a x D v := by
      ext j
      change ((D j)ᵀ *ᵥ a x) ⬝ᵥ v = (a x) ⬝ᵥ (D j *ᵥ v)
      rw [mulVec_transpose,← dotProduct_mulVec]
    rw [ht]
    exact he.center i v
  · have hh : fee T ≤ k*(a x ⬝ᵥ a x) := hc.budget (a x)
    simpa [ha] using hh

end LogRank.SwapBasis
