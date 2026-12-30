module

public import LogRank.TileDualKernel
public import LogRank.TileHalfGram
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.Determinant

/-! Integral pairing coordinates and the Gram volume of an integer
basis in the span of a real basis. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Matrix Finset
open scoped Classical
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k m : ℕ}
open Module

theorem integral_coordinates (b : Basis (Fin n) ℝ E) (w : Fin k → E)
    (hw : ∀ i j, ∃ z : ℤ, inner ℝ (w i) (b j) = z) :
    ∃ A : (Submodule.span ℤ (Set.range b)) →ₗ[ℤ] (Fin k → ℤ),
      ∀ (x : Submodule.span ℤ (Set.range b)) i, inner ℝ (w i) (x : E) = (A x i : ℝ) := by
  choose z hz using hw
  let c := b.restrictScalars ℤ
  let A := c.constr ℤ (fun j i => z i j)
  refine ⟨A,fun x i => ?_⟩
  rw [← c.sum_repr x]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, inner_sum, map_sum,
    map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  apply sum_congr rfl
  intro j _
  rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, show (c j : E) = b j from
    Basis.restrictScalars_apply ℤ b j, hz, show A (c j) = _ from c.constr_basis ℤ _ j]

theorem mass_int_basis (b : Basis (Fin n) ℝ E)
    (c : Basis (Fin n) ℤ (Submodule.span ℤ (Set.range b))) :
    mass (fun i => (c i : E)) = mass b := by
  let d := b.restrictScalars ℤ
  let M := d.toMatrix c
  let A := M.map (Int.castRingHom ℝ)
  have hu : IsUnit M.det := by simpa only [Basis.det_apply] using d.isUnit_det c
  have hd : |A.det| = 1 := by
    change |((Int.castRingHom ℝ).mapMatrix M).det| = 1
    rw [← RingHom.map_det]
    rcases Int.isUnit_iff.mp hu with h|h <;> rw [h] <;> simp
  have h (i : Fin n) : ∑ j, Aᵀ i j • b j = (c i : E) := by
    have he := congrArg (fun x : Submodule.span ℤ (Set.range b) => (x : E)) (d.sum_repr (c i))
    change (∑ j, ((d.repr (c i) j : ℤ) : ℝ) • b j) = _
    simpa only [d, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      Basis.restrictScalars_apply, Int.cast_smul_eq_zsmul] using he
  have hm := mass_transform b Aᵀ
  rwa [funext h,det_transpose,hd,one_mul] at hm

end LogRank.Tile
