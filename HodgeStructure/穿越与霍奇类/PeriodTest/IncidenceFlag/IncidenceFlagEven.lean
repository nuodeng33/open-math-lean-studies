import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Even-degree determinant obstruction, with a common cochain space and boundaries. -/
noncomputable section
namespace IncidenceFlag
variable {ι K V W : Type*} [Fintype ι] [DecidableEq ι]
  [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def signed (Q : V →ₗ[K] W →ₗ[K] K) (x : ι → V) (y : ι → W) (σ : Equiv.Perm ι) :
    K := Equiv.Perm.sign σ • ∏ i, Q (x (σ i)) (y i)

def tables (ι : Type*) [Fintype ι] [DecidableEq ι] (Q : V →ₗ[K] W →ₗ[K] K) :
    Set (Equiv.Perm ι → K) :=
  {u | ∃ x y, signed Q x y = u}

variable [Module.Finite K V]

theorem signed_sum (Q : V →ₗ[K] W →ₗ[K] K) (x : ι → V) (y : ι → W)
    (hs : Module.finrank K V < Fintype.card ι) : ∑ σ, signed Q x y σ = 0 := by
  let A : Matrix ι ι K := Matrix.of (fun i j => Q (x i) (y j))
  let B : V →ₗ[K] (ι → K) := LinearMap.pi fun j => Q.flip (y j)
  suffices A.det = 0 by rw [Matrix.det_apply] at this; exact this
  apply Matrix.det_eq_zero_of_not_linearIndependent_rows
  intro h
  have hv : LinearIndependent K x := LinearIndependent.of_comp B h
  exact (not_le.mpr hs) hv.fintype_card_le_finrank

theorem table_zero (Q : V →ₗ[K] W →ₗ[K] K)
    (hs : Module.finrank K V < Fintype.card ι)
    {u : Equiv.Perm ι → K} (hu : u ∈ Submodule.span K (tables ι Q)) :
    ∑ σ, u σ = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,w,rfl⟩ := hx
    exact signed_sum _ _ _ hs
  | zero => simp
  | add x y _ _ hx hy => simp [Finset.sum_add_distrib, hx, hy]
  | smul c x _ hx => simp [← Finset.mul_sum, hx]

theorem diagonal_boundary {T : Type*} (Q : V →ₗ[K] W →ₗ[K] K)
    (hs : Module.finrank K V < Fintype.card ι)
    (B : Submodule K (T → K)) (c : Equiv.Perm ι → T → K)
    (hm : ∀ t, (fun σ => c σ t) ∈ Submodule.span K (tables ι Q))
    (ho : ∀ σ, σ ≠ 1 → c σ ∈ B) : c 1 ∈ B := by
  classical
  have ha : ∑ σ, c σ = 0 := by
    funext t
    rw [Finset.sum_apply]
    exact table_zero Q hs (hm t)
  rw [← Finset.add_sum_erase _ c (Finset.mem_univ 1)] at ha
  have hh : ∑ σ ∈ Finset.univ.erase 1, c σ ∈ B :=
    Submodule.sum_mem B (fun σ hσ => ho σ (Finset.mem_erase.mp hσ).1)
  rw [eq_neg_of_add_eq_zero_left ha]
  exact B.neg_mem hh

end IncidenceFlag
