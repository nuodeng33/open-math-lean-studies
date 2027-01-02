module

public import LogRank.JadeInput
public import LogRank.JadeParallel
public import LogRank.BrookSymmLink

/-! Homogeneous projection costs in the range, including zero columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Cinder

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev

variable {Z : Type} [Fintype Z] {d : ℕ}
    {u : Coef Z d} {P H C : Op Z d} {η : ℝ}

theorem hankel_scale (c : ℝ) (v : Coef Z d) :
    hankel (c • v) = c • hankel v := by
  ext i j
  by_cases hi : i = empty Z d <;> simp [hankel,mulVec_smul,hi]

theorem column_cost (hs : ∀ x, en (H *ᵥ x) ≤ 1 →
      let v := down Z d *ᵥ (H *ᵥ x)
      Jade.Target P η v ∧ v (empty Z d) = 0) (x : Coef Z d) :
    let v := down Z d *ᵥ (H *ᵥ x)
    Cost (hankel v - P*hankel v) (en (H *ᵥ x)*η^2) := by
  let z := H *ᵥ x
  have he : H *ᵥ ((Fold.size z)⁻¹ • x) = Fold.ray z := by
    rw [mulVec_smul]
    rfl
  have h := hs ((Fold.size z)⁻¹ • x) (he.symm ▸ Fold.ray_le z)
  rw [he] at h
  have hh : down Z d *ᵥ (H *ᵥ x) = Fold.size z • (down Z d *ᵥ Fold.ray z) := by
    rw [← mulVec_smul,Jade.expand]
  dsimp only
  rw [hh,hankel_scale,Matrix.mul_smul,← smul_sub]
  intro y
  rw [smul_mulVec,en_factor,Fold.size_sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.1.close y) (en_nn z)

theorem column_shape (hH : Contractive H)
    (hs : ∀ x, en (H *ᵥ x) ≤ 1 →
      let v := down Z d *ᵥ (H *ᵥ x)
      Jade.Target P η v ∧ v (empty Z d) = 0) {x : Coef Z d} (hx : en x ≤ 1) :
    (H *ᵥ x) (empty Z d) = 0 ∧ central (H *ᵥ x) := by
  obtain ⟨hv,hz⟩ := hs x ((hH x).trans hx)
  have hc := up_central hv.symm
  rw [mulVec_mulVec,Sobolev.left,one_mulVec] at hc
  rw [down_read] at hz
  exact ⟨(mul_eq_zero.mp hz).resolve_left (w_pos _).ne',hc⟩

end LogRank.Cinder
