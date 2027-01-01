module

public import LogRank.CanopyWashBase

/-! Control the whitened covariance and the energy of the removed part. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyWash

open Finset Real Matrix Compression Moment
open scoped Classical
variable {H J X Y : Type} [Fintype H] [Fintype J]
    {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {y : Y → H → ℝ}
    {A : Matrix J H ℝ} {P B : Matrix H H ℝ} {c δ t : ℝ}

theorem Whitening.short (h : Whitening U x t P B) (ht : 0 < t) :
    Contractive P := by
  intro v
  exact (le_add_of_nonneg_right (mul_nonneg ht.le
    (avg_nonneg fun i _ => sq_nonneg _))).trans_eq (h.left v).symm

theorem Whitening.output (h : Whitening U x t P B) (A : Matrix J H ℝ) :
    t * avg U (fun i => test A (P *ᵥ x i)) ≤ Angle.mass A := by
  have hh (j : J) : t * avg U (fun i => (A j ⬝ᵥ P *ᵥ x i)^2) ≤ en (A j) := by
    have he := h.left (A j)
    simp only [dotProduct_comm _ (A j)] at he
    exact (le_add_of_nonneg_left (en_nn _)).trans_eq he.symm
  simp only [test,mulVec,show ∀ y : J → ℝ, y ⬝ᵥ y = ∑ j, y j ^ 2 from en_sum,
    avg_sum,Finset.mul_sum,Angle.mass_sum]
  exact sum_le_sum fun j _ => (hh j).trans_eq (en_sum _)

theorem root_short (hP : P.PosSemidef) (hp : Contractive P) :
    ∀ v : H → ℝ, en (P *ᵥ v) ≤ v ⬝ᵥ P *ᵥ v := by
  obtain ⟨D,hD,hd⟩ := Angle.root_exists hP
  have he (v : H → ℝ) : en (D *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
    rw [← hd,← mulVec_mulVec,adjoint,Angle.sym hD]
    rfl
  have hc (v : H → ℝ) : en (D *ᵥ v) ≤ en v := by
    rw [he]
    have h := en_nn (v - P *ᵥ v)
    rw [en_sub] at h
    have hu : en (P *ᵥ v) ≤ en v := hp v
    linarith only [h,hu]
  intro v
  exact (show en (P *ᵥ v) ≤ en (D *ᵥ v) from by
    rw [← hd,← mulVec_mulVec]
    exact hc _).trans_eq (he v)

theorem Whitening.loss (h : Whitening U x t P B) (ht : 0 < t) (v : H → ℝ) :
    en (v - P *ᵥ v) ≤ en v - en (P *ᵥ v) := by
  rw [en_sub]
  linarith only [root_short h.pos (h.short ht) v]

end LogRank.CanopyWash
