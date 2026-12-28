module

public import LogRank.JetRankDescent

/-! A finite-dimensional span can be used both to prepare the samples and to restrict a later test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

open Module
variable {Y H K L : Type} [Fintype H] [Fintype K] [Fintype L]

def listRank (b : Y → K → ℝ) := finrank ℝ (Submodule.span ℝ (Set.range b))

theorem dim_frame_short {V : Angle.Functions K} (D : Angle.Frame V) :
    Contractive D.op := proj_contractive D.trans D.idem

theorem dim_frame_basis {V : Angle.Functions K} (D : Angle.Frame V) :
    Contractive D.B := by
  have ht : Contractive D.Bᵀ := by
    intro v
    have h := dim_frame_short D v
    rw [test_cov,D.trans,show D.op * D.op = D.op from D.idem] at h
    rw [test_cov,transpose_transpose]
    exact h
  simpa only [transpose_transpose] using ht.trans

theorem dim_frame_mass {V : Angle.Functions K} (D : Angle.Frame V) :
    Angle.mass D.op = (finrank ℝ V:ℝ) := by
  rw [Angle.mass,D.trans,show D.op * D.op = D.op from D.idem]
  exact D.sum

theorem dim_compose {A : Matrix H K ℝ} {D : Matrix K L ℝ}
    (ha : Contractive A) (hd : Contractive D) : Contractive (A * D) := by
  intro v
  rw [test,← mulVec_mulVec]
  exact (ha _).trans (hd _)

theorem dim_probe {Z : Type} [Fintype Z]
    (Q : Matrix K (H × L) ℝ) (R : Matrix H H ℝ) (w : L → ℝ)
    {D : Matrix Z K ℝ} (hd : Contractive D) :
    probe (D * Q) R w ≤ probe Q R w := by
  unfold probe
  apply sum_le_sum
  intro i _
  rw [test,← mulVec_mulVec]
  exact hd _

theorem rank_project (b : Y → K → ℝ) :
    ∃ D : Matrix K K ℝ, Contractive D ∧ Dᵀ = D ∧ Angle.mass D = (listRank b:ℝ) ∧
      ∀ i, D *ᵥ b i = b i := by
  obtain ⟨D⟩ := Angle.frameOfSpace (Submodule.span ℝ (Set.range b))
  exact ⟨D.op,dim_frame_short D,D.trans,dim_frame_mass D,
    fun i => D.fix (Submodule.subset_span ⟨i,rfl⟩)⟩

end LogRank.Jet
