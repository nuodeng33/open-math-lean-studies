module

public import LogRank.FlintScreen
public import LogRank.IvorySquare

/-! Rectangular screens by a common right compression of the test and its preimage. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Adjoin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev

variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
    {d h K s : ℕ} {u g : Key Z h → ℝ} {P : Op Z h} {ρ ε δ α : ℝ}

theorem polar (H : Matrix J I ℝ) :
    ∃ U : Matrix I J ℝ, Contractive U ∧ (H*U)*(H*U)ᵀ = H*Hᵀ := by
  have h : (H*Hᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose H
  obtain ⟨A,ha,he⟩ := Angle.root_exists h
  obtain ⟨L,hl,hk,hc⟩ := Angle.inverse_range ha
  let U := (L*H)ᵀ
  have hu : Uᵀ*U = L*A := by
    unfold U
    rw [transpose_transpose,transpose_mul,hl,← Matrix.mul_assoc,Matrix.mul_assoc L H,
      ← he,← Matrix.mul_assoc L,← hc,hk,hc]
  have hv : H*U = A := by
    unfold U
    rw [transpose_mul,hl,← Matrix.mul_assoc,← he,Matrix.mul_assoc,hc,← Matrix.mul_assoc,hk]
  have hs : (Uᵀ*U)ᵀ = Uᵀ*U := by rw [transpose_mul,transpose_transpose]
  have hi : Uᵀ*U*(Uᵀ*U) = Uᵀ*U := by
    rw [hu,Matrix.mul_assoc L,← Matrix.mul_assoc A,hk]
  refine ⟨U,?_,by rw [hv,Angle.sym ha,he]⟩
  intro v
  have hh := proj_contractive hs hi v
  rwa [test_cov (Uᵀ*U),hs,hi,← test_cov U] at hh

theorem rectangular (ho : Fold.Screen K d s ρ ε δ α g u P)
    (H : Matrix (Key Z h) I ℝ) (hh : Contractive H) (hz : ∀ i, H (Jet.empty Z h) i = 0)
    (B : Matrix (Key Z h) I ℝ) (R M μ N a : ℝ)
    (hb : Cost B (R^2)) (hm : Angle.mass B ≤ M)
    (he : Angle.mass (H - hankel u * B) ≤ μ) (hn : Angle.mass H ≤ N)
    (ha : 0 ≤ a) (hc : Cost (H - P*H) a) :
    α^(2*s) * en (read H (concat g g) s) ≤ Fold.screenCost K d h s ρ ε δ R M μ N a := by
  obtain ⟨U,hu,hg⟩ := polar H
  rw [← Ivory.read_en hg]
  have hhu : Contractive (H*U) := by
    intro v
    rw [test,← mulVec_mulVec]
    exact (hh _).trans (hu v)
  refine ho _ hhu (fun i => by simp [Matrix.mul_apply,hz]) (B*U)
    R M μ N a ?_ ((adv_mass_right hu _).trans hm) ?_ ((adv_mass_right hu _).trans hn) ha ?_
  · simpa only [mul_one] using hb.comp (cost_one hu) (sq_nonneg _)
  · rw [← Matrix.mul_assoc,← Matrix.sub_mul]
    exact (adv_mass_right hu _).trans he
  rw [← Matrix.mul_assoc,← Matrix.sub_mul]
  simpa only [mul_one] using hc.comp (cost_one hu) ha

end LogRank.Adjoin
