module

public import LogRank.SieveSpace

/-! A quantitative angle between any surviving large principal direction and the specified subspace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Sieve

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t a e r : ℕ}
variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
  {A : Y → Matrix H I ℝ} {F : Y → Matrix H J ℝ}
  {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ}
  {U V T : Finset Y}



variable {M : Matrix H L ℝ} {V₀ : LogRank.Angle.Functions H} {τ : ℝ}

theorem Light.angle (h : Light V₀ M τ) (ht : 0 < τ)
    (p : Principal M τ) (v : H → ℝ) (hv : v ∈ V₀) (hu : v ⬝ᵥ v = 1) :
    |v ⬝ᵥ p.v| ≤ max (τ/p.level) (1/2) := by
  have hp := ht.trans p.large
  have hs := h v hv hu _ hp.le p.upper
  have hb := LogRank.Angle.cs (Mᵀ *ᵥ v) p.w
  rw [p.unit,mul_one,← test] at hb
  have he : |(Mᵀ *ᵥ v) ⬝ᵥ p.w| ≤ Aim.level M v := by
    unfold Aim.level
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt hb
  rw [Principal.v,dotProduct_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),
    dotProduct_mulVec,← mulVec_transpose]
  rw [inv_mul_eq_div,div_le_iff₀ hp,max_mul_of_nonneg _ _ hp.le,div_mul_cancel₀ _ hp.ne']
  convert he.trans hs using 2
  ring

theorem Light.op (h : Light V₀ M τ) (ht : 0 < τ)
    (hm : LinearMap.range M.mulVecLin ≤ V₀) : opLE M τ := by
  by_contra hh
  let p := principalOf hh
  have hp := ht.trans p.large
  have hv : p.v ∈ V₀ := Submodule.smul_mem _ _ (hm ⟨p.w,rfl⟩)
  have hx := h.angle ht p p.v hv (p.unit_v ht)
  rw [p.unit_v ht,abs_one] at hx
  exact (max_lt ((div_lt_one hp).mpr p.large) (by norm_num : (1:ℝ)/2 < 1)).not_ge hx

end LogRank.Sieve
