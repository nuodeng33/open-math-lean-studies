module

public import LogRank.KelvinCool

/-! Move heat across the bracket to use a cooled observation residual. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Kelvin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {M : Matrix I (I × I) ℝ} {β : I → ℕ} {F G : FieldOf I}
    {r T s t c ε : ℝ}

theorem tint_adjoint (a : I → ℝ) (hf : Within k F) (hk : k ≤ d) (hg : Within d G) :
    bracket d (Celsius.tintField a F) G = bracket d F (Celsius.tintField a G) := by
  refine hf.by_letter (fun l U => l ≤ d → ∀ {Y}, Within d Y →
    bracket d (Celsius.tintField a U) Y = bracket d U (Celsius.tintField a Y))
    ?_ ?_ ?_ hk hg
  · intro l b _ Y hy
    have hb : (fun _ : I → ℂ => (b:ℂ)) = (b:ℂ) • (1 : FieldOf I) := by
      funext z
      simp
    change bracket d (fun _ => (b:ℂ)) Y = _
    rw [hb,bracket_smul_left,bracket_smul_left,bracket_symm,bracket_symm d 1,
      Celsius.bracket_tint_one a hy le_rfl]
  · intro l U V _ _ hu hv hl Y hy
    rw [Celsius.tint_add,bracket_add_left,bracket_add_left,hu hl hy,hv hl hy]
  intro l U i hu ih hl Y hy
  rw [Celsius.tint_mul,Celsius.tint_var,smul_mul_assoc,bracket_smul_left,
    creation_adjoint i (Celsius.within_tint a hu) hy hl le_rfl,
    creation_adjoint i hu (Celsius.within_tint a hy) hl le_rfl,Celsius.part_tint a i hy,
    bracket_smul_right,ih (by omega) ((hy.part i).mono (Nat.sub_le _ _))]

theorem pair_cancel (hf : Within d F) (hg : Within d G) (a : I → ℝ) (c : ℝ) :
    bracket d (Celsius.heat c a F) (Celsius.heat (-c) a G) = bracket d F G := by
  have he : Celsius.heat c a (Celsius.heat (-c) a G) = G := by
    rw [Celsius.heat_add,add_neg_cancel,Celsius.heat]
    simpa only [zero_mul,Real.exp_zero] using (Celsius.tint_one G)
  exact (tint_adjoint _ hf le_rfl (Celsius.within_heat (-c) a hg)).trans
    (congrArg (bracket d F) he)

theorem pair_small (d : ℕ) (F G : FieldOf I) :
    bracket d F G ≤ sqMean d F / 4 + sqMean d G := by
  have hn : 0 ≤ bracket d (F-((2:ℝ):ℂ) • G) (F-((2:ℝ):ℂ) • G) := by
    rw [bracket_self]
    exact sqMean_nn _
  rw [bracket_sub_left,bracket_sub_right,bracket_sub_right,bracket_smul_left,
    bracket_smul_right,bracket_smul_left,bracket_smul_right,bracket_self,bracket_self,
    bracket_symm d G] at hn
  linarith only [hn]

end LogRank.Kelvin
