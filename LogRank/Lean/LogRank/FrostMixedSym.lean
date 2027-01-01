module

public import LogRank.FrostMixedBase

/-! Symmetrization moves the exceptional slots but preserves their number. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frost

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression

variable {H L Z : Type} {g : ℕ}

namespace Mix

open Equiv

theorem permute (x y : H → ℝ) (w : L → ℝ) (T : Finset (Fin g))
    (z : Match.Words H L g) (σ τ : Perm (Fin g)) :
    mixed x y w T (z.1 ∘ σ,z.2 ∘ τ) =
      mixed x y w (T.map σ.toEmbedding) z := by
  simp only [mixed,Match.pair,prod_mul_distrib,Function.comp_apply]
  refine congrArg₂ (· * ·) ?_ (Equiv.prod_comp τ (fun i => w (z.2 i)))
  refine Eq.trans ?_ (Equiv.prod_comp σ (fun i =>
    (if i ∈ T.map σ.toEmbedding then y else x) (z.1 i)))
  refine prod_congr rfl fun i _ => ?_
  simp

theorem sym_eval (x y : H → ℝ) (w : L → ℝ) (T : Finset (Fin g))
    (z : Match.Words H L g) :
    Match.sym (mixed x y w T) z = Match.av (fun σ : Perm (Fin g) =>
      mixed x y w (T.map σ.toEmbedding) z) := by
  rw [Match.sym_apply]
  exact Match.av_congr fun σ => (Match.av_congr (fun τ => permute x y w T z σ τ)).trans
    (Match.av_const _)

theorem inner_av {J U : Type} [Fintype J] [Fintype U] (v : J → ℝ) (f : U → J → ℝ) :
    v ⬝ᵥ (fun i => Match.av (fun j => f j i)) = Match.av (fun j => v ⬝ᵥ f j) := by
  simp only [dotProduct]
  rw [Match.av_sum]
  exact sum_congr rfl fun i _ => (Match.av_smul (fun j => f j i) (v i)).symm

theorem av_mass {J U : Type} [Fintype J] [Fintype U] [Nonempty U]
    {M : ℝ} (f : U → J → ℝ) (hf : ∀ i, Match.mass (f i) ≤ M) :
    Match.mass (fun j => Match.av (fun i => f i j)) ≤ M := by
  let b : J → ℝ := fun j => Match.av (fun i => f i j)
  have hb (i : U) : 2 * (b ⬝ᵥ f i) ≤ b ⬝ᵥ b + M := by
    have h := Match.mass_nonneg (b - f i)
    rw [Match.mass,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (f i) b] at h
    have hi : f i ⬝ᵥ f i ≤ M := hf i
    linarith only [h,hi]
  have h : Match.av (fun i => 2 * (b ⬝ᵥ f i)) ≤
      Match.av (fun _ : U => b ⬝ᵥ b + M) := by
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hb i) (by positivity)
  rw [Match.av_smul,← inner_av b f,Match.av_const] at h
  change 2 * (b ⬝ᵥ b) ≤ b ⬝ᵥ b + M at h
  change b ⬝ᵥ b ≤ M
  linarith only [h]

end Mix

end LogRank.Frost
