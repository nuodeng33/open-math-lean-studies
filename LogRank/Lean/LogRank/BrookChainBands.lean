module

public import LogRank.BrookChainPrice
public import LogRank.BrookRatesCut

/-! Turn an entire upper tail of inputs against a lower prefix of outputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical
variable {Z : Type} [Fintype Z] {d : ℕ} {v : Coef Z d}

open Sobolev
variable {I : Type} {N l i : ℕ} {f g : Coef Z d}

def tailBand (u : I → ℕ) (i : ℕ) : Matrix I I ℝ :=
  diagonal fun x => if i ≤ u x then 1 else 0

theorem tailBand_succ (u : I → ℕ) (i : ℕ) :
    tailBand u (i+1) = 1 - prefixBand u i := by
  ext x y
  by_cases hx : x = y
  · subst y
    rw [tailBand, Matrix.sub_apply, prefixBand, diagonal_apply_eq, diagonal_apply_eq,
      Matrix.one_apply_eq]
    split_ifs <;> first | omega | norm_num
  simp [tailBand,prefixBand,hx]

theorem output_below (v : Coef Z d) (hn : l ≤ N)
    (hf : ∀ x, |f x| ≤ 1) (hz : ∀ x, l < band v N x → f x = 0) :
    ∃ C, (diagonal f)ᵀ = (Q v)ᵀ * kernel v * C ∧ Cost C (((16:ℝ)^l)^2) := by
  rw [diagonal_transpose]
  apply band_preimage v N
  · exact fun x h => hz x (lt_of_le_of_lt hn h)
  intro x _
  by_cases h : band v N x ≤ l
  · exact (mul_le_of_le_one_left (by positivity) (hf x)).trans
      (pow_le_pow_right₀ (by norm_num) h)
  rw [hz x (lt_of_not_ge h), abs_zero, zero_mul]
  positivity

theorem input_above (v : Coef Z d) (hi : 0 < i)
    (hg : ∀ x, |g x| ≤ 1) (hz : ∀ x, band v N x < i → g x = 0) :
    Cost ((diagonal g)ᵀ * ((Q v)ᵀ * kernel v)) (((16:ℝ)/16^i)^2) := by
  rw [diagonal_transpose]
  apply band_residual v N
  · intro x h
    exact hz x (by omega)
  intro x h
  by_cases hu : band v N x < i
  · rw [hz x hu, abs_zero]
    positivity
  apply (hg x).trans
  rw [div_mul_eq_mul_div, ← pow_succ', Nat.sub_add_cancel h, one_le_div (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) (le_of_not_gt hu)

variable {J : Type} [Fintype J] [DecidableEq J] {A : Matrix (Key Z d) (Key Z d × J) ℝ} {a : ℝ}

theorem ChainBound.bands (h : ChainBound ((Q v)ᵀ * kernel v) A a)
    (hl : l < i) (hi : i ≤ N+1)
    (hf : ∀ x, |f x| ≤ 1) (hfz : ∀ x, l < band v N x → f x = 0)
    (hg : ∀ x, |g x| ≤ 1) (hgz : ∀ x, band v N x < i → g x = 0) :
    Cost (Exchange.turn (diagonal f * A * kronecker (diagonal g) (1 : Matrix J J ℝ)))
      (a^2 * (16*(16:ℝ)^l/16^i)^2) := by
  obtain ⟨C,ho,hc⟩ := output_below v (show l ≤ N by omega) hf hfz
  have hs := input_above v (show 0 < i by omega) hg hgz
  refine (h.turn_cost ho hs hc (sq_nonneg _)).weaken (le_of_eq ?_)
  ring

theorem ChainBound.exact_bands (h : ChainBound ((Q v)ᵀ * kernel v) A a)
    (hl : l < i) (hi : i ≤ N+1) :
    Cost (Exchange.turn (exactBand (band v N) l * A *
        kronecker (exactBand (band v N) i) (1 : Matrix J J ℝ)))
      (a^2 * (16*(16:ℝ)^l/16^i)^2) := by
  unfold exactBand
  rw [Subsingleton.elim (fun x y : Key Z d => Classical.propDecidable (x = y))
    (inferInstance : DecidableEq (Key Z d))]
  apply h.bands hl hi
  · intro x
    split <;> norm_num
  · intro x hx
    exact ite_eq_right hx.ne'
  · intro x
    split <;> norm_num
  · intro x hx
    exact ite_eq_right hx.ne

theorem ChainBound.cuts (h : ChainBound ((Q v)ᵀ * kernel v) A a)
    (hl : l < i) (hi : i ≤ N+1) :
    Cost (Exchange.turn (prefixBand (band v N) l * A *
        kronecker (tailBand (band v N) i) (1 : Matrix J J ℝ)))
      (a^2 * (16*(16:ℝ)^l/16^i)^2) := by
  unfold prefixBand tailBand
  rw [Subsingleton.elim (fun x y : Key Z d => Classical.propDecidable (x = y))
    (inferInstance : DecidableEq (Key Z d))]
  apply h.bands hl hi
  · intro x
    split <;> norm_num
  · intro x hx
    exact ite_eq_right (not_le.mpr hx)
  · intro x
    split <;> norm_num
  · intro x hx
    exact ite_eq_right (not_le.mpr hx)

end LogRank.Square.Fast.Brook
