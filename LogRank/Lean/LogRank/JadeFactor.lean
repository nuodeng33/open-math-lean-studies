module

public import LogRank.JadeLift

/-! Factor any normalized matrix of letters through the same filter used on every tensor coordinate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
variable {Z : Type} [Fintype Z] {d k n s j N m : ℕ}
    {f u v : Coef Z d} {P H B C : Op Z d} {R L X η ξ t : ℝ}


theorem peel (hr : 1 ≤ R) (hc : Cost C ((R/16)^2))
    (he : (Q u)ᵀ * kernel u * C = B) (hb : Contractive B) (N : ℕ) :
    ∃ A : Op Z d, dial u N R * A = B ∧ Cost A 10 := by
  have hp : 0 < R := zero_lt_one.trans_le hr
  let F := diagonal fun i => free R (band u N i)
  let G := diagonal fun i => late R (band u N i)
  have hf : Cost (F * B) (2^2 * 1) := (free_cost hr u N).comp (cost_one hb) (by norm_num)
  have hg : Cost (G * B) 1 := by
    rw [← he,← Matrix.mul_assoc]
    apply ((late_cost hp u N).comp hc (sq_nonneg _)).weaken
    rw [← mul_pow,div_mul_div_cancel₀ hp.ne']
    norm_num
  refine ⟨(F+G)*B,?_,?_⟩
  · rw [← Matrix.mul_assoc,show dial u N R * (F+G) = 1 from unmask hp u N,Matrix.one_mul]
  intro x
  rw [Matrix.add_mul,add_mulVec]
  apply (en_add _ _).trans
  linarith only [hf x,hg x]

theorem factor (hu : central u) (hr : 1 ≤ R) (hc : Cost C ((R/16)^2))
    (he : kernel u * C = H) (hh : Contractive H) (N : ℕ) :
    ∃ A : Op Z d, letter (Q u) * dial u N R * A = down Z d * H ∧ Cost A 10 := by
  obtain ⟨A,hA,ha⟩ := peel hr hc (u := u) (by rw [Matrix.mul_assoc,he])
    (projected_short (Q_short u).trans hh) N
  refine ⟨A,?_,ha⟩
  rw [letter_eq,Matrix.mul_assoc _ (dial _ _ _),hA,Matrix.mul_assoc,
    ← Matrix.mul_assoc (Q u),Q_left,Matrix.one_mul,Matrix.mul_assoc,← he,
    ← Matrix.mul_assoc (center Z d),center_kernel hu]

end LogRank.Jade
