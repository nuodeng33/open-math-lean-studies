module

public import TensorFrontiers.TR10.Cubic.Normalize.Closure

/-! Normalizing a finite collection of projective columns without changing a cubic sum. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

section Unit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def unitFactor (x : E) : ℂ := (‖x‖ : ℂ)⁻¹

def unitize (x : E) : E := unitFactor x • x

omit [NormedSpace ℂ E] in
theorem unitFactor_ne {x : E} (hx : x ≠ 0) : unitFactor x ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))

theorem unit_norm {x : E} (hx : x ≠ 0) : ‖unitize x‖ = 1 := by
  rw [unitize, unitFactor, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem unit_bound (x : E) : ‖unitize x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx, unitize]
  exact (unit_norm hx).le

theorem unit_limit {x : ℕ → E} {y : E} (h : ∀ᶠ s in atTop, x s ≠ 0)
    (hl : Tendsto (fun s => unitize (x s)) atTop (𝓝 y)) : ‖y‖ = 1 := by
  apply tendsto_nhds_unique hl.norm
  exact tendsto_const_nhds.congr' (h.mono fun _ hs => (unit_norm hs).symm)

theorem unit_subseq [ProperSpace E] (x : ℕ → E) (h : ∀ᶠ s in atTop, x s ≠ 0) :
    ∃ (y : E) (σ : ℕ → ℕ), StrictMono σ ∧ ‖y‖ = 1 ∧
      Tendsto (fun s => unitize (x (σ s))) atTop (𝓝 y) := by
  have hb (s : ℕ) : unitize (x s) ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact unit_bound _
  obtain ⟨y, _, σ, hσ, hy⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  exact ⟨y, σ, hσ, unit_limit (x := x ∘ σ) (hσ.tendsto_atTop.eventually h) hy, hy⟩

end Unit

def adjusted (w a : κ → ℂ) : κ → ℂ := fun j => w j / (a j)^3

def scaled (q : κ → ι → ℂ) (a : κ → ℂ) : κ → ι → ℂ := fun j => a j • q j

omit [DecidableEq κ] in
theorem cubes_adjusted (w a : κ → ℂ) (q : κ → ι → ℂ) (h : ∀ j, a j ≠ 0) :
    cubes (adjusted w a) (scaled q a) = cubes w q := by
  funext i j k
  simp only [cubes, tri, adjusted, scaled, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  calc
    _ = (w t / (a t)^3 * (a t)^3) * q t i * q t j * q t k := by
      rw [pow_succ, pow_two]
      ac_rfl
    _ = _ := by rw [div_mul_cancel₀ _ (pow_ne_zero _ (h t))]

omit [DecidableEq κ] in
theorem scaled_limit {w : ℕ → κ → ℂ} {q : ℕ → κ → ι → ℂ} {T : Cube ι}
    (h : Tendsto (fun s => cubes (w s) (q s)) atTop (𝓝 T)) (a : ℕ → κ → ℂ)
    (ha : ∀ᶠ s in atTop, ∀ k, a s k ≠ 0) :
    Tendsto (fun s => cubes (adjusted (w s) (a s)) (scaled (q s) (a s))) atTop (𝓝 T) :=
  h.congr' (ha.mono fun s hs => (cubes_adjusted (w s) (a s) (q s) hs).symm)

variable [Fintype ι] {T : Cube ι} {row : κ → ι} {col : κ → ι × ι}

/-- Simultaneously lift every projective column into a compact unit sphere. -/
theorem lifted {w : ℕ → κ → ℂ} {q : ℕ → κ → ι → ℂ}
    (h : Tendsto (fun s => cubes (w s) (q s)) atTop (𝓝 T))
    (hr : (sample row col T).det ≠ 0) :
    ∃ (u : ℕ → κ → ℂ) (A : ℕ → κ → ι → ℂ) (v : κ → ι → ℂ),
      Tendsto (fun s => cubes (u s) (A s)) atTop (𝓝 T) ∧
      Tendsto A atTop (𝓝 v) ∧ ∀ j, v j ≠ 0 := by
  let a (s : ℕ) (j : κ) := unitFactor (q s j)
  have hb (s : ℕ) : scaled (q s) (a s) ∈ Metric.closedBall (0 : κ → ι → ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun j => unit_bound (q s j)
  have he := eventual_regular h hr
  have ha : ∀ᶠ s in atTop, ∀ j, a s j ≠ 0 :=
    he.mono fun _ hs j => unitFactor_ne (nonzero hs j)
  obtain ⟨v, _, σ, hσ, hv⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  refine ⟨fun s => adjusted (w (σ s)) (a (σ s)), fun s => scaled (q (σ s)) (a (σ s)),
    v, (scaled_limit h a ha).comp hσ.tendsto_atTop, hv, fun j => ?_⟩
  have hn : ‖v j‖ = 1 := unit_limit (x := fun s => q (σ s) j)
    ((hσ.tendsto_atTop.eventually he).mono fun _ hs => nonzero hs j)
    (tendsto_pi_nhds.mp hv j)
  intro hz
  simp [hz] at hn

end TensorFrontiers.TR10.Cubic.Normalize
