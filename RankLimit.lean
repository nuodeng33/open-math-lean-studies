module

public import RankRecovery

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Rank
variable {U V : Dict (Ambient n) m} {x y z : Code m} {C : Fin m → Code m}
  {s h e a B γ : ℝ}

open Sparse
open scoped Sparse
variable {π : Measure (Finset (Fin m))} {ν : Measure ℝ}
  [IsProbabilityMeasure π] [IsProbabilityMeasure ν]

variable {α c g A : ℝ}

/-- Explicit O(√λ), rather than just an infinitesimal reciprocal. -/
theorem fixed_rate (m : ℕ) (hs : 0 < s) (ha : 0 < a) (hγ : 0 < γ) (hα : 0 < α)
    (hA : 0 < A) (hl : 0 ≤ lam) :
    resolution m s a γ α A lam A ≤
      (err 1 A γ a + delta m (height A γ a) s (err 1 A γ a) A 1 A α) * Real.sqrt lam := by
  let e₁ := err 1 A γ a
  let d₁ := delta m (height A γ a) s e₁ A 1 A α
  have he : err lam A γ a = e₁ * Real.sqrt lam := by
    unfold e₁ err
    rw [mul_div_assoc lam A γ,Real.sqrt_mul hl]
    ring
  have hd : delta m (height A γ a) s (err lam A γ a) A lam A α = d₁ * Real.sqrt lam := by
    unfold d₁ delta D0
    rw [he,show ((2 : ℕ) : ℝ) * lam * A = lam * (((2 : ℕ) : ℝ)*A) by ring, Real.sqrt_mul hl]
    ring
  have hp : 0 ≤ e₁ := by unfold e₁ err; positivity
  have hq : 0 ≤ d₁ := by
    unfold d₁ delta D0 coeff height
    rw [sub_self]
    positivity
  rw [resolution,errCap,hd,he]
  change 1 - (1-e₁*Real.sqrt lam)/(1+d₁*Real.sqrt lam) ≤ (e₁+d₁)*Real.sqrt lam
  rw [sub_le_comm,le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ (e₁+d₁)*Real.sqrt lam by positivity)
    (show 0 ≤ d₁*Real.sqrt lam by positivity)]

theorem scaling {ι : Type*} {L : Filter ι} (m n : ℕ)
    {p v g : ι → ℝ} (A s a γ α : ℝ)
    (hp : Tendsto p L (𝓝 0))
    (hv : Tendsto (fun x => v x / p x) L (𝓝 0))
    (hg : Tendsto (fun x => g x / p x) L (𝓝 0)) :
    let B := fun x => inflated n A (p x) (v x) (g x)
    Tendsto (fun x => err (p x) (B x) γ a) L (𝓝 0) ∧
      Tendsto (fun x => resolution m s a γ α A (p x) (B x)) L (𝓝 0) := by
  intro B
  have hb : Tendsto B L (𝓝 A) := by
    have h := (((hv.const_mul (n:ℝ)).div_const 2).add hg).const_add A
    simp only [mul_zero,zero_div,add_zero] at h
    apply h.congr
    intro x
    dsimp [B,inflated]
    ring
  have he : Tendsto (fun x => err (p x) (B x) γ a) L (𝓝 0) := by
    simpa only [err,zero_mul,zero_div,Real.sqrt_zero,mul_zero] using
      ((((hp.mul hb).div_const γ).sqrt).const_mul ((2 : ℕ) : ℝ)).div_const a
  have hc : Tendsto (fun x => coeff m (height (B x) γ a) s) L
      (𝓝 (coeff m (height A γ a) s)) :=
    ((((hb.const_mul ((2 : ℕ) : ℝ)).div_const (a*γ)).const_mul (((2 : ℕ) : ℝ)*Real.sqrt m)).div_const s)
  have hd : Tendsto (fun x => delta m (height (B x) γ a) s (err (p x) (B x) γ a)
      A (p x) (B x) α) L (𝓝 0) := by
    have h := (((hb.sub_const A).add (hc.mul ((he.mul_const A).add
      (((hp.const_mul ((2 : ℕ) : ℝ)).mul hb).sqrt)))).add (he.const_mul A)).div_const α
    simpa only [delta,D0,sub_self,mul_zero,zero_mul,Real.sqrt_zero,add_zero,zero_div] using h
  have h := (((he.const_sub 1).div (hd.const_add 1) (by norm_num)).const_sub 1)
  exact ⟨he,by simpa only [resolution,errCap,Pi.div_apply,sub_zero,add_zero,div_one,sub_self] using h⟩

#print axioms fixed_rate
#print axioms scaling
end Rank
end Dictionary
