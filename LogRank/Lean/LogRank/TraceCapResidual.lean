module

public import LogRank.TraceCapColumns

/-! Compress the short Hankel matrix after discarding high weights on both indices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.TraceCap

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square
variable {X Z : Type} [Fintype Z] {j d D k G W : ℕ} {w : Z → ℕ} {a ε L ξ c : ℝ}
    {z : X → Z → ℝ} {x : X} {f : Key Z d → ℝ} {v : Key Z D → ℝ}

theorem supported (hf : Low w W f) : hankel f * screen w W d = hankel f := by
  ext a b
  rw [screened]
  split
  · rfl
  next hb =>
    simp only [hankel,of_apply]
    split
    · rfl
    rcases le_or_gt (a.val.length+b.val.length) d with hh|hh
    · refine Eq.trans ?_ (merge_read a b hh f).symm
      symm
      apply hf
      rw [wt,Jet.append,List.map_append,List.sum_append]
      change W < wt w a + wt w b
      omega
    exact (merge_zero_long _ _ hh _).symm

theorem screened_snapshot (h : j ≤ d) (hd : d ≤ D) (v : Key Z D → ℝ) :
    keyPad Z h * hankel (truncate (h.trans hd) (low w W v)) =
      (snapshot hd v - snapshot hd (missed w W j v)) * (keyPad Z h * screen w W j) := by
  have hp : Low w W (truncate (h.trans hd) (low w W v)) :=
    fun b hb => low_low w W v (embed Z (h.trans hd) b) hb
  rw [← split_snapshot,← cutoff_diff,split_snapshot,← Matrix.mul_assoc,← deeper_snapshot,
    Matrix.mul_assoc,supported hp]

theorem residual (h : j ≤ d) (hd : d ≤ D) (hd' : d+d ≤ D) (hv : v ∈ broad w (2*W) z x) :
    let M := hankel (truncate (h.trans hd) (low w W v))
    M - squeeze h (F₀ w W z x) * M =
      (keyPad Z h)ᵀ * (1-F₀ (d := d) w W z x) *
        (-(snapshot hd (missed w W j v))) * (keyPad Z h * screen w W j) := by
  intro M
  have hp := keeps h hd hd' hv
  have he : M = (keyPad Z h)ᵀ * (keyPad Z h * M) := by
    rw [← Matrix.mul_assoc,keyPad_norm,Matrix.one_mul]
  unfold squeeze
  rw [Matrix.mul_assoc _ (keyPad Z h) M]
  conv_lhs => lhs; rw [he]
  have hm : keyPad Z h * M =
      (snapshot hd v - snapshot hd (missed w W j v)) * (keyPad Z h * screen w W j) :=
    screened_snapshot h hd v
  rw [hm]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_neg,
    Matrix.mul_assoc,Matrix.neg_mul]
  simp only [Matrix.mul_assoc] at hp
  rw [hp]
  abel

end LogRank.Grade.TraceCap
