module

public import LogRank.PaneFlowMean
public import LogRank.PaneFlowGroup

/-! Selecting a positive pair of spectral bands and a common sublist. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneFlow

open Finset Real Matrix Jet Moment
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]


namespace Band
variable [DecidableEq H] [DecidableEq L] {K : ℕ} {x : Y → H → ℝ} {y : Y → L → ℝ}
    {U : Finset Y} (A : Spectrum x U) (B : Spectrum y U)
    {z : Y → Z → ℝ} {Q : Matrix Z (H × L) ℝ}

def size (j : ℕ) (i : Y) := test (incl A (slice A j))ᵀ (x i)

def Fits (K : ℕ) (j : ℕ) (i : Y) : Prop :=
  size A j i ≤ 4 * weight A j + 1 / (K:ℝ)^80000

theorem size_eq (j : ℕ) (i : Y) :
    size A j i = part A (slice A j) (x i) ⬝ᵥ part A (slice A j) (x i) :=
  (part_norm A (slice A j) (x i)).symm

theorem size_tail (hK : 2^256 ≤ K) (hx : Steady K U x) (j : ℕ) :
    (∑ i ∈ U, if 4*weight A j + 1 / (K:ℝ)^80000 < size A j i then (1:ℝ) else 0)
      ≤ U.card * exp (-(K:ℝ)^70000) :=
  hx.level hK _ (short A _).trans (by linarith only [slice_avg A j])

variable (h : Selected K U x y z Q)

include h in
theorem two_bounds (j r : ℕ) (i : Y) (hi : i ∈ U) :
    (score A B z Q j r i)^2 ≤ size A j i ∧
    (score A B z Q j r i)^2 ≤ size B r i := by
  rw [size_eq,size_eq]
  exact ⟨value_left h.short (h.zunit i hi) _
    ((part_short B _ _).trans (h.yunit i hi)),value_right h.short (h.zunit i hi)
    ((part_short A _ _).trans (h.xunit i hi)) _⟩

include h in
theorem choose_group {e : ℕ} (hK : 2^256 ≤ K) (he : e^8 ≤ K)
    (hl : Fintype.card H ≤ K^e) (hr : Fintype.card L ≤ K^e) :
    ∃ j r : ℕ, ∃ V ⊆ U, V.Nonempty ∧ (U.card:ℝ) ≤ V.card * (K:ℝ)^1202 ∧
      ∀ i ∈ V, 64/(K:ℝ)^1202 ≤ score A B z Q j r i ∧
        Fits A K j i ∧ Fits B K r i := by
  obtain ⟨n,hn,hc⟩ := band_count hK he
  obtain ⟨j,r,hm⟩ := mean_pair A B h hK hn (band_cutoff hc hK hl) (band_cutoff hc hK hr)
  have hf (i : Y) (hi : i ∈ U) : score A B z Q j r i ≤ 1 := by
    have hu := (two_bounds A B h j r i hi).1
    rw [size_eq] at hu
    have hh := hu.trans ((part_short A _ _).trans (h.xunit i hi))
    nlinarith only [hh]
  exact ⟨j,r,strong_group (big hK) h.nonempty (score A B z Q j r) (size A j) (size B r)
    _ _ hf hm (size_tail A hK h.left j) (size_tail B hK h.right r)⟩

end Band

end LogRank.PaneFlow
