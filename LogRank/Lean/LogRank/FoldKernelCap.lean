module

public import LogRank.FoldKernelTrim

/-! A single estimate for a capped moment kernel across two alphabets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Matrix Jet Compression Grade Square Square.Fast
open scoped Classical

variable {Z V : Type} [Fintype Z] [Fintype V] {d D : ℕ}
    {w : Z → ℕ} {u : V → ℕ} {r : Z → ℝ} {s : V → ℝ}

abbrev cap (h : d ≤ D) (w : Z → ℕ) (G : ℕ) (r : Z → ℝ) (v : Key Z D → ℝ) : Op Z d :=
  Sobolev.kernel (truncate h (low w G (attenuate r v)))

theorem cap_mass (h : d ≤ D) (w : Z → ℕ) (G : ℕ) (hr : ∀ i, 1 ≤ r i)
    (v : Key Z D → ℝ) :
    Angle.mass (cap h w G r v) ≤ ((16:ℝ)^d)^2 * (((d:ℝ)+1)*en v) := by
  refine (kernel_mass _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (truncate_en _ h).trans ((low_short _ _ _).trans (attenuate_en hr v))

theorem cap_inject (h : d ≤ D) (G : ℕ) (e : Z ↪ V)
    (hw : ∀ a, u (e a) = w a) (he : ∀ a, s (e a) = r a) (v : Key Z D → ℝ) :
    cap h u G s (inject D e *ᵥ v) = inject d e * cap h w G r v * (inject d e)ᵀ := by
  unfold cap
  rw [attenuate_inject e he,low_inject G e hw,truncate_inject,kernel_inject]

theorem cap_sub (h : d ≤ D) (w : Z → ℕ) (G : ℕ) (r : Z → ℝ) (v y : Key Z D → ℝ) :
    cap h w G r (v-y) = cap h w G r v - cap h w G r y := by
  unfold cap
  rw [← kernel_sub]
  apply congrArg Sobolev.kernel
  funext a
  simp only [truncate,low,attenuate,Pi.sub_apply,sub_div]
  split_ifs <;> simp

theorem cap_diff_mass (h : d ≤ D) (G : ℕ) (e : Z ↪ V)
    (hw : ∀ a, u (e a) = w a) (he : ∀ a, s (e a) = r a) (hs : ∀ i, 1 ≤ s i)
    (v : Key V D → ℝ) (y : Key Z D → ℝ) :
    Angle.mass (cap h u G s v - inject d e * cap h w G r y * (inject d e)ᵀ) ≤
      ((16:ℝ)^d)^2 * (((d:ℝ)+1)*en (v - inject D e *ᵥ y)) := by
  rw [← cap_inject h G e hw he,← cap_sub]
  exact cap_mass _ _ _ hs _

theorem cap_diff_cost (h : d ≤ D) (G : ℕ) (e : Z ↪ V)
    (hw : ∀ a, u (e a) = w a) (he : ∀ a, s (e a) = r a) (hs : ∀ i, 1 ≤ s i)
    (v : Key V D → ℝ) (y : Key Z D → ℝ) :
    Cost (cap h u G s v - inject d e * cap h w G r y * (inject d e)ᵀ)
      (((16:ℝ)^d)^2 * (((d:ℝ)+1)*en (v - inject D e *ᵥ y))) :=
  (mass_cost _).weaken (cap_diff_mass h G e hw he hs v y)

end LogRank.Fold
