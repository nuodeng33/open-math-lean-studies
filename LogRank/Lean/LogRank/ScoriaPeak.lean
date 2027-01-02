module

public import LogRank.ScoriaRecover
public import LogRank.ScoriaEnds
public import LogRank.Thermo

/-! The real peak on the selected pair is controlled by the observed square and the unheated error. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Scoria

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open Iris Mica Set Kelvin
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N N₀ j m l : ℕ}
    {u f : Coef Z h} {P : Op Z h} {A B : Matrix (Key Z h) I ℝ}
    {a b ρ ε δ t α μ η ξ κ₀ κ₁ X c e : ℝ} {times : T → ℝ}
    {old F : T → Op Z h} {z : Fin n → Ray u N₀ j} {φ : ℝ → ℝ}

structure Peak (u : Coef Z h) (B : Matrix (Key Z h) I ℝ) (κ₀ κ₁ α : ℝ)
    (N : ℕ) (f : Coef Z h) (φ : ℝ → ℝ) (c t : ℝ) : Prop where
  range : t ∈ Icc 0 (bandTime (N+1))
  greatest : ∀ s ∈ Icc 0 (bandTime (N+1)),
    value u B κ₀ κ₁ α N f φ c s ≤ value u B κ₀ κ₁ α N f φ c t
  control :
    let L := labels u B κ₀ κ₁ N
    let q := signal u B κ₀ κ₁ α N f
    let O := signal u B κ₀ κ₁ α N (concat f f)
    let T := bandTime (N+1)
    (t = T ∧ fourth h L c q T ≤ exp (6*c*h) * sqMean h (O T)) ∨
      (t < T ∧ fourth h L c q t ≤ 3*(sqMean h (O t) + sqMean h (O t - q t * q t)))

set_option maxHeartbeats 1200000 in
theorem choose (hs : Scale h m α c η) (hf : DegreeLE f k) (hk : k+k = h)
    (hr : Schedule (driverMatrix u B) h m (radius h α) (bandTime (N+1))
      (labels u B κ₀ κ₁ N) η)
    (hφ : UpperSlope (bandTime (N+1)) φ)
    (hφ' : ContinuousOn φ (Icc 0 (bandTime (N+1)))) :
    ∃ t, Peak u B κ₀ κ₁ α N f φ c t := by
  let q := signal u B κ₀ κ₁ α N f
  let O := signal u B κ₀ κ₁ α N (concat f f)
  have hq (t) : Within k (q t) := field_within hf _ _ _ _ _
  have ho (t) : Within h (O t) := showAt_within ..
  have hb := hr.budget (bandTime_nonneg _) hs.small hs.heat hs.upper
  obtain ⟨t,ht,hm,hv⟩ := hb.choose (P := q) (O := O) (track hs N u f B κ₀ κ₁)
    hq hk.le ho hs.upper (bandTime_nonneg _) hφ' hφ (stop hf hk hs.pos N u B κ₀ κ₁ α)
  refine ⟨t,ht,hm,hv.imp_right ?_⟩
  rintro ⟨hl,he⟩
  refine ⟨hl,he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num))⟩
  apply Celsius.tint_contract ((ho t).sub (((hq t).mul (hq t)).mono hk.le)) le_rfl
  intro i
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.heat)
    (g_pos _ _).le)

end LogRank.Scoria
