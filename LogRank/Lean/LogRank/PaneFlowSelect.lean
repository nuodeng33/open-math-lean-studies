module

public import LogRank.PaneFlowInput

/-! The joint restricted law before selecting the spectral dimensions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneFlow

open Finset Real Matrix Jet Moment
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]


variable {K e : ℕ} {T : Finset Y} {v : Y → H → ℝ} {Q : Matrix Z (H × L) ℝ}

structure Selected (K : ℕ) (U : Finset Y) (x : Y → H → ℝ) (y : Y → L → ℝ)
    (z : Y → Z → ℝ) (Q : Matrix Z (H × L) ℝ) : Prop where
  nonempty : U.Nonempty
  short : Contractive Q
  xunit : ∀ i ∈ U, x i ⬝ᵥ x i ≤ 1
  yunit : ∀ i ∈ U, y i ⬝ᵥ y i ≤ 1
  zunit : ∀ i ∈ U, z i ⬝ᵥ z i ≤ 1
  left : Steady K U x
  right : Steady K U y
  signal : ∀ i ∈ U, 1 / (K:ℝ)^1200 ≤ value Q (z i) (x i) (y i)
  mean : ∀ w : L → ℝ, w ⬝ᵥ w = 1 →
    avg U (fun i => test Q (tens (x i) w)) ≤ 5 / (K:ℝ)^4000

theorem Input.selected (h : Input K e T v Q) (hK : 2^256 ≤ K) (he : e^8 ≤ K) :
    ∃ U ⊆ T, ∃ (x : Y → H → ℝ) (y : Y → L → ℝ) (z : Y → Z → ℝ),
       Selected K U x y z Q := by
  obtain ⟨B,x,y,z,hs,hb,hc,hx,hy,hv,hz,hn⟩ := h.select hK
  obtain ⟨U,hu,hg,hl,hr⟩ := prepare_pair hK he h.left h.right hb hx hy
  have h₁ : U.Nonempty := hl.1
  have h₂ : T.card * exp (-(K:ℝ)^164000) ≤ (U.card : ℝ) := by
    apply le_trans (mul_le_mul_of_nonneg_left (exp_reduce (big hK)
      (by decide : 6000 < 164000) (by decide : 162000 < 164000)) (Nat.cast_nonneg _))
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans hg
  refine ⟨U,hu.trans hs,x,y,z,h₁,h.short,fun i _ => hx i,fun i _ => hy i,
    fun i hi => hz i (hu hi),hl,hr,fun i hi => hn i (hu hi),?_⟩
  intro w hw
  apply le_trans _ (h.mean hK (hu.trans hs) h₁ h₂ w hw)
  exact (avg_congr (fun i hi => by rw [hv i (hu hi)])).le

end LogRank.PaneFlow
