module

public import LogRank.IvorySquare
public import LogRank.IvoryShort

/-! The original quadratic input survives a change of alphabet with all parameters fixed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Ivory

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Fold

variable {Z V : Type} [Fintype Z] [Fintype V] {d : ℕ}
variable {k m : ℕ} {L η ξ : ℝ} {f : Coef Z d} {P : Op Z d}

omit [Fintype V] in
theorem lift_degree (e : Z ↪ V) (hf : DegreeLE f k) :
    DegreeLE (inject d e *ᵥ f) k := by
  intro w hw
  by_cases h : w ∈ Set.range (along d e)
  · obtain ⟨u,rfl⟩ := h
    rw [inject_mulVec]
    exact hf u (by rwa [along_length] at hw)
  exact inject_zero e f w h

omit [Fintype V] in
theorem lift_dilate (e : Z ↪ V) (r : ℝ) (f : Coef Z d) :
    dilate r (inject d e *ᵥ f) = inject d e *ᵥ dilate r f := by
  funext w
  by_cases h : w ∈ Set.range (along d e)
  · obtain ⟨u,rfl⟩ := h
    simp only [dilate,inject_mulVec,along_length]
  simp only [dilate,inject_zero e _ _ h,mul_zero]

theorem lift_obs (e : Z ↪ V) (a : Jade.Input m k L η ξ f P)
    (s : ℕ) (h₁ : 1 ≤ s) (h₂ : s ≤ d) (A : Op V d) (ha : Contractive A) :
    L^(2*s) * en (read (lift e P*A)
      (concat (inject d e *ᵥ f) (inject d e *ᵥ f)) s) ≤ η^2*(1+Angle.mass A) := by
  rw [← inject_concat,read_inject,← Matrix.mul_assoc,pull_lift,Matrix.mul_assoc]
  have ht := (inject_short d e).trans
  have hd : Contractive ((inject d e)ᵀ * A) := by
    intro v
    rw [test,← mulVec_mulVec]
    exact (ht _).trans (ha v)
  exact (observation a s h₁ h₂ hd).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (ht.mass A) _) (sq_nonneg _))

theorem lift_input (e : Z ↪ V) (a : Jade.Input m k L η ξ f P) :
    Jade.Input m k L η ξ (Fold.inject d e *ᵥ f) (lift e P) where
  power := a.power
  pos := a.pos
  order := a.order
  short := lift_degree e a.short
  zero := by rw [← along_empty d e,inject_mulVec,a.zero]
  damped := by rw [lift_dilate,inject_en]; exact a.damped
  scale := a.scale
  room := a.room
  length := a.length
  price := a.price
  fee := a.fee
  pay := a.pay
  shrink := lift_short e a.shrink
  empty_row := lift_empty e a.empty_row
  obs := lift_obs e a

end LogRank.Ivory
