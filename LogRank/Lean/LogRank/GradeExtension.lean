module

public import LogRank.GradeSample

/-! Append retained rows of the projected tests to the rescaled original alphabet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

variable [Fintype Z] (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (γ β : ℝ)
    (R : X → Matrix (Key Z d) (Key Z d) ℝ) (S : ℝ) (x : X)

def probes (i : X) := F₀ (d := d) w G (γ • β • z) i * R i

def enlarge : X → W Z d → ℝ := addLetters w G (β • z) (probes w G z γ β R) S

def transfer := E₀ (d := d) (next w G) G (enlarge w G z γ β R S) x * J Z d

theorem probes_pos (i : X) (p : Key Z d) :
    (probes w G z γ β R i).col p ∈ pos w G (γ • β • z) i :=
  F₀_mem _ _ _ _ ((R i).col p)

theorem probes_mass : Angle.mass (probes w G z γ β R x) ≤ Angle.mass (R x) :=
  (F₀_short w G (γ • β • z) x).mass _

theorem enlarge_bound (hr : Angle.mass (R x) ≤ 1) :
    let u := enlarge w G z γ β R S x
    u ⬝ᵥ u ≤ (β • z x) ⬝ᵥ (β • z x) + S^2 :=
  addLetters_bound w G (β • z) (probes w G z γ β R) S x
    ((probes_mass w G z γ β R x).trans hr)

theorem transfer_short : Contractive (transfer w G z γ β R S x) := by
  intro v
  rw [test,transfer,← mulVec_mulVec]
  exact (E₀_short _ _ _ _ _).trans (J_contractive _ _ _)

theorem transfer_read (v : Key (W Z d) d → ℝ) :
    (transfer w G z γ β R S x)ᵀ *ᵥ v =
      (J Z d)ᵀ *ᵥ E₀ (next w G) G (enlarge w G z γ β R S) x *ᵥ v := by
  rw [transfer,transpose_mul,E₀_symm,← mulVec_mulVec]

theorem residual {a c : Key Z d → ℝ} (h : a-c ∈ broad w G z x) :
    a - E₀ w G z x *ᵥ a = c - E₀ w G z x *ᵥ c := by
  have h₁ := E₀_fix w G z x h
  rw [mulVec_sub] at h₁
  rw [← sub_eq_zero,sub_sub_sub_comm,h₁,sub_self]

end LogRank.Grade
