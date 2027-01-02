module

public import LogRank.FoldResolve

/-! A fit need only agree with the short Hankel measurement up to a small Frobenius residual. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}
    {x : X} {K m n h l W a N t : ℕ}


open Drift (coefficient regularizer)
open Square.Fast
open Square.Fast.DoubleMark (boost boost_short boost_mass boost_energy)
variable {ρ δ ε θ α R t₀ η : ℝ} {a₀ : ℕ → ℝ} {f : Key Z d → ℝ} {v : Key Z n → ℝ}
    {s : ℕ} {H₀ B₀ : Op Z h}

open Grade.DoubleMark (lowBand_scale squeeze_empty)
open Grade.TraceCap (Scaled missed central_low)
open Grade.BasinCap (band_damping)


theorem optic_distance (p : h ≤ d) (W : ℕ) (w : Z → ℕ) (z : X → Z → ℝ)
    (x : X) (hc : 1 ≤ α) (A B : Op Z h) :
    Angle.mass (boost α (expandProbe p (F₀ w W z x) A) -
        boost α (expandProbe p (F₀ w W z x) B)) ≤ Angle.mass (A-B) := by
  rw [← boost_sub]
  have he : expandProbe p (F₀ w W z x) A - expandProbe p (F₀ w W z x) B =
      expandProbe p (F₀ w W z x) (A-B) := by
    rw [expandProbe,expandProbe,expandProbe,Matrix.mul_sub,Matrix.sub_mul]
  rw [he]
  have hz (i) : (expandProbe p (F₀ w W z x) (A-B)) (empty Z d) i = 0 := by
    unfold expandProbe
    rw [Matrix.mul_assoc,Matrix.mul_assoc]
    exact (F₀_mem w W z x _).2
  exact (boost_mass hc hz).trans (expandProbe_mass p (F₀_short w W _ x) _)

theorem optic_offset (p : h ≤ d) (hd : d ≤ n) (hD : d+d ≤ n)
    (ha : ∀ i, 1 ≤ a₀ i) (hc : 1 ≤ α)
    (hr : Scaled (a₀ ∘ w) w W h n ε)
    (hv : v ∈ broad w (2*W) (lens a₀ w z) x) (hn : en v ≤ 1)
    (hb : Cost B₀ (R^2)) {μ : ℝ}
    (hm : Angle.mass (H₀ - hankel (core (p.trans hd) w W a₀ v) * B₀) ≤ μ) :
    Angle.mass (boost α (expandProbe p (F₀ w W z x) H₀) -
        (optic p (p.trans hd) W ha hc).act w v * opticRight p B₀) ≤
      2 * (μ + (R*ε)^2) := by
  let U := hankel (core (p.trans hd) w W a₀ v) * B₀
  let V := boost α (expandProbe p (F₀ w W z x) U)
  have hv' : Angle.mass (V - (optic p (p.trans hd) W ha hc).act w v * opticRight p B₀) ≤
      (R*ε)^2 := optic_scaled p hd hD ha hc hr hv hn rfl hb
  rw [← sub_add_sub_cancel _ V]
  exact (Drift.mass_pair _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add ((optic_distance p W w z x hc H₀ U).trans hm) hv') zero_le_two)

end LogRank.Fold
