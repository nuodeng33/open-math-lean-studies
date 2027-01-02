module

public import LogRank.FlintResidual

/-! A posterior contraction can leave the chosen range. Only its squared residual enters the extra charge. -/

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


def offsetArm (K h : ℕ) (ρ ε R M μ N : ℝ) :=
  min (2*N)
    (regularizer K * ((opticScale h)^2 * M) +
      2 * (2*(μ + (R*ε)^2) + (opticScale h*R)^2 * (2*(1-ρ))))

theorem Tested.offset (p : h ≤ d) (hd : d ≤ n) (hD : d+d ≤ n)
    (hG : G ≤ W) (ha : ∀ i, 1 ≤ a₀ i) (hc : 1 ≤ α)
    (hr : TraceCap.Scaled (a₀ ∘ w) w W h n ε)
    (hv : v ∈ broad w (2*W) (lens a₀ w (α • (D • z))) x) (hn : en v ≤ 1)
    (ht : Tested w G z x f θ D K j ρ ((optic p (p.trans hd) W ha hc).act w v))
    (hs : s ≤ j) (hsD : (s:ℝ) ≤ D)
    (hH : Contractive H₀) {μ : ℝ}
    (he : Angle.mass (H₀ - hankel (core (p.trans hd) w W a₀ v) * B₀) ≤ μ)
    (hb : Cost B₀ (R^2)) {M : ℝ} (hM : Angle.mass B₀ ≤ M) :
    let Y := expandProbe p (F₀ w W (α • (D • z)) x) H₀
    en (read (boost α Y) (concat f f + θ • f) s) ≤
      coefficient K d j * offsetArm K h ρ ε R M μ (Angle.mass H₀) := by
  intro Y
  have hp (i) : Y.col i ∈ pos w G (α • (D • z)) x := by
    apply pos_mono w _ _ _ hG
    unfold Y expandProbe
    rw [Matrix.mul_assoc,Matrix.mul_assoc]
    exact F₀_mem w _ _ _ _
  have h₀ (i) : Y (empty Z d) i = 0 := (hp i).2
  have hu : Moment.Contractive (boost α Y) :=
    boost_short hc (expandProbe_short p (F₀_short w _ _ x) hH) h₀
  have hq (i) : (boost α Y).col i ∈ pos w G (D • z) x :=
    Submodule.smul_mem _ α (damp_pos w G _ x (zero_lt_one.trans_le hc).ne' (hp i))
  rw [offsetArm,mul_min_of_nonneg _ _ (coefficient_nn K d j)]
  refine le_min ((ht.zero _ hu hq hs hsD).trans ?_) ?_
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((boost_mass hc h₀).trans (expandProbe_mass p (F₀_short w _ _ x) H₀))
      zero_le_two) (coefficient_nn K d j)
  apply (ht _ _ hu hq s hs hsD _ _ (sq_nonneg _) (opticRight_cost p hb)).trans
  have h₁ : Angle.mass (opticRight p B₀) ≤ (opticScale h)^2 * M :=
    (opticRight_mass p B₀).trans (mul_le_mul_of_nonneg_left hM (sq_nonneg _))
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by unfold regularizer; positivity))
    (mul_le_mul_of_nonneg_left (add_le_add
      (optic_offset p hd hD ha hc hr hv hn hb he) le_rfl) zero_le_two)) (coefficient_nn K d j)

end LogRank.Fold
