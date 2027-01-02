module

public import LogRank.FoldRank
public import LogRank.JadeCombined

/-! Return to the same physical observation with zero right factor before choosing a new spectral target. -/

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

open Square.Fast.Brook (bandTime)


def floorCost (K d k : ℕ) (δ : ℝ) :=
  4 * coefficient K d (2*k) + 20*((d:ℝ)+1)*δ^2

theorem Tested.all_letters (h : 2*k ≤ d) (hW : G ≤ W) (hc : 1 ≤ α)
    (hl : 2*(k:ℝ) ≤ D) (ht : (2*(k:ℝ)/D)^k ≤ δ) (hθ : |θ| ≤ δ)
    (hf : en f ≤ 1) {U : Matrix (Key Z d) H ℝ}
    (hw : Tested w G z x (damp Z d D *ᵥ f) θ D K (2*k) ρ U)
    (hη : floorCost K d k δ ≤ η^2)
    (hs : 1 ≤ s) (hsk : s ≤ 2*k) (H₀ : Op Z (2*k)) (hH : Contractive H₀) :
    let g := shortInput h f α D
    let P := squeeze h (F₀ w W (α • (D • z)) x)
    α^(2*s) * en (read (P*H₀) (concat g g) s) ≤ η^2*(1+Angle.mass H₀) := by
  intro g P
  let Y := expandProbe h (F₀ w W (α • (D • z)) x) H₀
  have hp (i) : Y.col i ∈ pos w G (α • (D • z)) x := by
    apply pos_mono w _ _ _ hW
    unfold Y expandProbe
    rw [Matrix.mul_assoc,Matrix.mul_assoc]
    exact F₀_mem w _ _ _ _
  have h₀ (i) : Y (empty Z d) i = 0 := (hp i).2
  have hu : Moment.Contractive (boost α Y) :=
    boost_short hc (expandProbe_short h (F₀_short w _ _ x) hH) h₀
  have hq (i) : (boost α Y).col i ∈ pos w G (D • z) x :=
    Submodule.smul_mem _ α (damp_pos w G _ x (zero_lt_one.trans_le hc).ne' (hp i))
  have hsD : (s:ℝ) ≤ D := (show (s:ℝ) ≤ 2*k by exact_mod_cast hsk).trans hl
  have hm := (hw.zero _ hu hq hsk hsD).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((boost_mass hc h₀).trans
      (expandProbe_mass h (F₀_short w _ _ x) H₀)) zero_le_two) (coefficient_nn K d (2*k)))
  apply (trim hW h hf hl ht hθ hc hs hsk H₀ hH hm).trans
  have hp : 0 ≤ Angle.mass H₀ := by rw [Angle.mass_sum]; positivity
  have hb : 0 ≤ 20*((d:ℝ)+1)*δ^2 := by positivity
  unfold floorCost at hη
  linarith only [hη,coefficient_nn K d (2*k),mul_le_mul_of_nonneg_right hη hp,
    mul_nonneg hb hp]

end LogRank.Fold
