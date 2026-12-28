module

public import LogRank.TwiceCost
public import LogRank.TwiceNumbers

/-! Control the pairing on the true positive moment ball at a given word length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X : Type} {m D : ℕ} {δ θ L R ε : ℝ}
variable [Fintype Z] {p v : Key Z d → ℝ}

variable {z : X → Z → ℝ} {x : X} {B : ℝ}

omit [Fintype Z] in
theorem cut_positive (h : d ≤ D) {w : Key Z D → ℝ} (hw : w ∈ positive z x) :
    truncate h w ∈ positive z x := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i,rfl⟩ := hw
    have he : truncate h (Jet.erase (Jet.eval (z i-z x))) =
        Jet.erase (Jet.eval (d := d) (z i-z x)) := by
      rw [erase_eval,erase_eval,← eval_zero,← eval_zero]
      rfl
    rw [he]
    exact positive_eval z x i
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hw hv => exact Submodule.add_mem _ hw hv
  | smul a _ _ hv => exact Submodule.smul_mem _ a hv

def Ball (z : X → Z → ℝ) (x : X) (p : Key Z k → ℝ) (h : k ≤ m) (B : ℝ) :=
  ∀ v : Key Z m → ℝ, v ∈ positive z x → en v ≤ 1 → |p ⬝ᵥ truncate h v| ≤ B

theorem initial_ball (z : X → Z → ℝ) (x : X) (h : k ≤ m)
    {u : Key Z k → ℝ} (hB : 0 ≤ B) (hu : en u ≤ B^2) :
    Ball z x u h B := by
  intro w _ hw
  exact pair_abs hB ((mul_le_of_le_one_right (en_nn _) ((truncate_en w _).trans hw)).trans hu)

theorem Ball.extend {u : Key Z k → ℝ} {h : k ≤ m} (hb : Ball z x u h B)
    {r : ℝ} (hr : 0 < r) {w : Key Z m → ℝ} (hw : w ∈ positive z x)
    (he : en w ≤ r^2) : |u ⬝ᵥ truncate h w| ≤ r*B := by
  have hh : en (r⁻¹ • w) ≤ 1 := by
    rw [en_factor,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
    exact he
  have hv := hb _ ((positive z x).smul_mem r⁻¹ hw) hh
  change |u ⬝ᵥ r⁻¹ • truncate h w| ≤ B at hv
  rwa [dotProduct_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr] at hv

theorem interior_col {w : Key Z d → ℝ} (hδ : 0 ≤ δ) (hδ' : 2*δ ≤ 1)
    (hp : en p ≤ 1) (hw : en w ≤ 1) :
    en (PairTest.interior (dilate δ p) *ᵥ w) ≤ (4*δ^2)^2 :=
  (mass_cost _ _).trans ((mul_le_of_le_one_right (Angle.mass_nn _) hw).trans
    (interior_energy hδ hδ' hp))

end LogRank.PairTest
