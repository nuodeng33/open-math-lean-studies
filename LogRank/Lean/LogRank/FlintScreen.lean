module

public import LogRank.FlintRemove

/-! A single inequality controls extra test directions, the fit movement and the true projection error. -/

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


def screenCost (K d h s : ℕ) (ρ ε δ R M μ N a : ℝ) :=
  2 * (4^s * a * ((h:ℝ)+1) +
    2 * (coefficient K d h * offsetArm K h ρ ε R M μ N + 10*((d:ℝ)+1)*δ^2))

def Screen (K d s : ℕ) (ρ ε δ α : ℝ) (g u : Key Z h → ℝ) (P : Op Z h) : Prop :=
  ∀ H : Op Z h, Contractive H → (∀ i, H (empty Z h) i = 0) →
    ∀ B : Op Z h, ∀ (R M μ N a : ℝ), Cost B (R^2) → Angle.mass B ≤ M →
      Angle.mass (H - hankel u * B) ≤ μ → Angle.mass H ≤ N →
      0 ≤ a → Cost (H-P*H) a →
      α^(2*s) * en (read H (concat g g) s) ≤ screenCost K d h s ρ ε δ R M μ N a

theorem Tested.screen (h : 2*k ≤ d) (hd : d ≤ n) (hD : d+d ≤ n)
    (hW : G ≤ W) (ha₀ : ∀ i, 1 ≤ a₀ i) (hc : 1 ≤ α)
    (hl : 2*(k:ℝ) ≤ D) (ht : (2*(k:ℝ)/D)^k ≤ δ) (hθ : |θ| ≤ δ)
    (hf : en f ≤ 1)
    (hr : Scaled (a₀ ∘ w) w W (2*k) n ε)
    (hv : v ∈ broad w (2*W) (lens a₀ w (α • (D • z))) x) (hn : en v ≤ 1)
    (hw : Tested w G z x (damp Z d D *ᵥ f) θ D K (2*k) ρ
      ((optic h (h.trans hd) W ha₀ hc).act w v))
    (hs : 1 ≤ s) (hsk : s ≤ 2*k) :
    Screen K d s ρ ε δ α (shortInput h f α D) (core (h.trans hd) w W a₀ v)
      (squeeze h (F₀ w W (α • (D • z)) x)) := by
  intro H hH hz B R M μ N a hb hM he hN ha hA
  let g := shortInput h f α D
  let P := squeeze h (F₀ w W (α • (D • z)) x)
  have hsD : (s:ℝ) ≤ D := (show (s:ℝ) ≤ 2*k by exact_mod_cast hsk).trans hl
  have h₂ := hw.offset h hd hD hW ha₀ hc hr hv hn hsk hsD hH he hb hM
  have h₃ : α^(2*s) * en (read (P*H) (concat g g) s) ≤
      2 * (coefficient K d (2*k) * offsetArm K (2*k) ρ ε R M μ N + 10*((d:ℝ)+1)*δ^2) := by
    refine (trim hW h hf hl ht hθ hc hs hsk H hH h₂).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (min_le_min (mul_le_mul_of_nonneg_left hN zero_le_two)
        le_rfl) (coefficient_nn K d (2*k))) le_rfl) zero_le_two
  have hp : Contractive P := squeeze_short h (F₀_short _ _ _ _)
  have hp₀ (i) : P (empty Z (2*k)) i = 0 := squeeze_empty h w W _ x i
  have h₄ : α^(2*s) * en (read H (concat g g) s - read (P*H) (concat g g) s) ≤
      4^s * a * (((2*k:ℕ):ℝ)+1) :=
    read_defect hc hsk (band_damping h (by omega) hf hc hl) hH (projected_short hp hH)
      hz (fun i => by simp [Matrix.mul_apply,hp₀]) ha hA
  have h₅ (u a : (Fin s → Key Z (2*k)) → ℝ) :
      en u ≤ 2 * (en (u-a) + en a) := by simpa using en_add (u-a) a
  apply (mul_le_mul_of_nonneg_left (h₅ _ (read (P*H) (concat g g) s))
    (pow_nonneg (zero_le_one.trans hc) _)).trans
  rw [mul_left_comm,mul_add,screenCost]
  exact mul_le_mul_of_nonneg_left (add_le_add h₄ h₃) zero_le_two

end LogRank.Fold
