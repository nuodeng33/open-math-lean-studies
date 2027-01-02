module

public import LogRank.FoldTrimmed
public import LogRank.BrookRatesTail

/-! Use the discount for a physical Hankel factor and remove the observation projection again. -/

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

def shortInput (h : 2*k ≤ d) (f : Key Z d → ℝ) (α D : ℝ) :=
  truncate h (lowBand k (damp Z d (α*D) *ᵥ f))

def costAt (K d h s : ℕ) (ρ ε δ R M : ℝ) :=
  2 * (4^s * (ε^2 * R^2) * ((h:ℝ)+1) +
    2 * (coefficient K d h * arm K h ρ ε R M + 10*((d:ℝ)+1)*δ^2))

theorem resolve (h : 2*k ≤ d) (hd : d ≤ n) (hD : d+d ≤ n)
    (hW : G ≤ W) (ha : ∀ i, 1 ≤ a₀ i) (hc : 1 ≤ α)
    (hl : 2*(k:ℝ) ≤ D) (ht : (2*(k:ℝ)/D)^k ≤ δ) (hθ : |θ| ≤ δ)
    (hf : en f ≤ 1)
    (hr : Scaled (a₀ ∘ w) w W (2*k) n ε)
    (hv : v ∈ broad w (2*W) (lens a₀ w (α • (D • z))) x) (hn : en v ≤ 1)
    (hw : Tested w G z x (damp Z d D *ᵥ f) θ D K (2*k) ρ
      ((optic h (h.trans hd) W ha hc).act w v))
    (hs : 1 ≤ s) (hsk : s ≤ 2*k)
    {H B : Op Z (2*k)}
    (hH : Contractive H) (he : hankel (core (h.trans hd) w W a₀ v) * B = H)
    (hb : Cost B (R^2)) {M : ℝ} (hM : Angle.mass B ≤ M) :
    let g := shortInput h f α D
    α^(2*s) * en (read H (concat g g) s) ≤ costAt K d (2*k) s ρ ε δ R M := by
  intro g
  let P := squeeze h (F₀ w W (α • (D • z)) x)
  have h₁ : (s:ℝ) ≤ D := (show (s:ℝ) ≤ 2*k by exact_mod_cast hsk).trans hl
  have h₂ := hw.discount h hd hD hW ha hc hr hv hn hsk h₁ hH he hb hM
  have h₃ : α^(2*s) * en (read (P*H) (concat g g) s) ≤
      2 * (coefficient K d (2*k) * arm K (2*k) ρ ε R M + 10*((d:ℝ)+1)*δ^2) :=
    trim hW h hf hl ht hθ hc hs hsk H hH h₂
  have hv' := broad_attenuate hr.1 (α • (D • z)) x hv
  have hp : Probe (core (h.trans hd) w W a₀ v) R H := ⟨hH,B,he,hb⟩
  have h₄ : α^(2*s) * en (read H (concat g g) s - read (P*H) (concat g g) s) ≤
      4^s * (ε^2 * R^2) * (((2*k:ℕ):ℝ)+1) :=
    Arc.probe_change hc hsk (band_damping h (by omega) hf hc hl) hp
      (squeeze_short h (F₀_short _ _ _ _)) (squeeze_empty h w W _ x)
      (TraceCap.broad_close h hd hD _ x hv' (TraceCap.tail hr _ hn))
  have h₅ (u a : (Fin s → Key Z (2*k)) → ℝ) :
      en u ≤ 2 * (en (u-a) + en a) := by simpa using en_add (u-a) a
  apply (mul_le_mul_of_nonneg_left (h₅ _ (read (P*H) (concat g g) s))
    (pow_nonneg (zero_le_one.trans hc) _)).trans
  rw [mul_left_comm,mul_add,costAt]
  exact mul_le_mul_of_nonneg_left (add_le_add h₄ h₃) zero_le_two

end LogRank.Fold
