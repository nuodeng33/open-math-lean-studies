module

public import LogRank.FoldResolve

/-! Apply both prices at the Brook spectral clock. The terminal complement uses only its damped letter. -/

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

open Square.Fast.Brook (letter Q earlyDial bandDial bandTime)

def bandCost (K d h s : ℕ) (ρ ε δ η t : ℝ) :=
  min ((h:ℝ)+1)
    (2 * (4^s * (2*exp t*η)^2 * ((h:ℝ)+1) +
      costAt K d h s ρ ε δ (4^h * (2 * exp t))
        ((4^h * 16^h * (2 * exp t)^2)^2 * ((h:ℝ)+1))))

def bandTest (u : Key Z h → ℝ) (N : ℕ) (t : ℝ) :=
  letter (Q u) * bandDial u N t

theorem weighted (h : 2*k ≤ d) (hd : d ≤ n) (hD : d+d ≤ n)
    (hW : G ≤ W) (ha : ∀ i, 1 ≤ a₀ i) (hc : 1 ≤ α)
    (hl : 2*(k:ℝ) ≤ D) (ht : (2*(k:ℝ)/D)^k ≤ δ) (hθ : |θ| ≤ δ)
    (hf : en f ≤ 1)
    (hr : Scaled (a₀ ∘ w) w W (2*k) n ε)
    (hv : v ∈ broad w (2*W) (lens a₀ w (α • (D • z))) x) (hn : en v ≤ 1)
    (hw : Tested w G z x (damp Z d D *ᵥ f) θ D K (2*k) ρ
      ((optic h (h.trans hd) W ha hc).act w v))
    (hs : 1 ≤ s) (hsk : s ≤ 2*k)
    (hT : t₀ ≤ bandTime (N+1)) (he : 0 < η) (hN : 1 ≤ (16:ℝ)^(N+1)*η) :
    let g := shortInput h f α D
    let u := core (h.trans hd) w W a₀ v
    α^(2*s) * en (read (bandTest u N t₀) (concat g g) s) ≤
      bandCost K d (2*k) s ρ ε δ η t₀ := by
  intro g u
  have hk : 1 ≤ k := by omega
  have ha' : en (dilate (((2*k:ℕ):ℝ)*α) g) ≤ 1 := band_damping h hk hf hc hl
  apply le_min (Brook.rate_raw hc hsk
    (projected_short (Brook.letter_short (Brook.Q_right u)) (Brook.bandDial_short _ hT))
    (fun i => by simp [Matrix.mul_apply,Brook.letter_zero]) ha') _
  have hv' := broad_attenuate hr.1 (α • (D • z)) x hv
  have hu : central u := truncate_central (central_low hv') (h.trans hd)
  have hu' : en u ≤ 1 := (truncate_en _ _).trans ((low_short _ _ _).trans
    ((attenuate_en hr.1 _).trans hn))
  obtain ⟨B,hB,hb,hm⟩ := early_factor hu hu' hT
  let H := letter (Q u) * earlyDial u N t₀
  have hb' : α^(2*s) * en (read H (concat g g) s) ≤
      costAt K d (2*k) s ρ ε δ (4^(2*k) * (2 * exp t₀))
        ((4^(2*k) * 16^(2*k) * (2 * exp t₀)^2)^2 * (((2*k:ℕ):ℝ)+1)) :=
    resolve h hd hD hW ha hc hl ht hθ hf hr hv hn hw hs hsk
      (Brook.early_probe hu hT).short hB hb hm
  have hl' := Brook.rate_tail u hT he hN hc hsk ha'
  have h₅ (u a : (Fin s → Key Z (2*k)) → ℝ) :
      en u ≤ 2 * (en (u-a) + en a) := by simpa using en_add (u-a) a
  apply (mul_le_mul_of_nonneg_left (h₅ _ (read H (concat g g) s))
    (pow_nonneg (zero_le_one.trans hc) _)).trans
  rw [mul_left_comm,mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add hl' hb') zero_le_two

end LogRank.Fold
