module

public import LogRank.FoldPair

/-! One pair works at all times. Its value controls the minimum in the surviving chart. -/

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

/-- A common pair for every spectral time, slot and terminal cutoff. -/
def Profile (K d k : ℕ) (ρ ε δ α L : ℝ) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (g u : Key I (2*k) → ℝ),
    en g ≤ 1 ∧ en u ≤ 1 ∧ central u ∧ g (empty I (2*k)) = 0 ∧
    DegreeLE g k ∧ en (dilate (((2*k:ℕ):ℝ)*α) g) ≤ 1 ∧
    L ≤ g ⬝ᵥ u + δ ∧
    ∀ (s : ℕ), 1 ≤ s → s ≤ 2*k → ∀ (N : ℕ) (t η : ℝ),
      t ≤ bandTime (N+1) → 0 < η → 1 ≤ (16:ℝ)^(N+1)*η →
        α^(2*s) * en (read (bandTest u N t) (concat g g) s) ≤
          bandCost K d (2*k) s ρ ε δ η t

theorem present (h : 2*k ≤ d) (hd : d ≤ n) (hD : d+d ≤ n) (hk : 1 ≤ k)
    (hW : G ≤ W) (ha : ∀ i, 1 ≤ a₀ i) (hc : 1 ≤ α)
    (hl : 2*(k:ℝ) ≤ D) (ht : (2*(k:ℝ)/D)^k ≤ δ) (hθ : |θ| ≤ δ)
    (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hr : Scaled (a₀ ∘ w) w W (2*k) n ε)
    (hv : v ∈ broad w (2*W) (lens a₀ w (α • (D • z))) x) (hn : en v ≤ 1)
    (hw : Tested w G z x (damp Z d D *ᵥ f) θ D K (2*k) ρ
      ((optic h (h.trans hd) W ha hc).act w v))
    {L₀ : ℝ} (he : L₀ ≤ shortInput h f α D ⬝ᵥ core (h.trans hd) w W a₀ v + δ) :
    Profile K d k ρ ε δ α L₀ := by
  have hD' : 1 ≤ α*D := by
    have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    exact one_le_mul_of_one_le_of_one_le hc (by linarith only [hl,h₁])
  have hv' := broad_attenuate hr.1 (α • (D • z)) x hv
  refine ⟨Z,inferInstance,shortInput h f α D,core (h.trans hd) w W a₀ v,?_,?_,?_,?_,?_,
    band_damping h hk hf hc hl,he,?_⟩
  · exact (truncate_en _ h).trans ((lowBand_cost _ _).trans
      ((damp_contractive Z d hD' _).trans hf))
  · exact (truncate_en _ _).trans ((low_short _ _ _).trans ((attenuate_en hr.1 _).trans hn))
  · exact truncate_central (central_low hv') _
  · exact (lowBand_empty _ _).trans ((damp_empty _ _).trans hz)
  · exact truncate_degree h (lowBand_degree _ _)
  intro s hs hsk N t η hT he' hN
  exact weighted h hd hD hW ha hc hl ht hθ hf hr hv hn hw hs hsk hT he' hN

end LogRank.Fold
