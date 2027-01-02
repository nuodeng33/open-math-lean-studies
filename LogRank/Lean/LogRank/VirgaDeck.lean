module

public import LogRank.VirgaRun

/-! Uniform doubled observations for the coefficients in a retained sign fit. -/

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


open Drift (regularizer penalty coefficient reserve)
variable {ρ θ : ℝ} {a₀ : ℕ → ℝ} {v : I → ℕ} {q : X → I → ℝ}
    {g : X → Y → Bool} {T T' : X → Finset Y} {y : Y}
    {e : Z ↪ V} {P : Guide n d h} {p : Key Z n → ℝ} {f : Key Z d → ℝ}

variable {g₀ q₀ e₀ p₀ : ℕ} {F : X → Y → Key Z d → ℝ}
    {P₀ : X → Y → Guide n d h} {p' : X → Y → Key Z n → ℝ}

variable {δ ε α : ℝ}
open WeightToll (bill)
open Square.Fast


open Square.Fast.Brook (bandTime)

def WithClocks (K d k : ℕ) (ρ ε δ α L : ℝ) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (g u : Key I (2*k) → ℝ) (P : Op I (2*k)),
    en g ≤ 1 ∧ Jade.Target P ε u ∧ g (empty I (2*k)) = 0 ∧
    DegreeLE g k ∧ en (dilate (((2*k:ℕ):ℝ)*α) g) ≤ 1 ∧
    L ≤ g ⬝ᵥ u + δ ∧
    (∀ s, 1 ≤ s → s ≤ 2*k → Screen K d s ρ ε δ α g u P) ∧
    Virga.Available K d ρ ε δ α g u P ∧ Nimbus.Controls K d ρ ε δ α g u P ∧ Mica.Paired K d ρ ε δ α g u P ∧ Mica.Tunable K d ρ ε δ α g u P ∧
    Flint.Spread K d ρ ε δ α g u ∧ Flint.EveryFilter K d ρ ε δ α g u P ∧
    (∀ (s : ℕ), 1 ≤ s → s ≤ 2*k → ∀ (N : ℕ) (t η : ℝ),
      t ≤ bandTime (N+1) → 0 < η → 1 ≤ (16:ℝ)^(N+1)*η →
        α^(2*s) * en (read (bandTest u N t) (concat g g) s) ≤
          bandCost K d (2*k) s ρ ε δ η t) ∧
    ∀ m η ξ, PriceTest K d k m δ α η ξ →
      Jade.Input m k α η ξ g P ∧
      ∀ N j, j ≤ N → Jade.Active (2*k) j ε η → Jade.Bounds u g α ξ N j ∧
        (∀ H : Op I (2*k), Contractive H → Arc.G u N j * H = H → Skylark.Bound g α ξ H) ∧
        (∀ i ≤ j, Angle.mass (Arc.G u N i * Jade.form α (Sobolev.down I (2*k)) g *
          Arc.G u N j) ≤ 16^i * Skylark.fee (2*k) ξ) ∧
        ∀ i ≤ j, Angle.mass (Jade.panel u N i j α g) ≤ 16^i * Skylark.fee (2*k) ξ

theorem WithControls.clocks {L : ℝ} (hs : WithControls K d k ρ ε δ α L) (ha : 1 ≤ α) :
    WithClocks K d k ρ ε δ α L := by
  obtain ⟨I,inst,g,u,P,hg,ht,hz,hk,hf,he,hw,hc,rest⟩ := hs
  exact ⟨I,inst,g,u,P,hg,ht,hz,hk,hf,he,hw,
    Virga.available ht hw hz hg hf ha hc,hc,rest⟩

end LogRank.Fold
