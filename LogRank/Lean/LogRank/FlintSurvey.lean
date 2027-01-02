module

public import LogRank.FlintExtend
public import LogRank.SkylarkDeck

/-! One pair of coefficients for the original estimates and every later enlargement of the observed space. -/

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

def Survey (K d k : ℕ) (ρ ε δ α L : ℝ) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (g u : Key I (2*k) → ℝ) (P : Op I (2*k)),
    en g ≤ 1 ∧ Jade.Target P ε u ∧ g (empty I (2*k)) = 0 ∧
    DegreeLE g k ∧ en (dilate (((2*k:ℕ):ℝ)*α) g) ≤ 1 ∧
    L ≤ g ⬝ᵥ u + δ ∧
    (∀ s, 1 ≤ s → s ≤ 2*k → Screen K d s ρ ε δ α g u P) ∧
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

theorem survey (h : 2*k ≤ d) (hd : d ≤ n) (hD : d+d ≤ n) (hk : 1 ≤ k)
    (hW : G ≤ W) (ha : ∀ i, 1 ≤ a₀ i) (hc : 1 ≤ α)
    (hl : 2*(k:ℝ) ≤ D) (ht : (2*(k:ℝ)/D)^k ≤ δ) (hθ : |θ| ≤ δ)
    (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hr : Scaled (a₀ ∘ w) w W (2*k) n ε)
    (hv : v ∈ broad w (2*W) (lens a₀ w (α • (D • z))) x) (hn : en v ≤ 1)
    (hw : Tested w G z x (damp Z d D *ᵥ f) θ D K (2*k) ρ
      ((optic h (h.trans hd) W ha hc).act w v))
    {L₀ : ℝ} (he : L₀ ≤ shortInput h f α D ⬝ᵥ core (h.trans hd) w W a₀ v + δ) :
    Survey K d k ρ ε δ α L₀ := by
  have hD' : 1 ≤ α*D := by
    have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    exact one_le_mul_of_one_le_of_one_le hc (by linarith only [hl,h₁])
  have hv' := broad_attenuate hr.1 (α • (D • z)) x hv
  let P := squeeze h (F₀ w W (α • (D • z)) x)
  let g := shortInput h f α D
  let y := core (h.trans hd) w W a₀ v
  have hg : en g ≤ 1 := (truncate_en _ h).trans ((lowBand_cost _ _).trans
    ((damp_contractive Z d hD' _).trans hf))
  have htgt : Jade.Target P ε y :=
    ⟨(truncate_en _ _).trans ((low_short _ _ _).trans ((attenuate_en hr.1 _).trans hn)),
     truncate_central (central_low hv') _,
     TraceCap.broad_close h hd hD _ x hv' (TraceCap.tail hr _ hn)⟩
  have hgz : g (empty Z (2*k)) = 0 := (lowBand_empty _ _).trans ((damp_empty _ _).trans hz)
  have hgd : DegreeLE g k := truncate_degree h (lowBand_degree _ _)
  have hga := band_damping h hk hf hc hl
  have hall : ∀ s, 1 ≤ s → s ≤ 2*k → Screen K d s ρ ε δ α g y P :=
    fun _ hs hsk => hw.screen h hd hD hW ha hc hl ht hθ hf hr hv hn hs hsk
  refine ⟨Z,inferInstance,g,y,P,hg,htgt,hgz,hgd,hga,he,hall,
    Flint.spread htgt hall,Flint.every htgt hall,?_,?_⟩
  · intro s hs hsk N t η hT he' hN
    exact weighted h hd hD hW ha hc hl ht hθ hf hr hv hn hw hs hsk hT he' hN
  intro m η ξ p
  have hi : Jade.Input m k α η ξ g P :=
    ⟨p.power,hk,by omega,hgd,hgz,hga,p.big,p.room,p.length,p.price,p.fee,p.pay,
      squeeze_short h (F₀_short _ _ _ _),squeeze_empty h w W _ x,
      fun _ hs hsk => hw.all_letters h hW hc hl ht hθ hf p.floor hs hsk⟩
  refine ⟨hi,?_⟩
  intro N j hj he'
  exact ⟨hi.combined htgt hj he',Skylark.subspace hi htgt hj he',
    fun _ hl' => Skylark.rectangle hi htgt hl' hj he',
    fun _ hl' => Skylark.decay hi htgt hl' hj he'⟩

end LogRank.Fold
