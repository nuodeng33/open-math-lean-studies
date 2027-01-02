module

public import LogRank.JadeDeck

/-! Recover all the tests without a new pass over the table. -/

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


theorem reveal (h : 2*k ≤ d) (hd : d ≤ n) (hD : d+d ≤ n) (hk : 1 ≤ k)
    (hW : G ≤ W) (ha : ∀ i, 1 ≤ a₀ i) (hc : 1 ≤ α)
    (hl : 2*(k:ℝ) ≤ D) (ht : (2*(k:ℝ)/D)^k ≤ δ) (hθ : |θ| ≤ δ)
    (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hr : Scaled (a₀ ∘ w) w W (2*k) n ε)
    (hv : v ∈ broad w (2*W) (lens a₀ w (α • (D • z))) x) (hn : en v ≤ 1)
    (hw : Tested w G z x (damp Z d D *ᵥ f) θ D K (2*k) ρ
      ((optic h (h.trans hd) W ha hc).act w v))
    {L₀ : ℝ} (he : L₀ ≤ shortInput h f α D ⬝ᵥ core (h.trans hd) w W a₀ v + δ) :
    Deck K d k ρ ε δ α L₀ := by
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
  refine ⟨Z,inferInstance,g,y,P,hg,htgt,hgz,hgd,hga,he,?_,?_⟩
  · intro s hs hsk N t η hT he' hN
    exact weighted h hd hD hW ha hc hl ht hθ hf hr hv hn hw hs hsk hT he' hN
  intro m η ξ p
  have hi : Jade.Input m k α η ξ g P :=
    ⟨p.power,hk,by omega,hgd,hgz,hga,p.big,p.room,p.length,p.price,p.fee,p.pay,
      squeeze_short h (F₀_short _ _ _ _),squeeze_empty h w W _ x,
      fun _ hs hsk => hw.all_letters h hW hc hl ht hθ hf p.floor hs hsk⟩
  exact ⟨hi,fun _ _ hj he' => hi.combined htgt hj he'⟩

end LogRank.Fold
