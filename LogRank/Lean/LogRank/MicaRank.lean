module

public import LogRank.MicaDeck

/-! Every retained exact sign fit has either contracted or admits simultaneous first derivative control at all requested times. -/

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


def SelectFit (g : X → Y → Bool) (z : X → Z → ℝ) (w : Z → ℕ) (T : X → Finset Y)
    (b m G d k : ℕ) (β D : ℝ) (K c B n W : ℕ) (a₀ : ℕ → ℝ)
    (α ρ ε δ : ℝ) (t : ℕ) : Prop :=
  ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ)
    (e : Z ↪ V) (T' : X → Finset Y), Ribbon.Counts (reserve K) (t*(2*k)) T T' ∧
    (∀ a, u (e a) = w a) ∧ (∀ x a, z' x (e a) = β^(2*k) * z x a) ∧
    RangeOK u (2*G) ∧ Width B c u z' ∧
    (∀ x, en (bill b (2*G) u (z' x)) ≤ (β^2)^(2*k) *
      (en (bill b (2*G) w (z x)) + (t:ℝ)*(((2*k:ℕ):ℝ)*((b:ℝ)^2*(K:ℝ)^4001)))) ∧
    ∀ x, ∀ y ∈ T' x, ∃ v : Key V n → ℝ,
      Low u (2*W) v ∧ v (empty V n) = 0 ∧
      (∀ i, let p := lens a₀ u (α • (D • z'))
            Jet.eval (p i - p x) ⬝ᵥ v =
              ((b:ℝ)^m)⁻¹ * (Paths.signed g i y - Paths.signed g x y)) ∧
      (size v ≤ ρ^t ∨ WithSelection K d k ρ ε δ α (size v))

open LogRankConjecture
open Drift (demand widthBill)

theorem selected_rank [Fintype X] [Fintype Y] [Nonempty Y]
    (g : X → Y → Bool) (hr : (commMatrix g).rank ≤ r) (hk : 1 ≤ k)
    {q m K : ℕ} (hq : 1000000 ≤ q) (hm : ReachCut.floorBase q ≤ m)
    (hK : K = m^(ReachCut.step q))
    (hsize : log ((demand r:ℝ)+1) ≤ ReachCut.factor q * (log (K:ℝ))^2)
    (hD : 2*k+2*k ≤ n) (hW : 2*k ≤ W)
    (ha : ∀ i, 1 ≤ a₀ i) (hc : 1 ≤ α)
    (hl : 2*(k:ℝ) ≤ D) (ht : (2*(k:ℝ)/D)^k ≤ δ) (hθ : 2/(2:ℝ)^(height r+10) ≤ δ)
    (hρ : 0 ≤ ρ) (hc₀ : admissible (2*k) W (2*k) n a₀ ε) (t : ℕ) :
    ∃ (i : ℕ) (z : X → Fin i → ℝ),
      i ≤ r+1 ∧ (∀ x, en (z x) ≤ 1) ∧
      SelectFit g z (fun _ => 1) (fun _ => univ) 2 (height r+10) k (2*k) k
        (1+(2*(k:ℝ))⁻¹) D K (height r+1+(widthBill r K+6)*(2*k)+height t)
        2 n W a₀ α ρ ε δ t := by
  obtain ⟨i,z,hi,hz,V,inst,u,z',e,U,hU,he,ht',hu,hw,hcost,hfits⟩ :=
    survey_rank g hr hk hq hm hK hsize hD hW ha hc hl ht hθ hρ hc₀ t
  refine ⟨i,z,hi,hz,V,inst,u,z',e,U,hU,he,ht',hu,hw,hcost,?_⟩
  intro x y hy
  obtain ⟨v,hv,hv₀,hve,hb⟩ := hfits x y hy
  exact ⟨v,hv,hv₀,hve,hb.imp_right (fun h => h.select hc)⟩

end LogRank.Fold
