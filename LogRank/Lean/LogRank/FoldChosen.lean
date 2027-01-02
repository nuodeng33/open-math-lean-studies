module

public import LogRank.FoldPhysical

/-! The chart is common to all retained cells. Actual labels and accumulated costs accompany the geometric alternative. -/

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

open WeightToll (bill)

def Chosen (g : X → Y → Bool) (z : X → Z → ℝ) (w : Z → ℕ) (T : X → Finset Y)
    (b m G k : ℕ) (F : X → Y → Key Z d → ℝ)
    (β D : ℝ) (K j c B : ℕ)
    (P₀ : X → Y → Guide n d h) (W : ℕ) (a₀ : ℕ → ℝ) (p' : X → Y → Key Z n → ℝ)
    (ρ : ℝ) (t : ℕ) : Prop :=
  ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ)
    (e : Z ↪ V) (T' : X → Finset Y), Ribbon.Counts (reserve K) (t*j) T T' ∧
    (∀ a, u (e a) = w a) ∧ (∀ x a, z' x (e a) = β^j * z x a) ∧
    RangeOK u (2*G) ∧ Width B c u z' ∧
    (∀ x, en (bill b (2*G) u (z' x)) ≤ (β^2)^j *
      (en (bill b (2*G) w (z x)) + (t:ℝ)*((j:ℝ)*((b:ℝ)^2*(K:ℝ)^4001)))) ∧
    (∀ x y, Normalized g z' T b m k x y (raw e β j (F x y)) ∧
      Low u G (raw e β j (F x y))) ∧
    ∀ x, ∀ y ∈ T' x, Progress (P₀ x y) W a₀ u (2*G) z' x e (p' x y)
      (signal j β D (F x y)) (correction g b m x y) D K j ρ t

theorem actual (hs : ReachCut.Ready q₀ e₀ g₀ K p₀) (hr : r^2+r ≤ K^p₀)
    (hw : RangeOK w G) (hg : 1 ≤ G) (hB : 2 ≤ B) (hb : 2 ≤ b)
    (hz : Width B c w z) (hwid : (r^2+r+1)^2*K^16001 ≤ B^l)
    (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹) (hD : γ ≤ D)
    (j : ℕ) (hm : 10 ≤ m) (hk : 2*k ≤ d) (hrank : ∀ x, listRank (F x) ≤ r)
    (hf : ∀ x y, Normalized g z T b m k x y (F x y) ∧ Low w G (F x y))
    (ht : ∀ x, (T x).Nonempty)
    (P₀ : X → Y → Guide n d h) (W : ℕ) (a₀ : ℕ → ℝ) (p' : X → Y → Key Z n → ℝ)
    (hρ : 0 ≤ ρ) (hw' : t+1 ≤ B^a) :
    Chosen g z w T b m G k F β D K j (c+(l+6)*j+a) B P₀ W a₀ p' ρ t := by
  have hsel := samples hs hr hw hg hB hb hz hwid hγ hβ hD j hm hk hrank hf
  obtain ⟨V,inst,u,z',e,T',hT,hu,he,hc,hp⟩ :=
    hsel.iterate (hw.mono (by omega)) hB hz ht P₀ W a₀ p' hρ t
  have hβ' : 1 ≤ β := hβ.symm ▸ le_add_of_nonneg_right (inv_nonneg.mpr (zero_le_one.trans hγ))
  exact ⟨V,inst,u,z',e,T',hT,hu,he,hc.1,hc.width hB hw',hc.2.2,fun x y =>
    ⟨raw_norm hβ' he (hf x y).1,raw_low hu (hf x y).2⟩,hp⟩

end LogRank.Fold
