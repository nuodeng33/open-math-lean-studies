module

public import LogRank.FoldLength
public import LogRank.FoldCharge

/-! Keep the fitted coefficients on the original alphabet at the final physical scale of every trial. -/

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

def signal (j : ℕ) (β D : ℝ) (v : Key Z d → ℝ) :=
  damp Z d D *ᵥ damp Z d (β^j) *ᵥ v

def Samples (g : X → Y → Bool) (z : X → Z → ℝ) (w : Z → ℕ) (T : X → Finset Y)
    (b m G : ℕ) (F : X → Y → Key Z d → ℝ)
    (β D : ℝ) (K j c B : ℕ) : Prop :=
  ∀ (T₁ : X → Finset Y), (∀ x, T₁ x ⊆ T x) → (∀ x, (T₁ x).Nonempty) →
    ∀ (H : Type) [Fintype H] (R : X → Y → Matrix (Key Z d) H ℝ),
      (∀ x y, Angle.mass (R x y) ≤ 1) →
    ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ)
      (e : Z ↪ V) (T' : X → Finset Y), Ribbon.Counts (reserve K) j T₁ T' ∧
      (∀ a, u (e a) = w a) ∧ (∀ x a, z' x (e a) = β^j * z x a) ∧
      Charge w z u z' G B c b K j β 1 ∧ Width B c u z' ∧
      ∀ x, ∀ y ∈ T' x, Restricted u G z' x (inject d e *ᵥ signal j β D (F x y))
        (correction g b m x y) D K j (inject d e * R x y)

theorem samples (hs : ReachCut.Ready q₀ e₀ g₀ K p₀) (hr : r^2+r ≤ K^p₀)
    (hw : RangeOK w G) (hg : 1 ≤ G) (hB : 2 ≤ B) (hb : 2 ≤ b)
    (hz : Width B c w z) (hwid : (r^2+r+1)^2*K^16001 ≤ B^l)
    (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹) (hD : γ ≤ D)
    (j : ℕ) (hm : 10 ≤ m) (hk : 2*k ≤ d) (hrank : ∀ x, listRank (F x) ≤ r)
    (hf : ∀ x y, Normalized g z T b m k x y (F x y) ∧ Low w G (F x y)) :
    Samples g z w T b m (2*G) F β D K j (c+(l+6)*j) B := by
  intro T₁ hT₁ ht H _ R hR
  have ht₁ (x y) : Normalized g z T₁ b m k x y (F x y) ∧ Low w G (F x y) := by
    obtain ⟨hh,he⟩ := hf x y
    exact ⟨⟨hh.degree,hh.at_zero,hh.energy,hh.values,
      fun hy => hh.exact_on (hT₁ x hy)⟩,he⟩
  obtain ⟨V,inst,u,z',φ,U,T',hc,hu,hw',he,hφ,⟨e,hwe,hze,rfl⟩,htest⟩ :=
    Drift.actual_route hs hr hw hg hB hb hz hwid hγ hβ hD j hm hk ht hrank ht₁ hR
  refine ⟨V,inst,u,z',e,T',hc,hwe,hze,Charge.single hu hw' he,hw',?_⟩
  intro x y hy
  have ht' := (htest x y hy).2
  have hea : damp V d D *ᵥ φ.op *ᵥ F x y = inject d e *ᵥ signal j β D (F x y) := by
    simp only [hφ.scale,signal,mulVec_mulVec,← Matrix.mul_assoc,← inject_damp]
  rw [hea] at ht'
  exact ht'

end LogRank.Fold
