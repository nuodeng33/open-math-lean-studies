module

public import LogRank.FoldAlternative

/-! Return an exact polynomial for every retained label, with either a small fit or the same spectral pair at all times. -/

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

def Reduced (g : X → Y → Bool) (z : X → Z → ℝ) (w : Z → ℕ) (T : X → Finset Y)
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
      (size v ≤ ρ^t ∨ Profile K d k ρ ε δ α (size v))

theorem Chosen.reduce (h : 2*k ≤ d) (hd : d ≤ n) (hD : d+d ≤ n) (hk : 1 ≤ k)
    (hW : 2*G ≤ W) (ha : ∀ i, 1 ≤ a₀ i) (hc : 1 ≤ α)
    (hl : 2*(k:ℝ) ≤ D) (ht : (2*(k:ℝ)/D)^k ≤ δ) (hθ : 2/(b:ℝ)^m ≤ δ)
    (hβ : 1 ≤ β) (hρ : 0 ≤ ρ) (hr : admissible (2*G) W (2*k) n a₀ ε)
    (hf : ∀ x y, Normalized g z T b m k x y (F x y))
    (hs : Chosen g z w T b m G k F β D K (2*k) c B
        (fun _ _ => optic h (h.trans hd) W ha hc) (2*W) (fun l => a₀ l * (α*D))
        (fun x y => source n w a₀ α (signal (2*k) β D (F x y))) ρ t) :
    Reduced g z w T b m G d k β D K c B n W a₀ α ρ ε δ t := by
  obtain ⟨V,inst,u,z',e,T',hT,he,hz',hu,hw,hcost,hraw,hpr⟩ := hs
  refine ⟨V,inst,u,z',e,T',hT,he,hz',hu,hw,hcost,?_⟩
  intro x y hy
  have hh := hf x y
  obtain ⟨hn,hlo⟩ := hraw x y
  let f := F x y
  have hlow : Low w G f := by
    intro a ha'
    have hh' := hlo (along d e a) (by rw [along_wt e he]; exact ha')
    rw [raw,inject_mulVec,damp_apply] at hh'
    exact (mul_eq_zero.mp hh').resolve_left (inv_ne_zero
      (pow_ne_zero _ (pow_ne_zero _ (zero_lt_one.trans_le hβ).ne')))
  have hsig : Low w G (signal (2*k) β D f) := by
    intro a ha'
    rw [signal,damp_apply,damp_apply,hlow a ha',mul_zero,mul_zero]
  have hcor : |correction g b m x y| ≤ δ := by
    apply le_trans _ hθ
    rw [correction,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) b) m)]
    cases hi : g x y <;> simp [Paths.signed,hi]
  have hzero : signal (2*k) β D f (empty Z d) = 0 := by
    rw [signal,damp_empty,damp_empty]
    exact hh.at_zero
  refine ⟨_,fit_low n e he (by omega : G ≤ 2*W) a₀ α D z' x hsig,
    fit_zero n (2*W) e w u a₀ α D z' x hzero,?_,
    Progress.profile h hd hD hk hW ha hc hl ht hcor hh.energy hh.at_zero
      (hlow.mono (by omega)) hβ hρ hr he hu (hpr x y hy)⟩
  intro i
  have hd' : 1 ≤ D := by
    have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    linarith only [hl,h₁]
  have hv := fit_eval hd e he (2*W) ha hc D z' x i (signal (2*k) β D f)
  rw [signal_raw] at hv
  exact hv.trans (((Recoding.enlarge z' d hd').eval x i _).trans (hn.exact_on ((hT x).1 hy) i))

end LogRank.Fold
