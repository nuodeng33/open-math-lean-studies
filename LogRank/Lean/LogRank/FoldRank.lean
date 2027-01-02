module

public import LogRank.FoldReduced

/-! On arbitrary finite Boolean tables, control the exact sign fits using one spectral profile per retained label. -/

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

open LogRankConjecture
open Drift (demand widthBill)

theorem schedule {g' : ℕ}
    (hb : 2 ≤ b) (hG : 1 ≤ G) (hc : 1 ≤ α)
    (h₁ : (n:ℝ)+1 ≤ ε^2*(α^(h+1))^2)
    (h₂ : (n:ℝ)+1 ≤ ε^2*((b:ℝ)^(8192*g'^2))^2) :
    admissible (2*G) (RillRun.slot g'*G) h n
      (fun i => α * WeightToll.toll b (4*G) i) ε := by
  intro V u _
  exact RillRun.grade_scaled (w := u) hb hG hc h₁ h₂

/-- No assumption about projections, responses, factorizations or submatrices.
Each spectral profile uses the same two vectors at every time. -/
theorem profile_rank [Fintype X] [Fintype Y] [Nonempty Y]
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
      Reduced g z (fun _ => 1) (fun _ => univ) 2 (height r+10) k (2*k) k
        (1+(2*(k:ℝ))⁻¹) D K (height r+1+(widthBill r K+6)*(2*k)+height t)
        2 n W a₀ α ρ ε δ t := by
  obtain ⟨i,z,F,hi,hz,_,hn,hall⟩ := unrestricted g hr hk hq hm hK hsize
  have hd : 2*k ≤ n := by omega
  let β : ℝ := 1+(2*(k:ℝ))⁻¹
  have hb : 1 ≤ β := le_add_of_nonneg_right (by positivity)
  refine ⟨i,z,hi,hz,?_⟩
  exact Chosen.reduce le_rfl hd hD hk hW ha hc hl ht
    (by simpa only [Nat.cast_ofNat] using hθ) hb hρ hc₀ hn
    (hall D hl n (2*k) (fun _ _ => optic le_rfl hd W ha hc)
      (2*W) (fun l => a₀ l * (α*D))
      (fun x y => source n (fun _ => 1) a₀ α (signal (2*k) β D (F x y))) ρ hρ t)

end LogRank.Fold
