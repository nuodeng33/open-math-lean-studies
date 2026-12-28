module

public import LogRank.RelativeFlow

/-! Tests on one fixed table. An excessive drop forces large
nonnegative width, excludes short deterministic protocols and
implies quantitative menu gaps for both colors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open PolygonXC
variable {p : X → ℝ} {q : Y → ℝ} {c : ℝ}

variable {P : I → X → ℝ} {Q : I → Y → ℝ} {T : Potential X Y}

open LogRankConjecture StructureCompetition
variable {Z : Type} [Fintype Z] {f : X → Y → Bool} {b₀ : Bool} {W : J → ℝ}
  {M : J → Move X Y} {V : Z → State X Y} {l m : ∀ j, Fin (M j).count → Z}

def Violation (F : Matrix X Y ℝ) (n : ℕ) : Prop :=
  ∃ (J Z : Type) (_ : Fintype J) (_ : Fintype Z) (W : J → ℝ)
    (M : J → Move X Y) (V : Z → State X Y) (l m : ∀ j, Fin (M j).count → Z),
    (∀ j, 0 ≤ W j) ∧ Route M V l m ∧ endpointCost F n V (net W M l m) < totalDrop F W M

variable [Nonempty X]

theorem Violation.not_width (h : Violation F n) (hf : ∀ x y, F x y ≤ 1) :
    ¬ Width F n := by
  obtain ⟨_,_,_,_,W,M,V,l,m,hw,he,hz⟩ := h
  exact fun h₁ => hz.not_ge (width_flow hf h₁ hw he)

omit [Fintype X] [Fintype Y] [Nonempty X] in
theorem below (f : X → Y → Bool) (b : Bool) (x y) : colorMatrix f b x y ≤ 1 := by
  rw [colorMatrix_apply]
  split <;> simp

theorem Violation.cost (h : Violation (colorMatrix f b₀) (2^k)) :
    k < detCommComplexity f := by
  by_contra! h₀
  exact h.not_width (below f b₀) (((computes_iff f).mpr h₀).width b₀)

theorem Violation.both (h : Violation (colorMatrix f b₀) (2^Panels.price (bitMatrix f).rank k))
    (b : Bool) :
    1 ≤ menuError f b (2^k) :=
  (no_cover_iff_gap _ _ (Nat.two_pow_pos _)).mp fun hc =>
    h.cost.not_ge (Panels.one_cover hc).cost_le

theorem Violation.observed
    (h : Violation (colorMatrix f b₀) (2^Panels.price (bitMatrix f).rank k))
    {B : Type} [Finite B] [Nonempty B] {S : B → Set ℝ} {K : Set ℝ} {δ : ℝ}
    {b : Bool} (hobs : MenuObservation f b S K δ) :
    1-2*δ ≤ StructureCompetition.W S K (2^k) ∧ 1-4*δ ≤ StructureCompetition.W S K (2^k)-W_inf S K ∧
    1-4*δ ≤ Gamma S K :=
  Panels.gap_each hobs h.cost

theorem menu_budget (hm : MenuBound f b₀ (2^k)) (b : Bool) :
    ∃ T, Relative (colorMatrix f b) (2^Panels.price (bitMatrix f).rank k) T :=
  relative (below _ _) ((Panels.one_menu hm).width b)

end LogRank.Saddle
