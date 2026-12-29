module

public import LogRank.PhaseGramSigned
public import LogRank.RankDesignChart

/-! From ordinary real Boolean rank to exact separability on the full table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PhaseGram

open Matrix Real LogRankConjecture

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

private theorem all_chart (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r) :
    ∃ (I : Type) (_ : Fintype I) (a : X → I → ℝ) (b : Y → I → ℝ),
      Fintype.card I ≤ r+2 ∧ (∀ i, a i ⬝ᵥ a i = 1) ∧ (∀ y, b y ⬝ᵥ b y = 1) ∧
      ∀ i y, a i ⬝ᵥ b y = Paths.signed f i y / Real.sqrt (r+1 : ℝ) := by
  cases isEmpty_or_nonempty Y with
  | inl h =>
      exact ⟨Unit, inferInstance, fun _ _ => 1, fun _ _ => 1,
        by simp, by simp [dotProduct], by simp [dotProduct], fun _ y => (h.false y).elim⟩
  | inr => exact RankDesign.chart_tight f hr

def rankScale (r : ℕ) : ℝ := scale (Real.sqrt (r+1 : ℝ))

theorem rank_separable (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r) :
    ∃ (I : Type) (_ : Fintype I) (a : X → I → ℝ) (b : Y → I → ℝ),
      Fintype.card I ≤ r+2 ∧ (∀ i, a i ⬝ᵥ a i = 1) ∧ (∀ y, b y ⬝ᵥ b y = 1) ∧
      (∀ i y, a i ⬝ᵥ b y = Paths.signed f i y / Real.sqrt (r+1 : ℝ)) ∧
      (∀ m n θ : ℝ, 0 ≤ m → 0 ≤ n → θ^2 * (r+1) ≤ m*n →
        Separable (signedWave f m n θ a b) ∧
        Separable (transposeSecond (signedWave f m n θ a b))) ∧
      Separable ((direct f (rankScale r) (rankScale r) a b).map Complex.ofReal) ∧
      Separable ((crossed f (rankScale r) (rankScale r) a b).map Complex.ofReal) := by
  obtain ⟨I, _, a, b, hI, ha, hb, hs⟩ := all_chart f hr
  have hp : 0 < Real.sqrt (r+1 : ℝ) := by positivity
  refine ⟨I, inferInstance, a, b, hI, ha, hb, hs, ?_, signed_sep f a b hp hs⟩
  intro m n θ hm hn hc
  have ht : (θ * Real.sqrt (r+1 : ℝ))^2 ≤ m*n := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ r+1)]
    exact hc
  have h := signedWave_sep f a b hp hs hm hn ht
  exact ⟨h, h.transposeSecond⟩

theorem rank_finite (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r) :
    ∃ (I : Type) (_ : Fintype I) (a : X → I → ℝ) (b : Y → I → ℝ),
      Fintype.card I ≤ r+2 ∧ (∀ i, a i ⬝ᵥ a i = 1) ∧ (∀ y, b y ⬝ᵥ b y = 1) ∧
      (∀ i y, a i ⬝ᵥ b y = Paths.signed f i y / Real.sqrt (r+1 : ℝ)) ∧
      ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (u : J → X → ℂ) (v : J → Y → ℂ),
        Fintype.card J ≤ Module.finrank ℝ (CellMatrix X Y) + 1 ∧
        (∀ i, 0 ≤ w i) ∧ (∀ i, ‖u i‖ ≤ 1) ∧ (∀ i, ‖v i‖ ≤ 1) ∧
        (direct f (rankScale r) (rankScale r) a b).map Complex.ofReal =
          ∑ i, w i • atom (u i) (v i) ∧
        (crossed f (rankScale r) (rankScale r) a b).map Complex.ofReal =
          ∑ i, w i • atom (u i) (star (v i)) := by
  obtain ⟨I, _, a, b, hI, ha, hb, hs, _, hd, _⟩ := rank_separable f hr
  have h := hd.finite_bound
  rw [transposeSecond_direct] at h
  exact ⟨I, inferInstance, a, b, hI, ha, hb, hs, h⟩

end LogRank.PhaseGram
