module

public import WitnessCodes.Margin
public import BudgetAsymptotics.Limits

@[expose] public section
namespace MultiplicationBudget.WitnessCodes
open WitnessRows WitnessSampling Finset Module
noncomputable section

open SecondTerm MeasureTheory Filter Asymptotics
open scoped Topology Pointwise
variable {Ω ι : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (ι n)]
    {μ : ∀ n, Measure (Ω n)} {G : ∀ n, Set (Ω n)} {Y : ∀ n, Ω n → ι n → ℤ}
    {s e : ℕ → ℝ} {h : ℕ → ℕ}

/-- Event (1) in SUMSET-WITNESSES, with the common comparison exponent
and all random variables allowed to depend on the size. -/
def Hypothesis (μ : ∀ n, Measure (Ω n)) (G : ∀ n, Set (Ω n)) (Y : ∀ n, Ω n → ι n → ℤ)
    (h : ℕ → ℕ) (s e : ℕ → ℝ) :=
  e =o[atTop] (fun n => (h n:ℝ)^2*s n) ∧
  ∀ᶠ n in atTop, Fintype.card (ι n) ≤ n ∧
    PatternBound (μ n) (G n) (Y n) (h n) ((h n)^2) (saving n (s n)) (2^(e n))

def Scale (h : ℕ → ℕ) (s : ℕ → ℝ) :=
  Tendsto h atTop atTop ∧ Tendsto s atTop atTop ∧
    ∃ (β : ℝ) (j : ℕ), 0 < β ∧
      ∀ᶠ n in atTop, 2*T n ≤ (1-β)*h n*s n ∧ (h n:ℝ) ≤ T n ^ j

lemma rare [∀ n, IsFiniteMeasure (μ n)] (prob : Hypothesis μ G Y h s e)
    (sizes : Scale h s) :
    ∀ᶠ n in atTop, (μ n).real {ω | ω ∈ G n ∧ failure (h n) (Y n ω)} ≤
      (2:ℝ)^(-(s n)) := by
  obtain ⟨hh,hs,β,_,hb,H⟩ := sizes
  have cast : Tendsto (fun n => (h n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hh
  filter_upwards [eventually_gt_atTop 0, hh.eventually (eventually_ge_atTop 3),
    hs.eventually (eventually_ge_atTop 0), cast.eventually (eventually_ge_atTop (4/β)),
    hs.eventually (eventually_ge_atTop (8/β)), H, prob.2,
    prob.1.bound (show 0 < β/4 by positivity)] with n hn hl sp left right room good loss
  have le : e n ≤ β/4*(h n:ℝ)^2*s n := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ (h n:ℝ)^2*s n by positivity)] at loss
    exact (le_abs_self _).trans (by rw [mul_assoc];exact loss)
  exact suppress good.2 hn good.1 sp hl room.1
    (by rw [mul_comm];exact (div_le_iff₀ hb).mp left)
    (by rw [mul_comm];exact (div_le_iff₀ hb).mp right) le

lemma tiny (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => (2:ℝ)^(-(s n))) atTop (𝓝 0) := by
  refine ((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp hs).inv_tendsto_atTop.congr' ?_
  exact Eventually.of_forall fun n => (Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) (s n)).symm

end
end MultiplicationBudget.WitnessCodes
