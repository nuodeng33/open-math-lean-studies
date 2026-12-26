module

public import WitnessCodes.Powers
public import WitnessCodes.Choices

@[expose] public section
namespace MultiplicationBudget.WitnessCodes
open WitnessRows WitnessSampling Finset Module
noncomputable section

open SecondTerm MeasureTheory Filter Asymptotics
open scoped Topology Pointwise
variable {Ω ι : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (ι n)]
    {μ : ∀ n, Measure (Ω n)} {G : ∀ n, Set (Ω n)} {Y : ∀ n, Ω n → ι n → ℤ}
    {s e : ℕ → ℝ} {h : ℕ → ℕ}
variable [∀ n, IsFiniteMeasure (μ n)]

theorem uniform (prob : Hypothesis μ G Y h s e) (sizes : Scale h s)
    (k l : ℕ) : Tendsto (fun n =>
      (μ n).real {ω | ω ∈ G n ∧ ¬AllSums n k l (Y n ω)}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    ?_ (tiny sizes.2.1)
  filter_upwards [rare prob sizes, outside sizes k l] with n b good
  refine le_trans (measureReal_mono ?_) b
  intro ω hω
  exact ⟨hω.1,by_contra fun hn => hω.2 (good _ hn)⟩

/-- The original scale requires no speed for the divergence of s. -/
theorem simultaneous (hs : Tendsto s atTop atTop)
    (prob : Hypothesis μ G Y (fun n => ⌈T n⌉₊) s e) (k l : ℕ) :
    Tendsto (fun n => (μ n).real {ω | ω ∈ G n ∧ ¬AllSums n k l (Y n ω)}) atTop (𝓝 0) :=
  uniform prob (standard hs) k l

/-- One can intersect success with any additional event of joint probability
bounded below. No conditional law on the success event is required. -/
theorem specialize (prob : Hypothesis μ G Y h s e) (sizes : Scale h s)
    {δ : ℝ} (pos : 0 < δ) {E : ∀ n, Set (Ω n)}
    (often : ∀ᶠ n in atTop, δ ≤ (μ n).real (G n ∩ E n)) (k l : ℕ) :
    ∀ᶠ n in atTop, ∃ ω ∈ G n ∩ E n, AllSums n k l (Y n ω) := by
  filter_upwards [often, (uniform prob sizes k l).eventually (gt_mem_nhds pos)] with n p q
  by_contra! none
  exact q.not_ge (p.trans (measureReal_mono (fun ω hω => ⟨hω.1,none ω hω⟩)))

end
end MultiplicationBudget.WitnessCodes
