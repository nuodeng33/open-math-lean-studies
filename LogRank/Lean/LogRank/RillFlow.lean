module

public import LogRank.RillStep
public import LogRank.RillPeak
public import LogRank.BrookPeakAll

/-! Run the flow once and apply the two maxima with a free rate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.Rill

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate

open Set
variable {Z : Type} [Fintype Z] {D d k N : ℕ} {u : Coef Z D} {X L : ℝ}
    {F O : ℝ → FieldOf (Key Z D)} {A : ℝ → Key Z D → FieldOf (Key Z D)}

/-- The observed energy controls the square along the entire trajectory. -/
theorem travel {δ : ℝ} (hδ : 0 < δ) (hdδ : δ ≤ 1)
    (h : Travel (changeProduct (Q u)) d k (√(d:ℝ)*L) (bandTime (N+1)) (band u N) F O A)
    (hd : 1 ≤ d) (hk : k+k ≤ d)
    (hfire : ∀ t ∈ Icc 0 (bandTime (N+1)), Bound u d L N t δ)
    (hsource : ∀ t ∈ Icc 0 (bandTime (N+1)),
      vsq d (source (changeProduct (Q u)) d (√(d:ℝ)*L)
        (fun i => W (bandTime (N+1)) (band u N i) t)
        (fun i => V (band u N i) t) (fun i => b (band u N i) t) (F t)) ≤
        δ^4*(load d (fun i => g (band u N i) t) (F t*F t) + sqMean d (F t*F t))/2^260)
    (hO : ∀ t ∈ Icc 0 (bandTime (N+1)), q δ t * sqMean d (O t) ≤ X) :
    ∀ t ∈ Icc 0 (bandTime (N+1)), q δ t * sqMean d (F t * F t) ≤ 4*X := by
  let T := bandTime (N+1)
  let H := fun t => sqMean d (F t * F t)
  let E := fun t => vsq d (A t)
  let p := fun t => sqMean d (O t)
  let g₀ := fun t i => g (band u N i) t
  let h₀ := fun t => load d (g₀ t) (F t * F t)
  let z := fun t => ∑ i, load d (g₀ t) (A t i)
  let Γ := fun t i => 1 + b (band u N i) t / 2
  have hc (t : ℝ) (i : Key Z D) : 1 ≤ Γ t i :=
    le_add_of_nonneg_right (div_nonneg (b_pos _ _).le (by norm_num))
  have hg (t : ℝ) (i : Key Z D) : 0 ≤ g₀ t i := (g_pos _ _).le
  have hs (t : ℝ) (ht : t ∈ Icc 0 T) :=
    (hfire t ht).peak_step hδ hdδ hd (h.small t) hk (h.short t) (hc t) (hsource t ht) (h.observe t)
  have hh (t : ℝ) := (h.slope t).square_slope d
  have hz (t : ℝ) := vsq_slope (z := A) (h.marked t) d
  refine peak (H := H) (Z := E) (h := h₀) (z := z) (p := p)
    (H' := deriv H) (Z' := deriv E) hδ hdδ (bandTime_nonneg _)
    (fun _ _ => sqMean_nn _) (fun _ _ => vsq_nn _)
    (fun t _ => Driver.load_nn d (hg t) _)
    (fun t _ => Finset.sum_nonneg fun _ _ => Driver.load_nn d (hg t) _)
    (fun _ _ => sqMean_nn _) hO ?_ ?_
    (fun t _ => (hh t).differentiableAt.hasDerivAt)
    (fun t _ => (hz t).differentiableAt.hasDerivAt) ?_ ?_ (fun t ht => (hs t ht).2.2)
  · simp [E,h.stop,vsq,sqMean]
  · rw [show H T = p T by simp only [H,p,T,h.meet]]
  · intro t ht
    exact (hs t ht).1.trans_eq (hh t).deriv.symm
  intro t ht
  exact (hs t ht).2.1.trans_eq (hz t).deriv.symm

end LogRank.Square.Fast.Brook.Rill
