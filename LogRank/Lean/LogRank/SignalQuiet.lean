module

public import LogRank.GibbsCertificate

/-! The two positive marginals are fixed before the competing
laws are chosen. They are within a constant information budget of
uniform and retain at least half the original error probability. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset Correlation

variable {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {b : Bool} {K k a : ℕ} {e : ℝ}

structure Quiet (f : X → Y → Bool) (b : Bool) (e : ℝ) (a : ℕ)
    (p : X → ℝ) (q : Y → ℝ) : Prop where
  best : Opt (gain f b e a) p q
  rows : ∀ x, 0 < p x
  cols : ∀ y, 0 < q y
  paid : 2*(div p+div q) ≤ 5
  original : Correlation.rate f b univ univ = e
  pos : 0 < e
  half : 2*e ≤ 1
  rates : e ≤ 2*expectation (bad f b) p q ∧ expectation (bad f b) p q ≤ e
  control : ∀ u v, Law u → Law v →
    a * (expectation (bad f b) u q + expectation (bad f b) p v -
      expectation (bad f b) p q - expectation (bad f b) u v) ≤
      8*e*(relative u p+relative v q)

theorem quiet [Nonempty X] [Nonempty Y] (h : Calibrated f b K k e)
    (ha : 40 ≤ Correlation.exponent K k) :
    ∃ p q, Quiet f b e (Correlation.exponent K k) p q := by
  obtain ⟨p,q,ho⟩ := optimize (gain f b e (Correlation.exponent K k))
  exact ⟨p,q,ho,fun x => by rw [ho.left_gibbs]; exact gibbs_pos _ x,
    fun y => by rw [ho.swap.left_gibbs]; exact gibbs_pos _ y,
    (ho.budget h).1,h.exact_rate,h.pos,h.half,ho.rates h ha,fun _ _ => cross ho h.pos⟩

end LogRank.Signal
