import TateRackScale

namespace TateRack

/-- Keep a complete prefix of the binomial distribution on the h slots. -/
def keep (q : ℕ) (t : ℝ) (k : ℕ) := (k:ℝ) < 2*q*t^2

structure Fit (q i : ℕ) (t : ℝ) : Prop where
  size : 2 ≤ q
  high : 2 ≤ i
  regime : (i = 2 ∧ q*t^2 ≤ (1:ℝ)/2) ∨
    (3^i * 2^(i-2) * ((q:ℝ)*t^i)^2 ≤ 2 ∧ 6*t^2 ≤ 1 ∧ (i:ℝ) ≤ q*t^2)

variable {q i k : ℕ} {t : ℝ}

theorem uniform_capacity (h : Fit q i t) (hk : keep q t k) :
    starts q k ≤ finishes q i k := by
  rcases h.regime with ⟨rfl,hw⟩ | ⟨ha,hb,hc⟩
  · have hl : (k:ℝ) < 1 := by unfold keep at hk; linarith
    have he : k < 1 := by exact_mod_cast hl
    rw [show k = 0 by omega, pair_full]
  · exact safe h.high ha hb hc hk.le

theorem separate_outputs (h : Fit q i t) :
    Nonempty ((Σ k : Subtype (keep q t), InPos q k) ↪
               (Σ k : Subtype (keep q t), OutPos q i k)) :=
  disjoint _ fun _ => uniform_capacity h

theorem same_degree (i k : ℕ) : 2 * i + 2 * k = 2 * (k+i) := by omega

end TateRack
