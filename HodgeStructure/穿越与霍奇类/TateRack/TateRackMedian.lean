import TateRackMoment

namespace TateRack

open Finset

noncomputable def admitted (q : ℕ) (t : ℝ) :=
  retained (range (q-2+1)) (mass (q-2) t) Nat.cast (2*q*t^2)

theorem prefix_bound {q : ℕ} {t : ℝ} (hq : 2 ≤ q) (ht : 0 < t) :
    (1+t^2)^(q-2) ≤ 2 * admitted q t := by
  unfold admitted
  have hq' : 0 < q := by omega
  rw [← binomial]
  apply split_half _ _ _ _ (by positivity)
  · exact fun k _ => positive_mass _ _ k
  · exact fun k _ => Nat.cast_nonneg k
  · rw [binomial]
    linarith only [cap_moment q t]

noncomputable def takeWeight (q i : ℕ) (t : ℝ) :=
    (q.choose 2 : ℝ) * (t^i)^2 * admitted q t

theorem assigned {q i : ℕ} {t : ℝ} (h : Fit q i t) (ht : 0 < t) :
    Nonempty ((Σ k : Subtype (keep q t), InPos q k) ↪
               (Σ k : Subtype (keep q t), OutPos q i k)) ∧
    q.choose 2 * (t^i)^2 * (1+t^2)^(q-2) ≤ 2 * takeWeight q i t := by
  refine ⟨separate_outputs h, ?_⟩
  unfold takeWeight
  rw [mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (prefix_bound h.size ht) (by positivity)

end TateRack
