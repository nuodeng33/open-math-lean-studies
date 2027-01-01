import TiltInverseOperator

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}

def Falls (E C : Module.End ℚ V) (n : ℕ) (v : ℕ → V) : Prop :=
  ∀ i, i+1 < n → E (v i) = v (i+1) ∧ ∃ a : ℚ, a ≠ 0 ∧ C (v (i+1)) = a • v i

theorem triple_chain
    (he : ∀ i, i+1 < n → E (v i) = v (i+1))
    (hc : ∀ i, i+1 < n → C (v (i+1)) = coeff (-3) n (i+1) • v i) :
    Falls E C n v := by
  intro i hi
  exact ⟨he i hi, _, every_step (by omega) hi,hc i hi⟩

theorem all_chains {z : ℚ} (hz : Safe z)
    (he : ∀ i, i+1 < n → E (v i) = v (i+1))
    (hc : ∀ i, i+1 < n → C (v (i+1)) = coeff z n (i+1) • v i)
    (hg : ∀ i, i+1 < n → G (v (i+1)) = coeff z n (n-(i+1)) • v i) :
    Falls E (adjSum E C G) n v := by
  intro i hi
  exact ⟨he i hi, _,(positive hz (by omega) hi).ne',adj_step (he i hi) (hc i hi) (hg i hi)⟩

end TiltInverse
