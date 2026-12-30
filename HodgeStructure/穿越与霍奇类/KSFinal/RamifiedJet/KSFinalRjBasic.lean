import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring

namespace KSFinal
noncomputable section
namespace RamifiedJet
open PowerSeries

variable {K : Type*} [Field K] {q e r D h : ℕ}

/-- The actual truncated power-series ring modulo `t^(q+1)`. -/
def cut (K : Type*) [Field K] (q : ℕ) : Ideal K⟦X⟧ :=
  Ideal.span {(X : K⟦X⟧) ^ (q+1)}

abbrev Jet (K : Type*) [Field K] (q : ℕ) := K⟦X⟧ ⧸ cut K q

def jet (K : Type*) [Field K] (q : ℕ) : K⟦X⟧ →+* Jet K q :=
  Ideal.Quotient.mk (cut K q)

def t (K : Type*) [Field K] (q : ℕ) : Jet K q := jet K q X

theorem same_iff (f g : K⟦X⟧) :
    jet K q f = jet K q g ↔ (↑(q+1) : ℕ∞) ≤ (f - g).order := by
  rw [jet, Ideal.Quotient.mk_eq_mk_iff_sub_mem,cut,
    Ideal.mem_span_singleton,X_pow_dvd_iff,PowerSeries.nat_le_order_iff]

theorem vanish_iff (f : K⟦X⟧) :
    jet K q f = 0 ↔ (↑(q+1) : ℕ∞) ≤ f.order := by
  simpa only [map_zero,sub_zero] using (same_iff (q:=q) f 0)

theorem monomial_zero (K : Type*) [Field K] (q e : ℕ) :
    t K q ^ e = 0 ↔ q < e := by
  rw [t, ← map_pow, vanish_iff, order_X_pow, ENat.natCast_le_natCast, Nat.succ_le_iff]

end RamifiedJet
end
end KSFinal
