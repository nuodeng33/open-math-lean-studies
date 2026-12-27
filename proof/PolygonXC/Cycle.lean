module

public import PolygonXC.CyclePay
public import PolygonXC.CycleScale

/-! Simultaneous scaling for ordered positive costs via the two oriented
    four-point comparisons and one potential for each ascending cut. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace PolygonXC

/-- The cut condition controls every descending path segment with sources in
    `(i,j]`. The ascending cost bound also covers the empty segment. -/
theorem cycle_scaling {I : Type*} [Fintype I] [LinearOrder I] (C : I → I → ℝ)
    (hpos : ∀ i j, 0 < C i j)
    (hdiag : ∀ i, C i i = 1)
    (hup : ∀ a b c d, a < b → b < c → c < d → C a d * C b c ≤ C a c * C b d)
    (hdn : ∀ a b c d, a < b → b < c → c < d → C c b * C d a ≤ C c a * C d b)
    (hge : ∀ i j, i < j → 1 ≤ C i j)
    (hpay : ∀ i j, i < j → ∃ f : I → ℝ, (∀ k, 0 < f k) ∧ (∀ l, l ≤ i → f l = 1) ∧
      (∀ k, i < k → k ≤ j → 1 ≤ C i j * f k) ∧
      (∀ k l, i < k → k ≤ j → l < k → f k ≤ C k l * f l)) :
    ∃ α : I → ℝ, (∀ i, 0 < α i) ∧ ∀ i j, α i ≤ C i j * α j := by
  have ht : Cycle.Ordered (fun i j => C j i) := by
    intro a b c d hab hbc hcd
    exact (mul_comm _ _).le.trans (hdn a b c d hab hbc hcd)
  have he : ∀ i j, i < j → Cycle.Payment C i j (C i j) :=
    fun i j hij => ⟨hge i j hij, hpay i j hij⟩
  exact Cycle.scale_of_cost C hpos hdiag (fun i l =>
    Cycle.closed_cost hpos hdiag hup ht he (l.length + 1) i l (Nat.lt_succ_self _))

end PolygonXC
