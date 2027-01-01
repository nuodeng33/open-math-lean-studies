import MoExact

namespace SignalPair
open Finset
variable {I : Type} [Fintype I] {M : I → I → ℤ} {t h r : ℤ} {x y : I → ℤ}
variable {H : Type} [Fintype H] [Nonempty H] [Nonempty I]

theorem ordinary (hm : 2 ≤ (Fintype.card H : ℤ)*Fintype.card I) (hr : 1 ≤ r) :
    (∃ t, Can I (Fintype.card H) t r) ↔
      ((Fintype.card H : ℤ)*Fintype.card I)%2 = 0 ∨ 2 ≤ r := by
  simp_rw [all_counts]
  exact basic hm hr

theorem short (hm : 2 ≤ (Fintype.card H : ℤ)*Fintype.card I) (hr : r = 1 ∨ r = 2) :
    priced I (Fintype.card H) r ↔
      ((Fintype.card H : ℤ)*Fintype.card I - r)%2 = 1 := by
  rw [coincide,first_two hm hr]

omit [Nonempty I] [Nonempty H] in
theorem construction [DecidableEq I] (a : I) (b : H) (σ : I → Equiv.Perm I)
    (hσ : ∀ i, σ i i = a) (w : window ((Fintype.card H : ℤ)*Fintype.card I) t r) :
    ∃ μ : I × H → ℤ, Sgn μ ∧ μ (a,b) = 1 ∧
      Rows (Main (folded σ μ)) (Back (folded σ μ)) (Fintype.card H) (2*t) ∧
      AllTypes (Main (folded σ μ)) (Back (folded σ μ)) r := by
  obtain ⟨μ,x,y,T⟩ := available a b σ hσ w
  exact ⟨μ,x,y,checks T w.1,ready T w.1 w.2.1⟩

end SignalPair
