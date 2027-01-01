import Mathlib.RingTheory.PowerSeries.Substitution

open PowerSeries
namespace Germ
variable {K : Type*} [Field K]

theorem compose (p x : K⟦X⟧) (hp : constantCoeff p = 0)
    (h1 : IsUnit (coeff 1 p)) (hx : constantCoeff x = 0) :
    (p.substInvOfIsUnit h1).subst (p.subst x : K⟦X⟧) = x := by
  rw [← PowerSeries.subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hp)
      (HasSubst.of_constantCoeff_zero' hx), subst_substInvOfIsUnit_left p hp h1,
        PowerSeries.subst_X (HasSubst.of_constantCoeff_zero' hx)]

theorem recover_order (p x : K⟦X⟧) (hp : constantCoeff p = 0)
    (h1 : IsUnit (coeff 1 p)) (hx : constantCoeff x = 0) :
    PowerSeries.order (p.subst x : K⟦X⟧) = x.order := by
  refine le_antisymm ?_ (le_order_subst_right' hx hp)
  calc
    _ ≤ PowerSeries.order ((p.substInvOfIsUnit h1).subst (p.subst x : K⟦X⟧)) :=
      le_order_subst_right' (constantCoeff_subst_eq_zero hx p hp)
        (p.constantCoeff_substInvOfIsUnit h1)
    _ = _ := by rw [compose p x hp h1 hx]

theorem compare_order (p q x y t : K⟦X⟧) (hp : constantCoeff p = 0)
    (hq : constantCoeff q = 0) (h1 : IsUnit (coeff 1 p))
    (hx : constantCoeff x = 0) (hy : constantCoeff y = 0)
    (eq : (p.subst x : K⟦X⟧) = t * (q.subst y : K⟦X⟧)) :
    y.order ≤ x.order := by
  rw [← recover_order p x hp h1 hx,eq,PowerSeries.order_mul]
  exact (le_order_subst_right' hy hq).trans le_add_self

theorem unit_of_order (p x : K⟦X⟧) (b : ℕ) (hb : b ≠ 0)
    (hp : constantCoeff p = 0) (hx : constantCoeff x = 0)
    (hord : x.order = b) (eq : PowerSeries.order (p.subst x : K⟦X⟧) = b) :
    IsUnit (coeff 1 p) := by
  rw [isUnit_iff_ne_zero]
  intro h
  have h2 : (↑(2:ℕ):ℕ∞) ≤ p.order := by
    apply PowerSeries.nat_le_order_iff.mpr
    intro i hi
    have ha : i = 0 ∨ i = 1 := by omega
    rcases ha with rfl|rfl
    · simpa using hp
    · exact h
  have aux : x.order * p.order ≤ PowerSeries.order (p.subst x : K⟦X⟧) := by
    rw [PowerSeries.order_eq_order]
    conv_rhs => rw [PowerSeries.order_eq_order]
    exact PowerSeries.le_order_subst x (HasSubst.of_constantCoeff_zero' hx) p
  have e := le_trans (mul_le_mul_right h2 x.order) aux
  rw [eq,hord,← ENat.natCast_mul,ENat.natCast_le_natCast] at e
  omega

end Germ
