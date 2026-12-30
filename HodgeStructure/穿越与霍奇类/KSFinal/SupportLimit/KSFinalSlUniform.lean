import KSFinalSlInitial

namespace KSFinal
namespace SupportLimit

open Finset

variable {d : ℕ} {I R K : Type*} [Fintype I] [CommRing R] [CommRing K]

/-- One choice works simultaneously for all the given relations,
and a fortiori for all charts and coordinate selections used in
the finite list. No integral-domain hypothesis on the special fiber. -/
theorem recover (S : I → Finset (Exponent d)) (ne : ∀ i, (S i).Nonempty) :
    ∃ B : ℕ, 1 < B ∧
      (∀ j : Fin d, 0 < B^j.val ∧ B^j.val < B^d) ∧
      (∑ j : Fin d, B^j.val) < B^d ∧
      ∀ i, ∃ x ∈ S i,
        ∀ (s : R) (f : R →+* K) (u p : Exponent d → R),
          (∀ a, s*a=0 → a=0) → f s = 0 →
          (∀ y ∈ S i, IsUnit (f (u y))) →
          (∑ y ∈ S i, s ^ (weight B y) * (u y * p y)) = 0 →
          f (p x) = 0 := by
  obtain ⟨B,h,r,t,m⟩ := simultaneous S ne
  refine ⟨B,h,r,t,fun i => ?_⟩
  obtain ⟨x,hx,e⟩ := m i
  refine ⟨x,hx,fun s f u p reg zero un rel => ?_⟩
  exact leading _ _ u p s reg f zero x hx e (un x hx) rel

omit [Fintype I] in
theorem substitution (s : R) (v : Fin d → R) (B : ℕ) (p : Exponent d) :
    (s^(B^d))^p.1 * (∏ i : Fin d, ((s^(B^i.val))*v i)^(p.2 i)) =
    s^(weight B p) * (∏ i : Fin d, v i^(p.2 i)) := by
  unfold weight digits
  simp_rw [mul_pow,← pow_mul]
  rw [prod_mul_distrib,pow_add,Finset.prod_pow_eq_pow_sum]
  simp [Nat.mul_comm,mul_assoc]

end SupportLimit
end KSFinal
