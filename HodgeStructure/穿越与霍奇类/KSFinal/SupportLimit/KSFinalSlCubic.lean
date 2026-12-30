import KSFinalSlUniform

namespace KSFinal
namespace SupportLimit

open Finset

variable {d : ℕ} {I : Type*} [Fintype I]

/-- Explicitly rescale all observed coordinates. The leading coefficient
vanishes at every specialization off the coordinate boundary, for
one common choice of radii and without requiring the same ring at all
relations (the applications specialize the ring separately). -/
theorem torus (S : I → Finset (Exponent d)) (ne : ∀ i, (S i).Nonempty) :
    ∃ B : ℕ, 1 < B ∧
      (∀ j : Fin d, 0 < B^j.val ∧ B^j.val < B^d) ∧
      (∑ j : Fin d, B^j.val) < B^d ∧
      ∀ i, ∃ x ∈ S i,
        ∀ (R K : Type) [CommRing R] [CommRing K]
          (s : R) (f : R →+* K) (z : Fin d → R) (p : Exponent d → R),
          (∀ a, s*a=0 → a=0) → f s = 0 → (∀ j, IsUnit (f (z j))) →
          (∑ y ∈ S i, (s^(B^d))^y.1 *
            (∏ j : Fin d, ((s^(B^j.val))*z j)^(y.2 j)) * p y) = 0 →
          f (p x) = 0 := by
  obtain ⟨B,h,r,t,m⟩ := simultaneous S ne
  refine ⟨B,h,r,t,fun i => ?_⟩
  obtain ⟨x,hx,e⟩ := m i
  refine ⟨x,hx,?_⟩
  intro A L _ _ s f z p reg zero un rel
  let u := fun y : Exponent d => ∏ j, z j^(y.2 j)
  have unit : IsUnit (f (u x)) := by
    unfold u
    rw [map_prod]
    suffices ∀ J : Finset (Fin d), IsUnit (∏ j ∈ J, f (z j ^ x.2 j)) from this univ
    intro J
    induction J using Finset.induction with
    | empty => simp
    | @insert j J n ih =>
      rw [prod_insert n,map_pow]
      exact ((un j).pow _).mul ih
  apply leading _ _ u p s reg f zero x hx e unit
  refine Eq.trans (sum_congr rfl ?_) rel
  intro y _
  rw [substitution s z B y,mul_assoc]

end SupportLimit
end KSFinal
