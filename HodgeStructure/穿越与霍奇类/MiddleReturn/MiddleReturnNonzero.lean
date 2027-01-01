import MiddleReturnSpecial

namespace MiddleReturn

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem powers_inj [CharZero K] {c : ℕ} (hc : c ≠ 0) :
    Function.Injective (fun t : ℕ => (t : K)^c) := by
  intro t s h
  dsimp at h
  rw [← Nat.cast_pow,← Nat.cast_pow] at h
  exact Nat.pow_left_injective hc (Nat.cast_injective h)

open Filter

theorem avoid_cast [CharZero K] {c : ℕ} (hc : c ≠ 0)
    {S : Set K} (hf : S.Finite) :
    ∀ᶠ t : ℕ in atTop, (t : K)^c ∉ S := by
  have hp := hf.preimage (f := fun t : ℕ => (t : K)^c) (powers_inj hc).injOn
  obtain ⟨b,hb⟩ := hp.bddAbove
  refine eventually_atTop.mpr ⟨b+1,fun t ht h => ?_⟩
  exact Nat.not_lt_of_ge (hb (show t ∈ _ from h)) ht

theorem pencil_large [CharZero K] [FiniteDimensional K V] {c : ℕ} (hc : c ≠ 0)
    {A : Module.End K V} (h : IsUnit A) (B : Module.End K V) :
    ∀ᶠ t : ℕ in atTop, IsUnit (A + (t : K)^c • B) := by
  exact (avoid_cast hc (pencil_exceptions h B)).mono fun _ h' => not_not.mp h'

end MiddleReturn
