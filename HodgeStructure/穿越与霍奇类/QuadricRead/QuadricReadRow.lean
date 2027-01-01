import QuadricReadStable

namespace QuadricRead

variable {R : Type*} [CommRing R]
  {N M : ℕ → Type*} {S : ℕ → ℕ → Type*}
  [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  [∀ i b, AddCommGroup (S i b)] [∀ i b, Module R (S i b)]
  (s : ∀ i, N i →ₗ[R] N (i+1)) (u : ∀ i, M i →ₗ[R] M (i+1))
  (r : ∀ i b, M (i+b) →ₗ[R] S i b) (δ : ∀ i b, S i b →ₗ[R] N i)

structure LongRow : Prop where
  tail : ∀ i, Function.Surjective (s i)
  ker : ∀ i b, (r i b).ker = (steps u i b).range
  lift : ∀ i b y, δ i b y = 0 → ∃ x, r i b x = y
  closed : ∀ i b y, steps s i b (δ i b y) = 0

variable [IsNoetherian R (N 0)] (h : LongRow s u r δ)

include h in
theorem all_onto :
    ∃ a, ∀ i, a ≤ i → ∀ b, Function.Surjective (r i b) := by
  obtain ⟨a,ha⟩ := all_steps s h.tail
  refine ⟨a,fun i hi b y => h.lift i b y ?_⟩
  apply ha i hi b
  rw [map_zero,h.closed]

include h in
theorem stable_quotients :
    ∃ a, ∀ i, a ≤ i → ∀ b,
      ∃ e : (M (i+b) ⧸ (steps u i b).range) ≃ₗ[R] S i b,
        ∀ x, e ((steps u i b).range.mkQ x) = r i b x := by
  obtain ⟨a,ha⟩ := all_onto s u r δ h
  refine ⟨a,fun i hi b => ?_⟩
  let f := r i b
  let e := (Submodule.quotEquivOfEq (steps u i b).range f.ker (h.ker i b).symm).trans
    (f.quotKerEquivOfSurjective (ha i hi b))
  exact ⟨e,fun _ => rfl⟩

end QuadricRead
