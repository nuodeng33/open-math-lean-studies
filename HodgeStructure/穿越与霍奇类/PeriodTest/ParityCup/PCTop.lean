import PCRank
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace ParityCup

section
variable {R A B K : Type*} [CommRing R] [CommRing A] [CommRing B] [AddCommGroup K]

theorem trace_kernel (f : R →+* A) (g : R →+* B)
    (hg : Function.Surjective g) (t : A →+ K) (s : B →+ K)
    (same : ∀ x, t (f x) = s (g x))
    (sep : ∀ b, (∀ c, s (b*c) = 0) → b = 0) :
    RingHom.ker f ≤ RingHom.ker g := by
  intro x hx
  apply RingHom.mem_ker.mpr
  apply sep
  intro c
  obtain ⟨y,rfl⟩ := hg c
  rw [← map_mul,← same,map_mul,RingHom.mem_ker.mp hx,zero_mul,map_zero]

theorem frobenius_image (f : R →+* A) (g : R →+* B)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (t : A →+ K) (s : B →+ K) (same : ∀ x, t (f x) = s (g x))
    (sep : ∀ b, (∀ c, s (b*c) = 0) → b = 0) :
    ∃ q : A →+* B, Function.Surjective q ∧ (∀ x, q (f x) = g x) ∧
      (∀ a, a ∈ RingHom.ker q ↔ ∀ b, t (a*b) = 0) ∧
      Nonempty ((A ⧸ RingHom.ker q) ≃+* B) := by
  let q : A →+* B := f.liftOfSurjective hf ⟨g,trace_kernel f g hg t s same sep⟩
  have hq (x : R) : q (f x) = g x :=
    RingHom.liftOfSurjective_comp_apply f hf ⟨g,trace_kernel f g hg t s same sep⟩ x
  have sur : Function.Surjective q := by
    intro b
    obtain ⟨x,rfl⟩ := hg b
    exact ⟨f x,hq x⟩
  refine ⟨q,sur,hq,?_,⟨RingHom.quotientKerEquivOfSurjective sur⟩⟩
  intro a
  obtain ⟨x,rfl⟩ := hf a
  rw [RingHom.mem_ker,hq]
  constructor
  · intro h b
    obtain ⟨y,rfl⟩ := hf b
    rw [← map_mul,same,map_mul,h,zero_mul,map_zero]
  · intro h
    apply sep
    intro c
    obtain ⟨y,rfl⟩ := hg c
    rw [← map_mul,← same,map_mul,h]

end

theorem twenty {M J : Type*} [AddCommGroup M] [Fintype J]
    (H : ℕ → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module ℚ (H i)]
    [∀ i, Module.Finite ℚ (H i)]
    (h u : M) (φ : (r : ℕ) → Cell 20 r → Cell 20 r → J → M →+ ℤ)
    (lo : ∀ r ≤ 20, LowerOdd (φ r) h u) (hi : ∀ r ≤ 20, DistinctTest (φ r) h)
    (v : (r : ℕ) → Cell 20 r → H r)
    (l : (r : ℕ) → Cell 20 r → H r →ₗ[ℚ] ℚ)
    (hc : ∀ r ≤ 20, ∀ x y, l r y (v r x) = (read (φ r) h x y : ℚ)) :
    34134779536 ≤ Module.finrank ℚ (H 10) ∧
    137846528820 ≤ ∑ i ∈ Finset.range 21, Module.finrank ℚ (H i) :=
  actual_numbers (fun i ↦ Module.finrank ℚ (H i))
    (fun i h ↦ rank_lower (lo i h) (hi i h) (hc i h))

end ParityCup