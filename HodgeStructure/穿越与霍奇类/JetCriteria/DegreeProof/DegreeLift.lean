import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Basic

/-! Returning from the finite normalization to the original local ring. -/
namespace DegreeLift

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Module.Finite R S]
  {f : R} (q : S →+* T)

theorem onto (hf : f ∈ Ring.jacobson R)
    (kernel : ∀ y, q y = 0 → ∃ z, y = algebraMap R S f * z)
    (pull : ∀ t, ∃ a : R, q (algebraMap R S a) = t) :
    Function.Surjective (algebraMap R S) := by
  let L : R →ₗ[R] S := Algebra.linearMap R S
  change Function.Surjective L
  rw [← LinearMap.range_eq_top, ← top_le_iff]
  apply Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
    (I := Ideal.span {f}) ((Ideal.span_singleton_le_iff_mem _).mpr hf)
  intro x _
  obtain ⟨a,ha⟩ := pull (q x)
  obtain ⟨y,hy⟩ := kernel (x - algebraMap R S a) (by rw [map_sub,ha,sub_self])
  refine Submodule.mem_sup.mpr ⟨algebraMap R S a, ⟨a,rfl⟩, f • y, ?_, ?_⟩
  · exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton f)) (Submodule.mem_top)
  · rw [Algebra.smul_def,←hy,add_sub_cancel]

theorem principal (hf : f ∈ Ring.jacobson R)
    (inj : Function.Injective (algebraMap R S))
    (kernel : ∀ y, q y = 0 → ∃ z, y = algebraMap R S f * z)
    (pull : ∀ t, ∃ a : R, q (algebraMap R S a) = t)
    {r : R} (van : q (algebraMap R S r) = 0) : f ∣ r := by
  obtain ⟨y,hy⟩ := kernel _ van
  obtain ⟨a,ha⟩ := onto q hf kernel pull y
  exact ⟨a, inj (by rw [map_mul,ha,hy])⟩

theorem thick (hf : f ∈ Ring.jacobson R)
    (inj : Function.Injective (algebraMap R S))
    (kernel : ∀ y, q y = 0 → ∃ z, y = algebraMap R S f * z)
    (pull : ∀ t, ∃ a : R, q (algebraMap R S a) = t)
    (J : Ideal R) (hf2 : f^2 ∈ J)
    (red : ∀ r ∈ J, q (algebraMap R S r) = 0)
    (normal : ∀ r, f*r ∈ J → q (algebraMap R S r) = 0) :
    J = Ideal.span {f^2} := by
  apply le_antisymm
  · intro r hr
    obtain ⟨a,ha⟩ := principal q hf inj kernel pull (red r hr)
    rw [ha] at hr
    obtain ⟨b,hb⟩ := principal q hf inj kernel pull (normal a hr)
    rw [Ideal.mem_span_singleton]
    exact ⟨b, by rw [ha,hb,pow_two,mul_assoc]⟩
  · exact (Ideal.span_singleton_le_iff_mem _).mpr hf2

end DegreeLift
