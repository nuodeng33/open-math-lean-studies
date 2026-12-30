import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Rat.Defs

namespace KSFinal
namespace HalfDensity

open Finset Module

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℚ E] [Module ℚ F]
    [FiniteDimensional ℚ E]

/-- Orthogonality after applying an operator with a known kernel. -/
theorem obstruct (U V : Subspace ℚ E) (T : E →ₗ[ℚ] Module.Dual ℚ E)
    (p : ∀ x ∈ U, ∀ y ∈ V, T x y = 0) :
    finrank ℚ U + finrank ℚ V ≤ finrank ℚ E + finrank ℚ (LinearMap.ker T) := by
  let A := T.comp U.subtype
  have r : LinearMap.range A ≤ V.dualAnnihilator := by
    rintro z ⟨x,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (p x x.property)
  have s : (LinearMap.ker A).map U.subtype ≤ LinearMap.ker T := by
    rintro z ⟨x,h,rfl⟩
    exact h
  have p1 := Submodule.finrank_mono r
  have p2 := Submodule.finrank_mono s
  rw [Submodule.finrank_map_subtype_eq] at p2
  have p3 := A.finrank_range_add_finrank_ker
  have p4 := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  omega

/-- The generating directions themselves consist only of the unit and
the specified two-input evaluations. -/
def supplied (U V : Subspace ℚ E) (e : F) (C : E → E → F) : Set F :=
  {z | z=e ∨ ∃ x ∈ U, ∃ y ∈ V, C x y = z}

theorem fill (U V : Subspace ℚ E) (e : F) (C : E → E → F) (K : ℕ)
    (lift : ∀ ξ : Module.Dual ℚ F, ξ ≠ 0 → ξ e = 0 →
       ∃ T : E →ₗ[ℚ] Module.Dual ℚ E,
         (∀ x y, T x y = ξ (C x y)) ∧ finrank ℚ (LinearMap.ker T) ≤ K)
    (h : finrank ℚ E + K < finrank ℚ U + finrank ℚ V) :
    Submodule.span ℚ (supplied U V e C) = ⊤ := by
  rw [← Submodule.dualAnnihilator_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro ξ m
  rw [Submodule.mem_bot]
  by_contra nz
  have vanish : ∀ z ∈ supplied U V e C, ξ z = 0 :=
    fun _ hz => (Submodule.mem_dualAnnihilator _).mp m _ (Submodule.subset_span hz)
  obtain ⟨T,t,d⟩ := lift ξ nz (vanish _ (.inl rfl))
  have low := obstruct U V T (fun x a y b => by
    rw [t]
    exact vanish _ (.inr ⟨x,a,y,b,rfl⟩))
  omega

theorem full (U : Subspace ℚ E) (A : Subspace ℚ F) (e : F) (C : E → E → F) (K : ℕ)
    (he : e ∈ A) (hC : ∀ x ∈ U, ∀ y ∈ U, C x y ∈ A)
    (lift : ∀ ξ : Module.Dual ℚ F, ξ ≠ 0 → ξ e = 0 →
       ∃ T : E →ₗ[ℚ] Module.Dual ℚ E,
         (∀ x y, T x y = ξ (C x y)) ∧ finrank ℚ (LinearMap.ker T) ≤ K)
    (h : finrank ℚ E + K < 2*finrank ℚ U) : A = ⊤ := by
  apply top_unique
  rw [← fill U U e C K lift (by omega)]
  apply Submodule.span_le.mpr
  rintro z (rfl|⟨x,a,y,b,rfl⟩)
  · exact he
  exact hC _ a _ b

end HalfDensity
end KSFinal
