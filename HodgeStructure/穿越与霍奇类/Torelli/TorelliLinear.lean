import TorelliOrbit
noncomputable section
namespace Torelli
open Module LinearMap Submodule

variable {P V : Type*} [AddCommGroup P] [Module ℚ P] [AddCommGroup V] [Module ℚ V]

variable {ι : Type*} {v : ι → V} {φ : ι → Module.Dual ℚ V}
  {L : AddSubgroup (P →ₗ[ℚ] V)}

/-- All prescribed rational matrices occur after clearing denominators.
The assumptions involve only the *integral* shear subgroup and the list
of transvections. -/
theorem actual [Module.Finite ℚ P] [Module.Finite ℚ V]
    (invariant : ∀ i, ∀ a ∈ L, (LinearMap.id + (φ i).smulRight (v i)).comp a ∈ L)
    (connect : ∀ i j, Relation.ReflTransGen (linked v φ) i j)
    (hv : Submodule.span ℚ (Set.range v) = ⊤)
    (hp : ∀ y : V, (∀ i, φ i y = 0) → y = 0)
    (hL : ∀ x : P, (∀ a ∈ L, a x = 0) → x = 0)
    (a : P →ₗ[ℚ] V) : ∃ k : ℕ, 0 < k ∧ k • a ∈ L := by
  let R := Submodule.span ℚ (L : Set (P →ₗ[ℚ] V))
  have h : ∀ i, normalized R ((φ i).smulRight (v i)) := by
    intro i
    have u := take_difference (stable_span _ (invariant i))
    rw [add_comm,add_sub_cancel_right] at u
    exact u
  have hR : ∀ x : P, (∀ f ∈ R, f x = 0) → x = 0 :=
    fun x hx => hL _ fun f hf => hx f (Submodule.subset_span hf)
  apply clear
  exact matrix_sum (all_units h connect hv hp hR) a

theorem scalar_loop [Module.Finite ℚ P] [Module.Finite ℚ V]
    (invariant : ∀ i, ∀ a ∈ L, (LinearMap.id + (φ i).smulRight (v i)).comp a ∈ L)
    (connect : ∀ i j, Relation.ReflTransGen (linked v φ) i j)
    (hv : Submodule.span ℚ (Set.range v) = ⊤)
    (hp : ∀ y : V, (∀ i, φ i y = 0) → y = 0)
    (hL : ∀ x : P, (∀ a ∈ L, a x = 0) → x = 0)
    (f : Module.Dual ℚ P) (u : V) (hu : u ≠ 0) :
    ∃ w : V, w ≠ 0 ∧ f.smulRight w ∈ L := by
  obtain ⟨k,hk,hw⟩ := actual invariant connect hv hp hL (f.smulRight u)
  refine ⟨k • u,?_,?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ,Ne,smul_eq_zero]
    simp [hk.ne',hu]
  · change (LinearMap.smulRightₗ f) (k • u) ∈ L
    rw [map_nsmul]
    exact hw

end Torelli
