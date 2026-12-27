module

public import Fourteen.Basic

/-!
# Incidence under an order isomorphism of the nonempty faces

Every nonempty exposed face of a finite hull contains a generator. A generator in the
image of a singleton face detects exactly the faces containing that singleton: if two
image faces meet, their intersection gives a nonempty face below both. Pulling it back
through the order isomorphism proves the converse incidence.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open NonrationalFourPolytopes

namespace Fourteen.Transfer

variable {V W : Finset Point}

lemma contains_generator (A : Faces V) : ∃ x ∈ V, x ∈ A.val := by
  obtain ⟨a, ha⟩ := A.property.1 A.property.2
  obtain ⟨z, hz⟩ := A.property.2
  rw [ha] at hz ⊢
  by_contra h
  have hsub : convexHull ℝ (V : Set Point) ⊆ {x | a x < a z} := by
    refine convexHull_min (fun x hx ↦ ?_) (convex_halfSpace_lt a.toLinearMap.isLinear (a z))
    change a x < a z
    refine lt_of_not_ge (fun hle ↦ h ⟨x, hx, subset_convexHull ℝ _ hx, fun y hy ↦ ?_⟩)
    exact (hz.2 y hy).trans hle
  exact (lt_irrefl (a z)) (hsub hz.1)

lemma incidence_iff (e : Faces V ≃o Faces W) (A B : Faces V) {x y : Point}
    (hA : A.val = {x}) (hy : y ∈ (e A).val) :
    y ∈ (e B).val ↔ x ∈ B.val := by
  constructor
  · intro hy'
    let C : Faces W := ⟨(e A).val ∩ (e B).val,
      (e A).property.1.inter (e B).property.1, ⟨y, hy, hy'⟩⟩
    have ha : e.symm C ≤ A :=
      (e.symm.monotone (show C ≤ e A from Set.inter_subset_left)).trans_eq (e.symm_apply_apply A)
    have hb : e.symm C ≤ B :=
      (e.symm.monotone (show C ≤ e B from Set.inter_subset_right)).trans_eq (e.symm_apply_apply B)
    obtain ⟨z, hz⟩ := (e.symm C).property.2
    have hza : z ∈ A.val := ha hz
    have hzb : z ∈ B.val := hb hz
    rw [hA, Set.mem_singleton_iff] at hza
    exact hza ▸ hzb
  · intro hx
    have hab : A ≤ B := by
      change A.val ⊆ B.val
      rw [hA]
      exact Set.singleton_subset_iff.mpr hx
    exact (show (e A).val ⊆ (e B).val from e.monotone hab) hy

private def tail : Vec →ₗ[ℝ] Point := LinearMap.pi (fun i ↦ LinearMap.proj i.succ)

/-- Turn the exposing functional into a homogeneous slack. No rationality assumption
on the functional is needed. -/
lemma face_form (A : Faces W) :
    ∃ F : Form, ∀ w ∈ W, (w ∈ A.val → F (hom w) = 0) ∧ (w ∉ A.val → 0 < F (hom w)) := by
  obtain ⟨a, ha⟩ := A.property.1 A.property.2
  obtain ⟨z, hz⟩ := A.property.2
  let F : Form := a z • (LinearMap.proj (0 : Fin 5)) - a.toLinearMap.comp tail
  have he (x : Point) : F (hom x) = a z - a x := by
    change a z * 1 - a x = _
    rw [mul_one]
  refine ⟨F, fun w hw ↦ ?_⟩
  rw [ha] at hz ⊢
  rw [he]
  have hm := subset_convexHull ℝ (W : Set Point) hw
  constructor
  · exact fun h ↦ sub_eq_zero.mpr ((h.2 z hz.1).antisymm (hz.2 w hm))
  · intro hn
    exact sub_pos.mpr (lt_of_not_ge (fun hle ↦ hn ⟨hm, fun y hy ↦ (hz.2 y hy).trans hle⟩))

end Fourteen.Transfer
