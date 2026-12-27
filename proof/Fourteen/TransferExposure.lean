module

public import Fourteen.TransferPattern
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Exposed faces in the real realization

A homogeneous form on the affine chart with first coordinate one is a constant minus a
continuous linear functional. Nonnegative forms cut out exposed zero sets. Summing the
incident forms at a label exposes exactly its singleton.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen.Transfer

private def direction : Point →ₗ[ℝ] Vec where
  toFun x := Fin.cons 0 x
  map_add' x y := by
    funext k
    cases k using Fin.cases <;> simp
  map_smul' a x := by
    funext k
    cases k using Fin.cases <;> simp

private lemma linear_part (F : Form) :
    ∃ (a : StrongDual ℝ Point) (c : ℝ), ∀ x, F (hom x) = c - a x := by
  refine ⟨LinearMap.toContinuousLinearMap (-(F.comp direction)), F (hom 0), fun x ↦ ?_⟩
  have he : hom x = hom 0 + direction x := by
    funext k
    cases k using Fin.cases <;> simp [hom, direction]
  rw [he, map_add]
  change F (hom 0) + F (direction x) = F (hom 0) - -F (direction x)
  exact (sub_neg_eq_add _ _).symm

lemma exposed_cut {V : Set Point} (F : Form) (hn : ∀ v ∈ V, 0 ≤ F (hom v)) :
    IsExposed ℝ (convexHull ℝ V) {x ∈ convexHull ℝ V | F (hom x) = 0} := by
  obtain ⟨a, c, he⟩ := linear_part F
  have hzero (x : Point) : F (hom x) = 0 ↔ a x = c := by
    rw [he, sub_eq_zero, eq_comm]
  have hb : convexHull ℝ V ⊆ {x | a x ≤ c} := by
    refine convexHull_min (fun x hx ↦ ?_) (convex_halfSpace_le a.toLinearMap.isLinear c)
    exact sub_nonneg.mp ((he x) ▸ hn x hx)
  rintro ⟨z, hz, hz'⟩
  refine ⟨a, Set.ext (fun x ↦ ?_)⟩
  constructor
  · rintro ⟨hx, hx'⟩
    exact ⟨hx, fun y hy ↦ (hb hy).trans_eq ((hzero x).mp hx').symm⟩
  · rintro ⟨hx, hx'⟩
    exact ⟨hx, (hzero x).mpr ((hb hx).antisymm (((hzero z).mp hz').symm.trans_le (hx' z hz)))⟩

private lemma strict_side_convex (a : StrongDual ℝ Point) (u : Point) :
    Convex ℝ {x | x = u ∨ a x < a u} := by
  refine convex_iff_forall_pos.mpr ?_
  intro x hx y hy b c hb hc hbc
  have h : b * a u + c * a u = a u := by rw [← add_mul, hbc, one_mul]
  have he : a (b • x + c • y) = b * a x + c * a y := by simp
  rcases hx with rfl | hx
  · rcases hy with rfl | hy
    · exact .inl (by rw [← add_smul, hbc, one_smul])
    · exact .inr (by rw [he]; linarith only [h, mul_lt_mul_of_pos_left hy hc])
  · have hy' : a y ≤ a u := hy.elim (fun e ↦ e.symm ▸ le_rfl) le_of_lt
    exact .inr (by rw [he]; linarith only [h, mul_lt_mul_of_pos_left hx hb,
      mul_le_mul_of_nonneg_left hy' hc.le])

namespace Certificate

variable {n : ℕ} {F : Type} [Fintype F] (C : Certificate n F)
  {p : Fin n → Point} {L : F → Form}

lemma singleton_face (h : C.Realizes p L) (i : Fin n) :
    IsExposed ℝ (convexHull ℝ (Set.range p)) {p i} := by
  obtain ⟨A, hz, hpos⟩ := C.isolating_form h i
  obtain ⟨a, c, he⟩ := linear_part A
  have hsub : convexHull ℝ (Set.range p) ⊆ {x | x = p i ∨ a x < a (p i)} := by
    refine convexHull_min ?_ (strict_side_convex a (p i))
    rintro _ ⟨j, rfl⟩
    rcases eq_or_ne i j with hji | hji
    · exact .inl (congrArg p hji.symm)
    · exact .inr (by linarith only [he (p j), he (p i), hz, hpos j hji])
  apply mem_exposedPoints_iff_exposed_singleton.mp
  refine ⟨subset_convexHull ℝ _ (Set.mem_range_self i), a, fun x hx ↦ ?_⟩
  rcases hsub hx with rfl | hlt
  · exact ⟨le_rfl, fun _ ↦ rfl⟩
  · exact ⟨hlt.le, fun hle ↦ (hlt.not_ge hle).elim⟩

lemma extreme_points (h : C.Realizes p L) :
    (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨i, rfl⟩
  exact (C.singleton_face h i).isExtreme.mem_extremePoints

end Certificate

variable {p : Fin 14 → Point} {L : Fin 20 → Form}

lemma singleton_face (h : Pattern (hom ∘ p) L) (i : Fin 14) :
    IsExposed ℝ (convexHull ℝ (Set.range p)) {p i} :=
  table.singleton_face h i

lemma extreme_points (h : Pattern (hom ∘ p) L) :
    (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p :=
  table.extreme_points h

end Fourteen.Transfer
