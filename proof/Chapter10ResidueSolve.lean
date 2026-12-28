module

public import StructureCompetition.Physical45.FiveReductionField
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Transfer the actual linear solve to the same characteristic-2917
specialization as the five-mark Jacobian. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open Marks45 Transition45
noncomputable section

theorem FRed.sub {x y : ℝ} {u v : K} (h : FRed x u) (k : FRed y v) :
    FRed (x - y) (u - v) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

theorem FRed.unique {x : ℝ} {u v : K} (h : FRed x u) (k : FRed x v) : u = v := by
  have hr := h.sub k
  rw [sub_self] at hr
  have h0 : embed (u - v) = 0 := Red.zero_right hr
  rw [map_sub] at h0
  exact embed.injective (sub_eq_zero.mp h0)

theorem FRed.zero : FRed 0 0 := by simpa using FRed.of_nat 0
theorem FRed.one : FRed 1 1 := by simpa using FRed.of_nat 1

theorem FRed.real_ne_zero {x : ℝ} {u : K} (h : FRed x u) (n : u ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact n (h.unique FRed.zero)

theorem FRed.sum {n : ℕ} {f : Fin n → ℝ} {g : Fin n → K}
    (h : ∀ i, FRed (f i) (g i)) : FRed (∑ i, f i) (∑ i, g i) := by
  suffices ∀ S : Finset (Fin n), FRed (∑ i ∈ S, f i) (∑ i ∈ S, g i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using FRed.zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

theorem FRed.determinant {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin n) K} (h : ∀ i j, FRed (A i j) (B i j)) :
    FRed A.det B.det := by
  let D : Matrix (Fin n) (Fin n) graph := fun i j => ⟨(A i j, embed (B i j)), h i j⟩
  let f := (RingHom.fst ℝ E).comp graph.subtype
  let g := (RingHom.snd ℝ E).comp graph.subtype
  have hf : f.mapMatrix D = A := rfl
  have hg : g.mapMatrix D = embed.mapMatrix B := rfl
  have ht := D.det.property
  change Red (f D.det) (g D.det) at ht
  rw [RingHom.map_det, RingHom.map_det, hf, hg, ← RingHom.map_det] at ht
  exact ht

private theorem from_cramer {R : Type} [Field R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (x y : Fin n → R)
    (h : A.mulVec x = y) (hn : A.det ≠ 0) (i : Fin n) :
    (A.updateCol i y).det / A.det = x i := by
  rw [← Matrix.cramer_apply, ← h, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hn]

theorem FRed.solve {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin n) K} {x y : Fin n → ℝ} {u v : Fin n → K}
    (entries : ∀ i j, FRed (A i j) (B i j))
    (rhs : ∀ i, FRed (y i) (v i)) (rank : B.det ≠ 0)
    (hx : A.mulVec x = y) (hu : B.mulVec u = v) (i : Fin n) :
    FRed (x i) (u i) := by
  have e : ∀ a b, FRed (A.updateCol i y a b) (B.updateCol i v a b) := by
    intro a b
    by_cases eq : b = i
    · subst b
      rw [Matrix.updateCol_self, Matrix.updateCol_self]
      exact rhs a
    rw [Matrix.updateCol_ne eq, Matrix.updateCol_ne eq]
    exact entries a b
  have h := (FRed.determinant e).div (FRed.determinant entries) rank
  rw [from_cramer A x y hx (FRed.det entries rank), from_cramer B u v hu rank] at h
  exact h

#print axioms FRed.unique
#print axioms FRed.solve
end
end StructureCompetition.Physical45.Radial.FiveReduction
