module

public import StructureCompetition.PencilSelection.MovingColumns

/-!
# Resolving the two degree-sixteen columns

ONE-DIRECTION-SHARED.md §1. After subtracting the existing columns,
TL has residual -h HX³ at the reference data. The computation leaves
the fourth direction of every approximating program unrestricted.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {B : ℕ → Data}

theorem AlongPrefix.fit_head (h : AlongPrefix P B) :
    Fitted (fun n => (B n).headTable P) ((reference P).headTable P) partialDegrees := by
  have ht := monic_T P
  have h₁ : (P.T*X).natDegree = 13 := by rw [natDegree_mul_X,degree_T];exact ht.ne_zero
  have h₂ : (P.T*(reference P).axis).natDegree = 14 := by
    rw [reference_axis,natDegree_mul_X_pow,degree_T];exact ht.ne_zero
  have h₃ : (P.T*P.H).natDegree = 20 := by rw [ht.natDegree_mul (monic_H P),degree_T,degree_H]
  have h₄ : (P.T*P.T).natDegree = 24 := by rw [ht.natDegree_mul ht,degree_T]
  have hi := h.fit_mid.step (h.top.mul (limit_const X)) h₁ (by decide) (by decide)
  have hj := hi.step (h.top.mul h.axis) h₂ (by decide) (by decide)
  have hk := hj.step (h.top.mul h.octic) h₃ (by decide) (by decide)
  exact hk.step (h.top.mul h.top) h₄ (by decide) (by decide)

theorem collision_eq (P : Prefix) :
    C (-P.h)*(P.H*X^3)-P.T*P.L =
      C P.u*(P.T*X^2)+C P.v*(P.T*X)-P.H*P.H-C P.dropL*P.T-
        C P.drop2*(P.H*X^2)-C P.drop1*(P.H*X) := by
  rw [map_neg]
  unfold Prefix.T
  have he := P.drop_identity
  unfold Prefix.low at he
  linear_combination -P.H * he

theorem collision_mem (P : Prefix) :
    C (-P.h)*(P.H*X^3)-P.T*P.L ∈ ((reference P).headTable P).space := by
  let S := (reference P).headTable P
  have h₀ : P.T ∈ S.space := S.base_le (show P.T ∈ (reference P).v by rw [reference_v];exact T_mem P)
  have h₁ : P.H*X ∈ S.space := S.col_mem (by simp [S,Data.headTable,Data.midTable,Table.push,reference])
  have h₂ : P.H*X^2 ∈ S.space := S.col_mem (by
    simp only [S,Data.headTable,Data.midTable,Table.push,reference_axis]
    simp [reference])
  have h₃ : P.H*P.H ∈ S.space :=
    S.col_mem (by simp [S,Data.headTable,Data.midTable,Table.push,reference])
  have h₄ : P.T*X ∈ S.space := S.col_mem (by simp [S,Data.headTable,Table.push,reference])
  have h₅ : P.T*X^2 ∈ S.space := S.col_mem (by
    simp only [S,Data.headTable,Table.push,reference_axis]
    simp [reference])
  rw [collision_eq]
  exact S.space.sub_mem (S.space.sub_mem (S.space.sub_mem (S.space.sub_mem
    (S.space.add_mem (mul_C_mem _ h₅) (mul_C_mem _ h₄)) h₃) (mul_C_mem _ h₀))
    (mul_C_mem _ h₂)) (mul_C_mem _ h₁)

theorem AlongPrefix.fit_all (h : AlongPrefix P B) (hh : P.h ≠ 0) :
    Fitted (fun n => (B n).allTable P) ((reference P).allTable P) fullDegrees := by
  have hs := h.fit_head.track.pivots
  let z := C (-P.h)*(P.H*X^3)
  have hz : z.natDegree = 11 := by
    rw [show z=C (-P.h)*(P.H*X^3) from rfl,natDegree_C_mul (neg_ne_zero.mpr hh),
      natDegree_mul_X_pow,degree_H]
    exact (monic_H P).ne_zero
  have hn : z ∉ ((reference P).headTable P).space :=
    hs.outside (by intro e;rw [e,natDegree_zero] at hz;contradiction) (by rw [hz];decide)
  refine h.fit_head.push (h.top.mul h.line) ?_ ?_
  · rw [reference_fourth,show (reference P).t = P.T from rfl]
    intro he
    apply hn
    simpa only [sub_add_cancel,z] using
      ((reference P).headTable P).space.add_mem (collision_mem P) he
  rw [reference_fourth,show (reference P).t = P.T from rfl,← augment_eq (collision_mem P)]
  exact hs.extend hz (by decide)

end
end StructureCompetition.PencilSelection
