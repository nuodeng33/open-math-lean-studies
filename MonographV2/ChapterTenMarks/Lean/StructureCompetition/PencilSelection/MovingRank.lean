module

public import StructureCompetition.PencilSelection.MovingCollision

/-!
# Exact eventual ranks for the three spans of products

ONE-DIRECTION-SHARED.md §1. The low table spans the square of the
second space, the middle table spans the square of the third space
and the full table spans the square of the fourth space.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {D : Data} {B : ℕ → Data}

theorem table_low_le (D : Data) (P : Prefix) {R Z : Reg} (h : R ≤ Z) (he : D.e*D.e ≤ Z) :
    (D.lowTable P R).space ≤ Z := by
  have hx : (X^3:ℝ[X]) ∈ D.e*D.e := by
    rw [show (X^3:ℝ[X]) = X^2*X by ring]
    exact mul_mem_mul (D_S _) (D_X _)
  exact augment_le (augment_le (augment_le h (he hx))
    (he (mul_mem_mul (D.fourth_mem P) (D_X D))))
    (he (mul_mem_mul (D.fourth_mem P) D.axis_mem))

theorem Valid.midTable_le (h : Valid D) (P : Prefix) : (D.midTable P).space ≤ D.u*D.u :=
  augment_le (augment_le (augment_le (table_low_le D P h.v_le (square_mono (e_u D)))
    (mul_mem_mul (D_H D) (e_u D (D_X D)))) (mul_mem_mul (D_H D) (e_u D D.axis_mem)))
    (mul_mem_mul (D_H D) (D_H D))

theorem Valid.allTable_le (h : Valid D) (P : Prefix) : (D.allTable P).space ≤ D.v*D.v := by
  have hm := (h.midTable_le P).trans (square_mono (u_v D))
  have h₁ := mul_mem_mul (D_T D) (e_v D (D_X D))
  have h₂ := mul_mem_mul (D_T D) (e_v D D.axis_mem)
  have h₃ := mul_mem_mul (D_T D) (u_v D (D_H D))
  have h₄ := mul_mem_mul (D_T D) (D_T D)
  have h₅ := mul_mem_mul (D_T D) (e_v D (D.fourth_mem P))
  exact augment_le (augment_le (augment_le (augment_le (augment_le hm h₁) h₂) h₃) h₄) h₅

theorem AlongPrefix.low_eq (h : AlongPrefix P B) :
    ∀ᶠ n in atTop, ((B n).lowTable P (B n).u).space = (B n).e*(B n).e := by
  have hs := h.fit_low h.track_u (by decide) (by decide) (by decide)
  exact hs.track.eq (Eventually.of_forall fun _ => drift_square_size _)
    (h.valid.mono fun _ ht => table_low_le _ _ ht.u_le le_rfl)

theorem AlongPrefix.mid_eq (h : AlongPrefix P B) :
    ∀ᶠ n in atTop, ((B n).midTable P).space = (B n).u*(B n).u :=
  h.fit_mid.track.eq (h.valid.mono fun _ hv => hv.u_size)
    (h.valid.mono fun _ hv => hv.midTable_le _)

theorem AlongPrefix.all_eq (h : AlongPrefix P B) (hh : P.h ≠ 0) :
    ∀ᶠ n in atTop, ((B n).allTable P).space = (B n).v*(B n).v :=
  (h.fit_all hh).track.eq (h.valid.mono fun _ hv => hv.v_size)
    (h.valid.mono fun _ hv => hv.allTable_le _)

theorem AlongPrefix.square (h : AlongPrefix P B) (hh : P.h ≠ 0) :
    Tracked (fun n => (B n).v*(B n).v) (P.V*P.V) fullDegrees := by
  apply (h.fit_all hh).track.congr (h.all_eq hh)
  exact ((h.fit_all hh).track.size.eq (reference_valid P).v_size
    ((reference_valid P).allTable_le P)).trans (by rw [reference_v])

end
end StructureCompetition.PencilSelection
