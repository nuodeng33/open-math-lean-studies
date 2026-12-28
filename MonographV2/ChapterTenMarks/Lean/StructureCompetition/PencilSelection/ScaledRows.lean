module

public import StructureCompetition.PencilSelection.ScaledInfinity

/-!
# Restoring every coefficient in the six-coordinate equation

PENCIL-SELECTION.md §2. Work with assigned weights in 24-degree
polynomials, including all three low discrepancy rows and the exact
old residual term.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {r : ℝ}

theorem dilate_sub (r : ℝ) (n : ℕ) (p q : ℝ[X]) :
    dilate r n (p-q) = dilate r n p-dilate r n q := by
  rw [dilate,dilate,dilate,sub_comp,mul_sub]

theorem dilate_four (r : ℝ) (n : ℕ) (p : ℝ[X]) :
    dilate r n (4*p) = 4*dilate r n p := by
  simpa only [Nat.sub_self,pow_zero,one_mul,map_ofNat] using
    (dilate_offset (r := r) (le_refl n) 4 p)

theorem dilate_X (hr : r ≠ 0) : dilate r 1 X = X := by simpa using dilate_pow hr 1

theorem dilate_rows (hr : r ≠ 0) (P : Prefix) (E : Entry) :
    dilate r 24 (P.rows E.rows) = (scaledPrefix r P).rows (scaledEntry r 8 E).rows := by
  have eh : dilate r 16 (P.H^2) = (scaledPrefix r P).H^2 := by
    rw [pow_two,show 16=8+8 from rfl,dilate_mul,scaled_octic hr,pow_two]
  have h₁ := dilate_mul r 8 2 P.H (X^2)
  have h₂ := dilate_mul r 8 1 P.H X
  have h₃ := dilate_mul r 4 2 P.L (X^2)
  have h₄ := dilate_mul r 4 1 P.L X
  rw [scaled_octic hr,dilate_pow hr] at h₁
  rw [scaled_octic hr,dilate_X hr] at h₂
  rw [scaled_quartic hr,dilate_pow hr] at h₃
  rw [scaled_quartic hr,dilate_X hr] at h₄
  simp only [Prefix.rows,Prefix.low,dilate_add]
  rw [dilate_offset (by decide : 16 ≤ 24),eh,dilate_offset (by decide : 8+2 ≤ 24),h₁,
    dilate_offset (by decide : 8+1 ≤ 24),h₂,dilate_offset (by decide : 4+2 ≤ 24),h₃,
    dilate_offset (by decide : 4+1 ≤ 24),h₄,dilate_monomial hr (by decide : 3 ≤ 24)]
  simp only [Entry.rows,scaledEntry,map_mul,map_ofNat,map_pow]
  norm_num
  ring

theorem dilate_twelve_square (hr : r ≠ 0) (P : Prefix) (f : ℝ[X]) :
    dilate r 24 ((P.T+f)^2) = ((scaledPrefix r P).T+dilate r 12 f)^2 := by
  rw [pow_two,show 24=12+12 from rfl,dilate_mul,dilate_add,scaled_twelve hr,pow_two]

end
end StructureCompetition.PencilSelection
