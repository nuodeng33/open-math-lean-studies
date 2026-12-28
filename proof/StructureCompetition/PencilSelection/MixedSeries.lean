module

public import StructureCompetition.PencilSelection.MixedShape

/-!
# Eliminate the sixteen from the two mixed identities

PAIR-OBSTRUCTION.md §3. Multiply across before inverting the
monic lower output. The omitted error is an exact multiple of the
twelfth power of the formal variable after reflecting the product.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {F G H S Q L : ℝ[X]} {γ b : ℝ}

theorem head_scalar (k : ℕ) (c : ℝ) :
    headSeries k (C c) = PowerSeries.C c * PowerSeries.X^k := by
  rw [headSeries,reflect_C,Polynomial.coe_mul,Polynomial.coe_C,
    Polynomial.coe_pow,Polynomial.coe_X]

def mixedMultiplier (L : ℝ[X]) (γ b : ℝ) : ℝ[X] := C γ*L+C b

theorem multiplier_cap (hl : MonicBlock 1 L) (γ b : ℝ) :
    (mixedMultiplier L γ b).natDegree ≤ 4 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hl.degree.le)
    (by simp))

theorem MixedShape.cancel (h : MixedShape F G H S Q L γ b) :
    ((F-G*L)*Q-G*mixedMultiplier L γ b).natDegree ≤ 16 := by
  have hx := natDegree_mul_le.trans (Nat.add_le_add (aligned_bound 3 0 _ h.high) h.lower.degree.le)
  have hy := natDegree_mul_le.trans (Nat.add_le_add (aligned_bound 3 0 _ h.low)
    (multiplier_cap h.upper γ b))
  have he := (natDegree_sub_le _ _).trans (max_le hx hy)
  convert he using 2
  unfold mixedMultiplier
  ring

def mixedSeries (F G L : ℝ[X]) := headQuot F G-headSeries 4 L

theorem MixedShape.series (h : MixedShape F G H S Q L γ b) (hs : StandardPair F G) :
    ∃ Z : HeadSeries, mixedSeries F G L * headSeries 4 Q =
      PowerSeries.X^4 * (PowerSeries.C γ * headSeries 4 L) +
      PowerSeries.C b * PowerSeries.X^8 + PowerSeries.X^12*Z := by
  let R := mixedMultiplier L γ b
  let T := (F-G*L)*Q-G*R
  have hd : (F-G*L).natDegree ≤ 24 :=
    (natDegree_sub_le _ _).trans (max_le hs.deg1.le
      (natDegree_mul_le.trans (Nat.add_le_add hs.deg2.le h.upper.degree.le)))
  have he : headSeries 28 T = PowerSeries.X^12*headSeries 16 T := head_raise h.cancel 12
  have hl : headSeries 24 (G*L) = headSeries 20 G * headSeries 4 L :=
    head_mul hs.deg2.le h.upper.degree.le
  have hr : headSeries 8 R = PowerSeries.X^4*headSeries 4 R :=
    head_raise (multiplier_cap h.upper γ b) 4
  have hv : headSeries 8 R =
      PowerSeries.X^4 * (PowerSeries.C γ * headSeries 4 L) + PowerSeries.C b * PowerSeries.X^8 := by
    rw [hr,show R = C γ*L+C b from rfl,head_add,head_scale,head_scalar]
    ring
  have h₁ : headSeries 28 ((F-G*L)*Q) = headSeries 24 (F-G*L) * headSeries 4 Q :=
    head_mul hd h.lower.degree.le
  have h₂ : headSeries 28 (G*R) = headSeries 20 G * headSeries 8 R :=
    head_mul hs.deg2.le ((multiplier_cap h.upper γ b).trans (by decide : 4 ≤ 8))
  have hx : headSeries 28 T =
      headSeries 20 G * (mixedSeries F G L * headSeries 4 Q - headSeries 8 R) := by
    rw [show T = (F-G*L)*Q-G*R from rfl,head_sub,h₁,h₂,head_sub,hl,← hs.cancel,mixedSeries]
    ring
  refine ⟨(headSeries 20 G)⁻¹ * headSeries 16 T,?_⟩
  rw [← hv,add_comm,mul_left_comm (PowerSeries.X^12) ((headSeries 20 G)⁻¹),← he,hx,← mul_assoc,
    PowerSeries.inv_mul_cancel _ ((head_constant hs.topG).trans_ne one_ne_zero),
    one_mul,sub_add_cancel]

end
end StructureCompetition.PencilSelection
