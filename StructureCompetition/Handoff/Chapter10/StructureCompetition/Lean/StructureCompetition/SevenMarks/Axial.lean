module

public import StructureCompetition.SevenMarks.Identity

/-!
# The identity case with both middle entries zero

SEVEN-MARK-BOUND-CHECK.md §2. On the open set p > 0, a real
marking exists exactly when −e/h is nonnegative. At strict positivity
both square roots are real and analytic.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def axial (s : Axes) (r : Six) := -r 5 / s.2.2

variable {s : Axes} {r : Six}

theorem axial_rows (h : s.2.2 ≠ 0) (hp : 0 < r 0) (ha : r 1 = 0) (hb : r 2 = 0)
    (hf : Ra s r = 0) (hg : Rb s r = 0) :
    r 3 = -s.1*axial s r ∧ r 4 = -s.2.1*axial s r ∧ r 5 = -s.2.2*axial s r := by
  have hd : D s r = r 0*axial s r := by
    rw [D,ha,axial]
    field_simp
    ring
  have h₁ : left s r = 0 := by simpa [Ra,ha] using hf
  have h₂ : right s r = 0 := by simpa [Rb,hb] using hg
  rw [left,hd] at h₁
  rw [right,hd] at h₂
  refine ⟨mul_left_cancel₀ hp.ne' ?_,mul_left_cancel₀ hp.ne' ?_,?_⟩
  · linarith only [h₁]
  · linarith only [h₂]
  rw [axial]
  field_simp

theorem axial_square (h : s.2.2 ≠ 0) (hp : 0 < r 0) (ha : r 1 = 0) (hb : r 2 = 0)
    (hf : Ra s r = 0) (hg : Rb s r = 0) (hq : 0 ≤ axial s r) :
    r = Q s ⟨√(r 0),√(axial s r),0,0⟩ := by
  obtain ⟨hx,hy,hz⟩ := axial_rows h hp ha hb hf hg
  rw [six_Q]
  funext i
  fin_cases i <;> simp [Real.sq_sqrt hp.le,Real.sq_sqrt hq,ha,hb,hx,hy,hz]

theorem axial_needed (h : s.2.2 ≠ 0) (hp : 0 < r 0) (ha : r 1 = 0) (hb : r 2 = 0)
    {z : Quad} (hz : r = Q s z) : axial s r = z.b^2 ∧ z.c = 0 ∧ z.d = 0 := by
  rw [hz,six_Q] at hp ha hb ⊢
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at hp ha hb
  have ht : 2*z.a ≠ 0 :=
    mul_ne_zero (by norm_num) (fun he => by rw [he] at hp;norm_num at hp)
  have hc := (mul_eq_zero.mp ha).resolve_left ht
  have hd := (mul_eq_zero.mp hb).resolve_left ht
  refine ⟨?_,hc,hd⟩
  simp [axial,hc]
  field_simp

end
end StructureCompetition.SevenMarks
