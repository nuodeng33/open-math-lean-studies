module

public import StructureCompetition.SignedGluing.Transport

/-!
# A single perturbation chosen before the individual tests

SIGNED-GLUING.md §§1–2. The shift is chosen from the original
prefix, the tolerance and one fixed sign. It is independent of the
tested points and of all approximating programs.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def shift (P : Prefix) (σ : Bool) (e : ℝ) :=
  choice σ (residue P) e-residue P

def chosen (P : Prefix) (σ : Bool) (e : ℝ) := vary P (shift P σ e)

def costFactor (K : ℝ) := transportFactor K * (4*K^2)

theorem chosen_residue (P : Prefix) (σ : Bool) (e : ℝ) :
    residue (chosen P σ e) = choice σ (residue P) e := by
  rw [chosen,vary_residue,shift,add_sub_cancel]

variable {P Q : Prefix} {σ : Bool} {K e : ℝ}

structure Nearby (K e : ℝ) (P Q : Prefix) : Prop where
  u : |P.u-Q.u| ≤ K*e
  v : |P.v-Q.v| ≤ K*e
  h : |P.h-Q.h| ≤ K*e
  residue : |residue Q-residue P| ≤ K*e

theorem shift_bound (he : 0 ≤ e) (h : Nearby K e P Q) (ha : 0 ≤ orient σ (residue Q)) :
    |shift P σ e| ≤ (2*K+1)*e := by
  unfold shift
  linarith only [h.residue,common_distance (η:=residue P) he ha]

theorem scale_bound (hK : 1 ≤ K) (hn : |residue P| ≤ K) (he : e ≤ 1) :
    √(max |residue P| e) ≤ K := by
  have h₁ := max_le hn (he.trans hK)
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hK,h₁.trans (by nlinarith)⟩

theorem common_transport (hK : 1 ≤ K) (hn : |residue P| ≤ K) (he : 0 < e) (he' : e ≤ 1)
    (h : Nearby K e P Q) (ha : 0 ≤ orient σ (residue Q)) (hh : Q.h ≠ 0) (hi : |Q.h|⁻¹ ≤ K)
    {q : Quad} (hb : RowBound K (sqRows Q q)) :
    |shift P σ e| ≤ (2*K+1)*e ∧
      ∃ w : Quad, RowClose (costFactor K * rate (residue P) e)
        (sqRows (chosen P σ e) w) (sqRows Q q) := by
  have hs := shift_bound he.le h ha
  have hk := zero_le_one.trans hK
  have hf : K ≤ 4*K^2 := by nlinarith only [hK]
  have hg : 3*K+1 ≤ 4*K^2 := by nlinarith only [hK]
  have hM := mul_le_mul_of_nonneg_right hf he.le
  have hL : K*e ≤ 4*K^2*rate (residue P) e := by
    have h₁ := rate_covers _ he.le (scale_bound hK hn he')
    apply (mul_le_mul_of_nonneg_left h₁ hk).trans
    linarith only [mul_nonneg (sq_nonneg K) (rate_nonneg (residue P) he.le)]
  have ht : 4*K^2*rate (residue P) e * √(max |residue P| e) = 4*K^2*e := by
    rw [mul_assoc,rate,div_mul_cancel₀]
    exact (Real.sqrt_pos.mpr (lt_max_of_lt_right he)).ne'
  refine ⟨hs,?_⟩
  rw [costFactor,mul_assoc]
  refine transport_one (chosen_residue _ _ _) ha he hh hi hb
    (h.u.trans hL) (h.v.trans hL) ?_ ?_ ?_ ?_
  · rw [ht]
    exact h.u.trans hM
  · rw [ht]
    exact h.v.trans hM
  · rw [ht,chosen,vary_h,add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add h.h hs).trans (by
      linarith only [mul_le_mul_of_nonneg_right hg he.le]))
  rw [ht,chosen_residue]
  exact (choice_distance he.le ha).trans (by
    linarith only [h.residue,mul_le_mul_of_nonneg_right hg he.le,mul_nonneg hk he.le])

end
end StructureCompetition.SignedGluing
