module

public import StructureCompetition.BinaryForms.Integrated

/-! The sharp lower bound d−2+2/d for every interior binomially weighted frequency. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d j : ℕ}

def tailCost (d : ℕ) := (d:ℝ)-2+2/d

theorem cost_large (hd : 3≤d) : 1<tailCost d := by
  have hh : (3:ℝ)≤d := by exact_mod_cast hd
  unfold tailCost
  linarith only [hh,show (0:ℝ)<2/d by positivity]

theorem second_binomial (hd : 4≤d) : 2*tailCost d≤(d.choose 2:ℝ) := by
  have hb : (4:ℝ)≤d := by exact_mod_cast hd
  have hc : 2*(d.choose 2:ℝ)=(d:ℝ)*(d-1:ℝ) := by
    have he : 2*d.choose 2=d*(d-1) := by
      have h' := Nat.choose_succ_right_eq d 1
      rw [Nat.choose_one_right] at h'
      linarith only [h']
    have hv := congrArg (fun x : ℕ => (x:ℝ)) he
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega : 1≤d),Nat.cast_one] using hv
  have hp : (2:ℝ)/d≤1/2 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    (by linarith only [hb])
  unfold tailCost
  linarith only [hc,hp,mul_nonneg (sub_nonneg.mpr hb)
    (show (0:ℝ)≤d-1 by linarith only [hb])]

theorem choose_from_two (hi : 2≤j) (hj : j≤d/2) : d.choose 2≤d.choose j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : j=1
    · rw [h]
    exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem mode_weight (hd : 3≤d) (hj : 0<j) (hu : j<d) :
    2*tailCost d≤(d.choose j:ℝ)*(1+(mode d j/d)^2) := by
  by_cases he : j=1 ∨ j=d-1
  · have h : (d.choose j:ℝ)=d := by
      rcases he with rfl|rfl
      · rw [Nat.choose_one_right]
      rw [Nat.choose_symm (by omega : 1≤d),Nat.choose_one_right]
    have hi : mode d j^2=(d-2:ℝ)^2 := by
      rcases he with rfl|rfl
      · simp [mode]
      rw [mode,Nat.cast_sub (show 1≤d by omega),Nat.cast_one]
      ring
    rw [h,div_pow,hi]
    apply le_of_eq
    unfold tailCost
    field_simp
    ring
  have hc : d.choose 2≤d.choose j := by
    rcases le_or_gt j (d/2) with h|h
    · exact choose_from_two (by omega) h
    rw [←Nat.choose_symm hu.le]
    exact choose_from_two (by omega) (by omega)
  exact (second_binomial (by omega : 4≤d)).trans
    ((Nat.cast_le.mpr hc).trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (sq_nonneg _))))

end
end StructureCompetition.BinaryForms
