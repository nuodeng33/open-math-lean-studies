module

public import StructureCompetition.BinaryForms.PhaseGap

/-! Up to the dominant index the binomial weights increase on every admissible radius. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k j : ℕ} {s : ℝ} {A : ℕ → ℂ} {P : ℝ[X]}

def tiltWeight (d : ℕ) (s : ℝ) (j : ℕ) := (d.choose j:ℝ)*tiltRadius s^j

theorem tilt_step (hj : j<d) (hs : 0≤s) :
    tiltWeight d s (j+1)*((j+1:ℝ)*(1+s))=tiltWeight d s j*(((d:ℝ)-j)*(1-s)) := by
  have hh := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_succ_right_eq d j)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sub hj.le] at hh
  have he : tiltRadius s*(1+s)=1-s := div_mul_cancel₀ _ (by positivity)
  rw [tiltWeight,tiltWeight,pow_succ]
  linear_combination tiltRadius s^j*(1-s)*hh+
    (d.choose (j+1):ℝ)*tiltRadius s^j*((j:ℝ)+1)*he

theorem tilt_monotone (hd : 0<d) (hk : k≤d) (hs : s∈Ioo (0:ℝ) 1)
    (hu : s≤relativeMode d k) (hj : j≤k) : tiltWeight d s j≤tiltWeight d s k := by
  have hh := relative_scale d k hd (b := relativeMode d k) rfl
  have he := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg d : 0≤(d:ℝ))
  have hp := hs.1
  suffices step : ∀ m, j≤m → m≤k → tiltWeight d s j≤tiltWeight d s m from step _ hj le_rfl
  intro m hm
  induction m,hm using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ m hm ih =>
    intro hl
    apply (ih (by omega)).trans
    apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<(m+1:ℝ)*(1+s))).mp
    rw [tilt_step (by omega : m<d) hp.le]
    apply mul_le_mul_of_nonneg_left
    · have hm' : (m:ℝ)+1≤k := by exact_mod_cast hl
      linarith only [hh,he,hm',hs.2]
    unfold tiltWeight
    have := tilt_positive hs
    positivity

theorem Dominant.tilt_weight (g : Dominant d A k) (ha : FourierData d P A)
    (hd : 0<d) (hb : Balanced d P) (hs : s∈Ioo (0:ℝ) 1)
    (hu : s≤relativeMode d k) (hj : j≤k) :
    ‖A j‖*tiltRadius s^j≤(d+1:ℝ)*tiltRadius s^k := by
  have hk : k≤d := by have := g.half;omega
  have hn := tilt_positive hs
  have hh := mul_le_mul_of_nonneg_left (tilt_monotone hd hk hs hu hj) (relative_positive hb).le
  unfold tiltWeight at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (ha.mode_bound hd hb (hj.trans hk)) (pow_nonneg hn.le j),
    mul_le_mul_of_nonneg_right (g.weight_window ha hd hb).2 (pow_nonneg hn.le k)]

end
end StructureCompetition.BinaryForms
