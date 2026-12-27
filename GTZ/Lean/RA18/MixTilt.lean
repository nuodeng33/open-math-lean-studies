module

public import RA18.MixSaddle
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Changing one coordinate of every direction and renormalizing the resulting lines. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Mixture
open Matrix Finset Decoder Filter Topology
open scoped Classical
variable {n r : ℕ} {V : Frame n r} {w : Fin n → ℝ} {i : Fin n} {F : Table n r}


variable {x : Fin n → ℝ} {s : ℝ}

def step (i : Fin n) (x : Fin n → ℝ) (s : ℝ) :=
  x + (s * x i) • Pi.single i (1:ℝ)

theorem step_at (i : Fin n) (x : Fin n → ℝ) (s : ℝ) :
    step i x s i = (1+s) * x i := by simp [step,add_mul]

theorem step_off {j : Fin n} (hi : j ≠ i) (x : Fin n → ℝ) (s : ℝ) :
    step i x s j = x j := by simp [step,hi]

theorem step_bill (i : Fin n) (w x : Fin n → ℝ) (s : ℝ) :
    bill w (step i x s) = bill w x + (2*s+s^2) * w i * x i ^ 2 := by
  rw [← sub_eq_iff_eq_add',bill,bill,← sum_sub_distrib,sum_eq_single i]
  · rw [step_at]
    ring
  · intro j _ hj
    simp [step_off hj]
  simp

theorem step_sq (i : Fin n) (x : Fin n → ℝ) (s : ℝ) :
    sq (step i x s) = sq x + (2*s+s^2) * x i ^ 2 := by
  simpa only [bill,one_mul,mul_one,sq] using step_bill i (fun _ => 1) x s

theorem step_grows (i : Fin n) (x : Fin n → ℝ) (hs : 0 ≤ s) :
    sq x ≤ sq (step i x s) := by rw [step_sq];exact le_add_of_nonneg_right (by positivity)

theorem tilt_pos (i : Fin n) (hx : x ≠ 0) (hs : 0 ≤ s) : step i x s ≠ 0 :=
  mt (sq_zero_iff _).mpr ((pos_sq hx).trans_le (step_grows i x hs)).ne'

def move (F : Table n r) (i : Fin n) (s : ℝ) (hs : 0 ≤ s) : Table n r where
  f J := step i (F.f J) s
  supp J j hj := by
    by_cases he : j = i
    · subst j
      rw [step_at,F.supp J i hj,mul_zero]
    rw [step_off he,F.supp J j hj]
  nz J := tilt_pos i (F.nz J) hs

theorem move_at (F : Table n r) (i : Fin n) :
    (move F i 0 le_rfl).f = F.f := by ext J j;simp [move,step]

theorem off_le {j : Fin n} (hj : j ≠ i) (hx : x ≠ 0) (hs : 0 ≤ s) :
    mass (step i x s) j ≤ mass x j := by
  rw [mass,mass,step_off hj]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (pos_sq hx) (step_grows _ _ hs)

theorem delta_mass (i : Fin n) (hx : x ≠ 0) (hs : 0 ≤ s) :
    mass (step i x s) i - mass x i =
      ((2*s+s^2) * x i ^ 2 * (sq x - x i ^ 2) / sq x) / sq (step i x s) := by
  rw [mass,mass,step_at]
  have hp := pos_sq hx
  have hp' := pos_sq (tilt_pos i hx hs)
  field_simp
  rw [step_sq]
  ring

theorem on_le (i : Fin n) (hx : x ≠ 0) (hs : 0 ≤ s) :
    mass x i ≤ mass (step i x s) i := by
  have ha : 0 ≤ sq x - x i ^ 2 :=
    sub_nonneg.mpr (single_le_sum (fun j (_ : j ∈ univ) => sq_nonneg (x j)) (mem_univ i))
  rw [← sub_nonneg,delta_mass i hx hs]
  have hpos := pos_sq hx
  have hpos' := pos_sq (tilt_pos i hx hs)
  positivity

end RA18.Weight.Mixture
