module

public import StructureCompetition.BinaryForms.LogarithmicLoss

/-! Balance controls every Fourier coefficient by a binomial multiple of the normalized energy. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d j : ℕ} {P : ℝ[X]} {S : Finset ℝ} {w : ℝ → ℝ} {A : ℕ → ℂ}

def relativeEnergy (d : ℕ) (P : ℝ[X]) := energy d P/2^(d-1)

def realAmplitude (d : ℕ) (A : ℕ → ℂ) (j : ℕ) := |amplitudeAt d A j|

def modeFactor (d j : ℕ) : ℝ := if 2*j=d then 2 else 1

def share (d : ℕ) (A : ℕ → ℂ) (j : ℕ) := powerAt d A j/(d.choose j:ℝ)

theorem FourierData.exact_coefficient (h : FourierData d P A) (hs : Support d P S w)
    (hj : j≤d) :
    A j=fourier d S (fun t => w t*traceForm d P t) j := by
  have he (x) := (h.values x).symm.trans
    ((congrArg (fun Q => (traceForm d Q x:ℂ)) hs.repr).trans
      (mixture_expansion d S (fun t => w t*traceForm d P t) x))
  have hg : j∈Finset.range (d+1) := Finset.mem_range.mpr (by omega)
  apply mul_right_cancel₀ (show ((d+1:ℕ):ℂ)≠0 by positivity)
  rw [←trig_extract hg,←trig_extract hg,funext he]

theorem Support.raw_bound (h : Support d P S w) (j : ℕ) :
    ‖rawMode d S (fun t => w t*traceForm d P t) j‖≤energy d P := by
  rw [rawMode,h.mass]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro t ht
  rw [norm_mul,circle_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (h.pos _ ht),show |traceForm d P t|=1 from h.sign _ ht,mul_one]

theorem FourierData.mode_bound (h : FourierData d P A) (hd : 0<d) (hb : Balanced d P)
    (hj : j≤d) : 2*‖A j‖≤relativeEnergy d P*d.choose j := by
  obtain ⟨S,w,hs⟩ := hb
  rw [h.exact_coefficient hs hj,fourier,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),relativeEnergy]
  have he := mul_le_mul_of_nonneg_left (hs.raw_bound j)
    (show 0≤(d.choose j:ℝ)/2^d by positivity)
  apply (mul_le_mul_of_nonneg_left he (show (0:ℝ)≤2 by norm_num)).trans
  rw [show (2:ℝ)^d=2^(d-1)*2 by rw [←pow_succ,Nat.sub_add_cancel hd]]
  exact le_of_eq (by field_simp)

theorem FourierData.mode_normalization (h : FourierData d P A) (j : ℕ) :
    modeFactor d j*realAmplitude d A j=2*‖A j‖ := by
  rw [modeFactor,realAmplitude,amplitudeAt]
  split
  · rename_i he
    rw [←Real.sqrt_sq_eq_abs,←(h.constant_term he).2,Real.sqrt_sq (norm_nonneg _)]
  rw [one_mul,abs_of_nonneg (by positivity)]

theorem FourierData.allowance (h : FourierData d P A) (hd : 0<d) (hb : Balanced d P)
    (hj : j≤d) :
    modeFactor d j*realAmplitude d A j≤relativeEnergy d P*d.choose j :=
  (h.mode_normalization j).trans_le (h.mode_bound hd hb hj)

end
end StructureCompetition.BinaryForms
