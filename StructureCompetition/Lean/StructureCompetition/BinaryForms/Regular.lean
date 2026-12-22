module

public import StructureCompetition.BinaryForms.Sieve

/-! Normalized sums of signed powers. The spectral bound and its equality condition follow from positive Fourier coefficients. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k j : ℕ} {e s t : ℝ}

def modeMass (d k : ℕ) (e : ℝ) := ∑ j∈modes d k e, (d.choose j:ℝ)

def criticalValue (d k : ℕ) (e : ℝ) := modeMass d k e/2^d

def regular (d k : ℕ) (e s : ℝ) := ((k:ℝ)*criticalValue d k e)⁻¹ • packet d k e s

theorem regular_form (d k : ℕ) (e s : ℝ) : Form d (regular d k e s) := (packet_form _ _ _ _).scale _

theorem mode_positive (hj : j∈modes d k e) : 0<(d.choose j:ℝ) := by
  exact_mod_cast Nat.choose_pos (mem_modes.mp hj).1

theorem Admissible.mass_pos (h : Admissible d k e) : 0<modeMass d k e :=
  Finset.sum_pos (fun _ hj => mode_positive hj) h.nonempty

theorem Admissible.value_pos (h : Admissible d k e) : 0<criticalValue d k e :=
  div_pos h.mass_pos (by positivity)

theorem regular_value (h : Admissible d k e) (s t : ℝ) :
    modeMass d k e*traceForm d (regular d k e s) t =
      ∑ j∈modes d k e, (d.choose j:ℝ)*cos (mode d j*(t-s)) := by
  rw [regular,trace_scale,criticalValue]
  have hp := h.mass_pos
  have hv := h.grid_pos
  calc
    _ = 2^d*traceForm d (packet d k e s) t/k := by field_simp
    _ = _ := by rw [packet_expansion h,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hv.ne')]

theorem regular_feasible (h : Admissible d k e) (s : ℝ) : Feasible d (regular d k e s) := by
  refine (spectral_le_iff _ _ _).mpr (fun t => (mul_le_mul_iff_right₀ h.mass_pos).mp ?_)
  rw [mul_one,←abs_of_pos h.mass_pos,←abs_mul,regular_value h,abs_of_pos h.mass_pos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j hj => ?_))
  rw [abs_mul,abs_of_pos (mode_positive hj)]
  exact mul_le_of_le_one_right (mode_positive hj).le (abs_cos_le_one _)

theorem mode_node (hj : j∈modes d k e) (i : ℕ) (s : ℝ) :
    cos (mode d j*(node k s i-s))=e^i := by
  rw [node,add_sub_cancel_left,mul_left_comm,←cis_real,cis_mul,
    (mem_modes.mp hj).2,←Complex.ofReal_pow,Complex.ofReal_re]

theorem regular_node (h : Admissible d k e) (s : ℝ) (i : ℕ) :
    traceForm d (regular d k e s) (node k s i)=e^i := by
  apply mul_left_cancel₀ h.mass_pos.ne'
  rw [regular_value h,modeMass,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j hj => by rw [mode_node hj])

theorem regular_spectral (h : Admissible d k e) (s : ℝ) : spectral d (regular d k e s)=1 := by
  have he := trace_le d (regular d k e s) (node k s 0)
  rw [regular_node h,pow_zero,abs_one] at he
  exact le_antisymm (regular_feasible h s) he

theorem active_modes (h : Admissible d k e) (ha : Active d (regular d k e s) t)
    (hj : j∈modes d k e) :
    cos (mode d j*(t-s))=traceForm d (regular d k e s) t := by
  let a := traceForm d (regular d k e s) t
  let w := fun i => (d.choose i:ℝ) * (1-a*cos (mode d i*(t-s)))
  have hg (i) (hi : i∈modes d k e) : 0≤w i := by
    apply mul_nonneg (mode_positive hi).le
    apply sub_nonneg.mpr
    refine (le_abs_self _).trans ?_
    rw [abs_mul,show |a|=1 from ha,one_mul]
    exact abs_cos_le_one _
  have hz : ∑ i∈modes d k e, w i=0 := by
    have he : ∀ i, w i=(d.choose i:ℝ)-a*((d.choose i:ℝ)*cos (mode d i*(t-s))) :=
      fun i => by unfold w;ring
    simp only [he,Finset.sum_sub_distrib,←Finset.mul_sum,←regular_value h]
    change modeMass d k e-a*(modeMass d k e*a)=0
    linarith only [congrArg (fun z => modeMass d k e*z) (show a^2=1 from ha.square)]
  have he := (Finset.sum_eq_zero_iff_of_nonneg hg).mp hz j hj
  have hp := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mode_positive hj).ne')
  change _=a
  apply mul_left_cancel₀ (show a≠0 from ha.ne)
  rw [←sq,show a^2=1 from ha.square]
  exact hp.symm

end
end StructureCompetition.BinaryForms
