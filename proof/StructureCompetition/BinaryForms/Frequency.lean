module

public import StructureCompetition.BinaryForms.Oscillator

/-! Solve the angular oscillator by a first integral based at a variable endpoint. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {s t u : ℝ} {d : ℕ} {P : ℝ[X]} {f : ℝ → ℝ}

theorem oscillator_solution (hf : Differentiable ℝ f) (hg : Differentiable ℝ (deriv f))
    (hu : 0<u) (he : ∀ x, deriv (deriv f) x = -(u^2)*f x)
    (hs : deriv f s=0) (t : ℝ) : f t=f s*cos (u*(t-s)) := by
  let g (x : ℝ) := u*f x*cos (u*(x-t))-deriv f x*sin (u*(x-t))
  have hc (x) : HasDerivAt g 0 x := by
    have h₀ : HasDerivAt (fun z => u*(z-t)) u x := by
      simpa using (((hasDerivAt_id' x).sub_const t).const_mul u)
    have h := (((hf x).hasDerivAt.const_mul u).mul h₀.cos).sub ((hg x).hasDerivAt.mul h₀.sin)
    convert h using 1
    rw [he x]
    ring
  have same := is_const_of_deriv_eq_zero (fun x => (hc x).differentiableAt)
    (fun x => (hc x).deriv) t s
  unfold g at same
  rw [sub_self,mul_zero,cos_zero,sin_zero,hs,zero_mul,mul_zero,sub_zero,sub_zero,
    mul_one,←neg_sub t s,mul_neg,cos_neg,mul_assoc] at same
  exact mul_left_cancel₀ hu.ne' same

theorem LocalMaximum.frequency (hm : LocalMaximum d P) (hn : Nonconstant d P)
    (hd : 3≤d) (hs : Active d P s) :
    ∃ u : ℝ, 0<u ∧ ∀ x, traceForm d P x = traceForm d P s*cos (u*(x-s)) := by
  obtain ⟨u,hu,he⟩ := hm.oscillator hn hd
  have hh : Differentiable ℝ (deriv (traceForm d P)) := by
    rw [←rotor_deriv hm.1]
    exact fun x => (trace_derivative hm.1.rotor x).differentiableAt
  have hv : deriv (traceForm d P) s=0 := by
    rw [←rotor_deriv hm.1]
    exact contact_stationary hm.1 hm.2.1 hs
  exact ⟨u,hu,oscillator_solution (fun x => (trace_derivative hm.1 x).differentiableAt)
    hh hu he hv⟩

theorem angle_separation (hf : ∀ x, f x=f s*cos (u*(x-s)))
    (hu : 0<u) (hs : |f s|=1) {x y : ℝ} (hx : |f x|=1) (hy : |f y|=1)
    (hxy : x<y) : π≤u*(y-x) := by
  rw [hf x,abs_mul,hs,one_mul,abs_cos_eq_one_iff] at hx
  rw [hf y,abs_mul,hs,one_mul,abs_cos_eq_one_iff] at hy
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have h : (i:ℝ)<j := (mul_lt_mul_iff_left₀ pi_pos).mp
    (by rw [hi,hj]; exact mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) hu)
  have h₁ : (i:ℝ)+1≤j := by exact_mod_cast Int.add_one_le_of_lt (by exact_mod_cast h)
  linarith only [hi,hj,mul_le_mul_of_nonneg_right h₁ pi_pos.le]

end
end StructureCompetition.BinaryForms
