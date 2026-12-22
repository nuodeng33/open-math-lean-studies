module

public import StructureCompetition.BinaryForms.CriticalProduct

/-! A sine of integer frequency factors over its m projective roots with exact absolute multiplier 2^(m−1). -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {m : ℕ}

theorem sine_trace (m : ℕ) (t : ℝ) :
    traceForm m (wave m (-(π/2))) t=sin (m*t) := by
  rw [wave_trace,add_comm,←sub_eq_add_neg,cos_sub_pi_div_two]

theorem sine_imaginary (hm : 0<m) :
    ‖Polynomial.aeval Complex.I (wave m (-(π/2)))‖=2^(m-1) := by
  let z := Polynomial.aeval Complex.I (wave m (-(π/2)))
  have hz : z.re=0 := by
    have he := wave_pair hm 0 (-(π/2))
    rw [zero_sub,neg_neg,cos_pi_div_two,zero_mul,wave_eval (wave_form _ _),cis_zero,one_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  have hi : z.im=2^(m-1) := by
    have he := wave_energy hm (-(π/2))
    have hh : cis (-(π/2))= -Complex.I := by
      rw [cis_cartesian,sin_neg,sin_pi_div_two,cos_neg,cos_pi_div_two];norm_num
    rw [energy,wave_eval (wave_form _ _),hh] at he
    simpa only [Complex.neg_re,neg_mul,Complex.I_mul_re,neg_neg] using he
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,hz,hi]
  ring

theorem sine_split (hm : 0<m) :
    ∃ c : ℝ, |c|=2^(m-1) ∧ ∀ t, sin (m*t)=c*kernelFactor (sites m 0) t := by
  have hz (x) (hx : x∈sites m 0) : traceForm m (wave m (-(π/2))) x=0 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    rw [sine_trace,node,zero_add,mul_left_comm,turns hm,sin_nat_mul_pi]
  have loc (x) (hx : x∈sites m 0) : x∈Ioc (0-step m) (0-step m+π) := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact node_location (Finset.mem_range.mp hj) _
  obtain ⟨c,hc⟩ := exact_split (wave_form m (-(π/2))) (sites_card hm _) loc hz
  have he := sine_imaginary hm
  rw [hc,map_smul,norm_smul,Real.norm_eq_abs,imaginary_vanishing,mul_one] at he
  exact ⟨c,he,fun t => by rw [kernelFactor,sites_card hm,←sine_trace,hc,trace_scale]⟩

theorem sine_progression (hm : 0<m) (u : ℝ) :
    (∏ j∈Finset.range m, 2*|sin (u+j*step m)|)=2*|sin (m*u)| := by
  obtain ⟨c,hc,h⟩ := sine_split hm
  have hh := congrArg abs (h (-u))
  rw [mul_neg,sin_neg,abs_neg,abs_mul,hc,kernel_value,sites,
    Finset.prod_image (node_strict hm 0).injective.injOn,Finset.abs_prod] at hh
  rw [hh,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,←mul_assoc,←pow_succ',
    Nat.sub_add_cancel hm]
  congr 1
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [node,zero_add,show -u-j*step m= -(u+j*step m) by ring,sin_neg,abs_neg]

end
end StructureCompetition.BinaryForms
