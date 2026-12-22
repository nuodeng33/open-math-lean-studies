module

public import StructureCompetition.BinaryForms.ReflectedSum

/-! The ordinary real cosine expansion, with arbitrary phases and an unphased constant term. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open ComplexConjugate

variable {d j : ℕ} {P : ℝ[X]} {A : ℕ → ℂ}

theorem sample_reflect (h : FourierData d P A) (hj : j≤d) (t : ℝ) :
    (A (d-j)*cis (mode d (d-j)*t)).re=(A j*cis (mode d j*t)).re := by
  have he : mode d (d-j)= -mode d j := by rw [mode,mode,Nat.cast_sub hj];ring
  rw [he,neg_mul,h.reflection j hj,←conj_cis,←map_mul,Complex.conj_re]

theorem amplitude_sample (z : ℂ) (x : ℝ) :
    (z*cis x).re=‖z‖*cos (z.arg+x) := by
  have hh : ↑‖z‖*cis z.arg=z := Complex.norm_mul_exp_arg_mul_I z
  conv_lhs => arg 1;lhs;rw [←hh]
  rw [mul_assoc,←cis_add,Complex.re_ofReal_mul,cis_real]

theorem amplitude_modes (hj : j∈Finset.range (d/2+1)) (A : ℕ → ℂ) (t : ℝ) :
    pairedTerm d (fun k => (A k*cis (mode d k*t)).re) j =
      amplitudeAt d A j*cos (phaseAt d A j + mode d j*t) := by
  rw [Finset.mem_range] at hj
  rw [pairedTerm,amplitudeAt,phaseAt]
  by_cases he : 2*j=d
  · have hv : mode d j=0 := by rw [mode,←he];push_cast;ring
    simp only [ite_eq_right (by omega : ¬2*j<d),ite_eq_left he,hv,zero_mul,
      cis_zero,mul_one,add_zero,cos_zero]
  rw [ite_eq_left (by omega : 2*j<d),ite_eq_right he,ite_eq_right he,amplitude_sample,mul_assoc]

theorem FourierData.cosines (h : FourierData d P A) (t : ℝ) :
    traceForm d P t=∑ j∈Finset.range (d/2+1),
      amplitudeAt d A j*cos (phaseAt d A j+mode d j*t) := by
  have he := congrArg Complex.re (h.values t)
  rw [Complex.ofReal_re,trigSum,Complex.re_sum,←paired_sum d _ (fun _ hj => sample_reflect h hj t)] at he
  exact he.trans (Finset.sum_congr rfl (fun _ hj => amplitude_modes hj _ _))

theorem amplitude_nonnegative (A : ℕ → ℂ) (hj : 2*j<d) :
    0≤amplitudeAt d A j := by
  rw [amplitudeAt,ite_eq_right hj.ne]
  positivity

theorem FourierData.top (h : FourierData d P A) (hd : 0<d) :
    amplitudeAt d A 0=topAmplitude d P := by
  rw [amplitudeAt,ite_eq_right (by omega : 2*0≠d),h.amplitude]

end
end StructureCompetition.BinaryForms
