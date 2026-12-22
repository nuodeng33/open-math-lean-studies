module

public import StructureCompetition.BinaryForms.WaveEval

/-! A complementary sine product at a lower pure frequency has strictly greater Bombieri energy. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {P Q : ℝ[X]}

theorem difference_frequency (hk : 0<k) (hd : k<d) :
    ∃ j, j<d ∧ Even (d-j) ∧ ∀ x : ℝ, cos (j*x)=cos (k*x-(d-k:ℝ)*x) := by
  rcases le_total (2*k) d with h|h
  · refine ⟨d-2*k,by omega,by rw [Nat.even_iff];omega,fun x => ?_⟩
    rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat,←cos_neg (((d:ℝ)-2*k)*x)]
    congr 1
    ring
  refine ⟨2*k-d,by omega,by rw [Nat.even_iff];omega,fun x => ?_⟩
  rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring

theorem sine_product (hk : 0<k) (hd : k<d) (s : ℝ) :
    ∃ H, Form d H ∧ 2^(d-1)/4≤energy d H ∧
      ∀ t, traceForm d H t=sin (k*(t-s))*sin ((d-k:ℝ)*(t-s)) := by
  obtain ⟨j,hj,he,hv⟩ := difference_frequency hk hd
  let a := -(d:ℝ)*s
  refine ⟨_,((padded_form hj.le he s).sub (wave_form d a)).scale (1/2:ℝ),
    difference_lower (by omega : 0<d) a (padded_orthogonal hj he _ _),fun t => ?_⟩
  rw [trace_scale,trace_sub,padded_trace hj.le he,wave_trace,hv,
    show a+d*t=k*(t-s)+(d-k:ℝ)*(t-s) by unfold a;ring,←two_mul_sin_mul_sin]
  ring

theorem cosine_test (x y z : ℝ) :
    (cos x+z*(sin x*sin y))^2≤1+z^2 := by
  have hi := mul_le_mul_of_nonneg_left (sin_sq_le_one y) (sq_nonneg z)
  have he : (cos x+z*(sin x*sin y))^2+(sin x-z*sin y*cos x)^2=
      (cos x^2+sin x^2)*(1+z^2*sin y^2) := by ring
  rw [cos_sq_add_sin_sq] at he
  linarith only [he,hi,sq_nonneg (sin x-z*sin y*cos x)]

theorem low_mode_gain (h : Admissible d k (-1)) (hk : k<d) {s : ℝ}
    (he : regular d k (-1) s=paddedWave d k s) :
    EnergyGain d (regular d k (-1) s) 2 := by
  obtain ⟨Q,hq,hb,ht⟩ := sine_product h.grid_pos hk s
  have hv := (small_grid_energy h hk s).trans_le hb
  have hn : Q≠0 := (energy_zero_iff hq).not.mp ((energy_nonneg _ _).trans_lt hv).ne'
  apply gain_segment (regular_form _ _ _ _) hq hn (l := 1) (by rw [one_mul];exact hv)
  refine Eventually.of_forall (fun t => ?_)
  obtain ⟨x,_,hx⟩ := spectral_contact d (regular d k (-1) s+t • Q)
  rw [←hx,sq_abs,trace_add,trace_scale,ht,he,padded_trace hk.le h.alternating.2,one_mul]
  exact cosine_test _ _ _

end
end StructureCompetition.BinaryForms
