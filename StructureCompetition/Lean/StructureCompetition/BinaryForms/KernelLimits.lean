module

public import StructureCompetition.BinaryForms.PoissonAverage

/-! Pass to the two one-sided radial limits only after reducing the estimate to finite sums. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d D M j : ℕ} {H : ℂ[X]} {B : ℂ → ℂ} {r x : ℝ}
variable {ι : Type*} {T : Finset ι} {L s k : ι → ℝ}

theorem SlopeSamples.interior_bound (h : SlopeSamples D B T L s k)
    (hb : RatioBranch d H B) (hr : r∈Ioo (0:ℝ) 1) :
    meshSum D T.card (angleKernel 1 r)*potential B 0 ≤
      ∑ i∈T, potential B (radiusPoint (cis (s i)) r) := by
  have hc (z) : ContinuousAt (fun ρ => angleKernel ρ r z) 1 := by
    have hn := (kernel_positive hr.1 hr.2 z).ne'
    unfold angleKernel
    fun_prop (disch := exact hn)
  have ht : ContinuousAt (fun ρ => meshSum D T.card (angleKernel ρ r)) 1 :=
    tendsto_finsetSum _ (f := fun (j : ℕ) ρ => angleKernel ρ r ((j+1:ℝ)*step (2*D)))
      (a := fun (j : ℕ) => angleKernel 1 r ((j+1:ℝ)*step (2*D))) (fun _ _ => (hc _).tendsto)
  refine le_of_tendsto ((ht.tendsto.mono_left (nhdsWithin_le_nhds
    (s := Iio (1:ℝ)))).mul_const (potential B 0)) ?_
  filter_upwards [Ioo_mem_nhdsLT hr.2] with ρ hρ
  exact h.poisson_average hb hr.1 hρ.1 hρ.2

def slopeKernel (r x : ℝ) := (1+r)*(1+r^2)/((1-r^2)^2+(2*r*cos x)^2)

theorem slope_kernel (hr : r<1) (x : ℝ) :
    angleKernel 1 r x/(1-r)=slopeKernel r x := by
  have hn := (sub_pos.mpr hr).ne'
  rw [angleKernel,slopeKernel,one_pow,one_pow,mul_one,
    show 1-r^4=(1+r)*(1+r^2)*(1-r) by ring,mul_div_right_comm,
    mul_div_cancel_right₀ _ hn]

theorem mesh_angle (hd : 0<D) (hm : M≤D) (hj : j∈Finset.range (M-2)) :
    (j+1:ℝ)*step (2*D)∈Ioo (0:ℝ) (π/2) := by
  rw [Finset.mem_range] at hj
  have hv := step_positive (show 0<2*D by omega)
  refine ⟨by positivity,?_⟩
  rw [←half_turn hd]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast (show j+1<D by omega)) hv

theorem slope_limit (hx : x∈Ioo (0:ℝ) (π/2)) :
    Tendsto (fun r => angleKernel 1 r x/(1-r)) (𝓝[<] 1) (𝓝 (1/cos x^2)) := by
  have hp := cos_pos_of_mem_Ioo (show x∈Ioo (-(π/2)) (π/2) by
    exact ⟨(neg_nonpos.mpr (by positivity)).trans_lt hx.1,hx.2⟩)
  have hc : ContinuousAt (fun r => slopeKernel r x) 1 := by
    unfold slopeKernel
    fun_prop (disch := positivity)
  have he : slopeKernel 1 x=1/cos x^2 := by
    unfold slopeKernel
    field_simp
    ring
  rw [←he]
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  exact eventually_mem_nhdsWithin.mono (fun r hr => (slope_kernel hr x).symm)

theorem SlopeSamples.boundary_bound (h : SlopeSamples D B T L s k)
    (hb : RatioBranch d H B) (hm : T.card≤D) :
    meshSum D T.card (fun x => 1/cos x^2)*potential B 0 ≤ ∑ i∈T, k i := by
  have ht := tendsto_finsetSum (Finset.range (T.card-2))
    (f := fun (j : ℕ) r => angleKernel 1 r ((j+1:ℝ)*step (2*D))/(1-r))
    (a := fun (j : ℕ) => 1/cos ((j+1:ℝ)*step (2*D))^2)
    (fun _ hj => slope_limit (mesh_angle h.positive hm hj))
  have hu := tendsto_finsetSum T
    (f := fun i r => potential B (radiusPoint (cis (s i)) r)/(1-r))
    (a := k) (fun _ hi => h.slope _ hi)
  apply le_of_tendsto_of_tendsto (ht.mul_const (potential B 0)) hu
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with r hr
  rw [←Finset.sum_div,←Finset.sum_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h.interior_bound hb hr) (sub_nonneg.mpr hr.2.le)

end
end StructureCompetition.BinaryForms
