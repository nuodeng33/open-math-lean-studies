module

public import StructureCompetition.BinaryForms.TangentMesh

/-! Arbitrarily fine subdivisions give the full complementary tangent factor, with no regularity assumed at edge endpoints. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d m n : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ} {A : ℕ → ℂ}
variable {B : ℂ → ℂ}

theorem CriticalFrame.tangent_sample (h : CriticalFrame d P b S) (ha : FourierData d P A)
    (hb : ClosedRatio d (diskPolynomial d A) B) (hn : 0<n) :
    let m := (fullArcs d P b S).card
    tan (((m*n-2:ℕ):ℝ)*step (2*(d*n))) * potential B 0 ≤
      step (2*d)*(d-(m:ℝ)) := by
  let U := fullArcs d P b S
  let T := U ×ˢ Finset.range n
  obtain ⟨L,s,k,hg,hk⟩ := h.grid_samples ha hb hn
  have hc : T.card=U.card*n := by rw [show T=_ from rfl,Finset.card_product,Finset.card_range]
  have hd := hb.data.positive
  have hm : T.card≤d*n := hc.trans_le (Nat.mul_le_mul_right _ h.missing.1)
  have hv := (hg.boundary_bound hb.toRatioBranch hm).trans hk
  have ht := mul_le_mul_of_nonneg_right (tangent_mesh hg.positive hm) hb.nonneg_center
  rw [mul_assoc] at ht
  have hp := ht.trans (mul_le_mul_of_nonneg_left hv
    (step_positive (show 0<2*(d*n) by positivity)).le)
  rw [hc] at hp
  apply hp.trans
  rw [←mul_assoc, mul_right_comm]
  have he : step (2*(d*n))*n=step (2*d) := by
    unfold step
    push_cast
    field_simp
  rw [he]

theorem mesh_tangent_limit (hd : 0<d) (hm : 0<m) (hl : m<d) :
    Tendsto (fun n : ℕ => tan (((m*n-2:ℕ):ℝ)*step (2*(d*n)))) atTop
      (𝓝 (tan (m*step (2*d)))) := by
  have hs := step_positive (show 0<2*d by omega)
  have hp := (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hl) hs).trans_eq (half_turn hd)
  apply (continuousAt_tan.mpr (cos_positive (by positivity) hp).ne').tendsto.comp
  have ht : Tendsto (fun n : ℕ => (2:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hv := ((tendsto_const_nhds (x := (m:ℝ))).sub ht).mul_const (step (2*d))
  rw [sub_zero] at hv
  apply hv.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hh : 2≤m*n := hn.trans (Nat.le_mul_of_pos_left _ hm)
  unfold step
  rw [Nat.cast_sub hh]
  push_cast
  field_simp

theorem CriticalFrame.tangent_total (h : CriticalFrame d P b S) (ha : FourierData d P A)
    (hb : ClosedRatio d (diskPolynomial d A) B)
    (hm : 0<(fullArcs d P b S).card) (hl : (fullArcs d P b S).card<d) :
    let m := (fullArcs d P b S).card
    tan (m*step (2*d)) * potential B 0 ≤ step (2*d)*(d-(m:ℝ)) :=
  le_of_tendsto ((mesh_tangent_limit hb.data.positive hm hl).mul_const _)
    ((eventually_gt_atTop 0).mono (fun _ hn => h.tangent_sample ha hb hn))

end
end StructureCompetition.BinaryForms
