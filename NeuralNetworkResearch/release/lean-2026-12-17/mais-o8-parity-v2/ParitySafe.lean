import ParityTransition

/-! Uniform-limit ratio, force and signs. Continuity concerns each fixed
    branch extension, never the discontinuous selection of a tie mask. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed Plane Finset Real Filter
open scoped Topology
attribute [local irreducible] pattern

def C0 : ℝ := √((1+q₀)/Kval)
def Qlo : ℝ := 1/(256*(827:ℝ)^2)
def Qhi : ℝ := 1-3/(10*12*827)
def roof : ℝ := (1+q₀)/2
def center (w : W) : Phase := (0,0,C0,w)
def vector (r : Phase) := axis r.1 r.2.1 r.2.2.1 r.2.2.2

theorem constants0 : 0 < C0 ∧ qRay C0 = q₀ ∧ 0 < q₀ ∧ q₀ < roof ∧ roof < 1 ∧
    Qlo < q₀ ∧ q₀ < Qhi := by
  have h := constants.1
  have hp : 0 < q₀ := by norm_num [q₀]
  have hb : 0 < (1+q₀)/Kval := by positivity
  refine ⟨sqrt_pos_of_pos hb,?_,hp,?_,?_,q₀_room.1,q₀_room.2.1⟩
  · rw [qRay,C0,Real.sq_sqrt hb.le,mul_div_cancel₀ _ h.ne',add_sub_cancel_left]
  · unfold roof; linarith only [q₀_room.2.2]
  · unfold roof; linarith only [q₀_room.2.2]

@[fun_prop] theorem cont_bend : Continuous bend := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rcases eq_or_ne x 0 with rfl|hne
  · exact (continuousAt_dslope_same.mpr (decay_deriv 0).differentiableAt).neg
  · exact ((continuousAt_dslope_of_ne hne).mpr (decay_deriv x).continuousAt).neg

@[fun_prop] theorem cont_decay : Continuous decay :=
  continuous_iff_continuousAt.mpr (fun x => (decay_deriv x).continuousAt)

@[fun_prop] theorem cont_vector : Continuous vector := by unfold vector axis T ray;fun_prop
@[fun_prop] theorem cont_longitudinal : Continuous longitudinal := by
  unfold longitudinal dot; fun_prop
@[fun_prop] theorem cont_lateral : Continuous lateral := by unfold lateral ray;fun_prop

@[fun_prop] theorem cont_factor (m : Choice) (σ : ℝ) : Continuous (factor m σ) := by
  unfold factor multiplier nonlinear baseSum
  change Continuous fun r : Phase =>
    (∑ i ∈ pattern m, weight eps i * g (vector r) i ^ 2 *
      bend (label i*(σ*r.2.1*g (vector r) i))) - 1 -
       σ*r.1*(∑i∈pattern m, weight eps i * label i * g (T r.2.2.2) i/2)
  unfold g gate T
  fun_prop

@[fun_prop] theorem cont_vfield (m : Choice) (σ : ℝ) : Continuous (vfield m σ) := by
  change Continuous (fun r : Phase => force m σ r.2.1 (vector r))
  unfold force forceTerm g gate
  fun_prop

theorem factor_center (m : Choice) (σ : ℝ) (w : W) : factor m σ (center w) = q₀ :=
  (multiplier_center m σ constants0.1 w).trans constants0.2.1

theorem move_cont (m : Choice) (σ : ℝ) (w : W) : ContinuousAt (move m σ) (center w) := by
  have hn : factor m σ (center w) ≠ 0 := (factor_center m σ w).symm ▸ constants0.2.2.1.ne'
  unfold move
  fun_prop (disch := assumption)

theorem move_first (m : Choice) (w : W) : move m 1 (center w) = center (firstMap m w) := by
  rw [move,factor_center]
  simp only [center,vfield,zero_mul,add_zero,lateral_force,one_smul,firstMap]

theorem move_second (w : W) :
    move Length827Bridge.full (-1) (center w) = center (nextMap w) := by
  rw [move,factor_center]
  simp only [center,vfield,zero_mul,add_zero,lateral_force,neg_one_smul,nextMap,sub_eq_add_neg]

def Safe (m : Choice) (σ : ℝ) (r : Phase) :=
  0 < r.2.2.1 ∧ Qlo < qRay r.2.2.1 ∧ qRay r.2.2.1 < Qhi ∧
  0 < gate (vector r) (probe L) ∧
  (∀ i : Site, H i ≠ 0 → 0 < (H i:ℝ)*g (vector r) i) ∧
  |longitudinal (vfield m σ r)| < 1 ∧ 0 < factor m σ r ∧ factor m σ r < roof

theorem safe_center (m : Choice) (σ : ℝ) (w : W) :
    ∀ᶠ r in 𝓝 (center w), Safe m σ r := by
  have hv : vector (center w) = ray C0 := by simp [vector,center,axis]
  have hc := constants0
  have hq : Continuous fun r : Phase => qRay r.2.2.1 := by unfold qRay;fun_prop
  have ht : ∀ᶠ r in 𝓝 (center w), ∀ i : Site, H i ≠ 0 → 0 < (H i:ℝ)*g (vector r) i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : H i = 0
    · exact Eventually.of_forall fun _ h => (h hi).elim
    have h : 0 < (H i:ℝ)*g (vector (center w)) i := by
      rw [hv,ray_height,mul_left_comm,←sq]
      exact mul_pos (div_pos hc.1 (by norm_num)) (sq_pos_of_ne_zero (by exact_mod_cast hi))
    have c : Continuous (fun r => (H i:ℝ)*g (vector r) i) := by unfold g gate;fun_prop
    exact (c.continuousAt.eventually (lt_mem_nhds h)).mono fun _ hx _ => hx
  have hg : Continuous (fun r => gate (vector r) (probe L)) := by unfold gate;fun_prop
  have hm : Continuous (fun r => |longitudinal (vfield m σ r)|) := by fun_prop
  have hh : |longitudinal (vfield m σ (center w))| < 1 := by
    simp only [center,vfield,orthogonal_force,abs_zero,zero_lt_one]
  have h1 : 0 < gate (vector (center w)) (probe L) := hv.symm ▸ visible_ray hc.1
  have h2 : Qlo < qRay (center w).2.2.1 := hc.2.1.symm ▸ hc.2.2.2.2.2.1
  have h3 : qRay (center w).2.2.1 < Qhi := hc.2.1.symm ▸ hc.2.2.2.2.2.2
  have h4 : 0 < factor m σ (center w) := by rw [factor_center]; exact hc.2.2.1
  have h5 : factor m σ (center w) < roof := by rw [factor_center];exact hc.2.2.2.1
  have hs : 0 < (center w).2.2.1 := hc.1
  have hsc : Continuous (fun r : Phase => r.2.2.1) := by fun_prop
  exact (hsc.continuousAt.eventually (lt_mem_nhds hs)).and
    ((hq.continuousAt.eventually (lt_mem_nhds h2)).and
    ((hq.continuousAt.eventually (gt_mem_nhds h3)).and
    ((hg.continuousAt.eventually (lt_mem_nhds h1)).and (ht.and
    ((hm.continuousAt.eventually (gt_mem_nhds hh)).and
    (((cont_factor m σ).continuousAt.eventually (lt_mem_nhds h4)).and
      ((cont_factor m σ).continuousAt.eventually (gt_mem_nhds h5))))))))

end MAIS.CoinLine.Parity.Original
