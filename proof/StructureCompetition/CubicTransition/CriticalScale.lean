module

public import StructureCompetition.CubicTransition.Coverage
public import StructureCompetition.CubicTransition.Allocation
public import StructureCompetition.CubicTransition.FixedLaw
public import StructureCompetition.CubicTransition.PathValue

/-! Exact mass rescaling and the first-order model at the critical fold. -/
@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing CubicMenus

variable {d k φ : ℕ → ℕ} {n u v N : ℕ} {s : Role}
variable {t α c a b x y z X G U V S K m w : ℝ}

noncomputable def increment (t K z : ℝ) : ℝ :=
  K * ((1+z/K)^t-1)

lemma increment_lower (ht : 1 ≤ t) (hK : 0 < K) (hz : 0 ≤ 1+z/K) :
    t*z ≤ increment t K z := by
  have h := one_add_mul_self_le_rpow_one_add (show -1 ≤ z/K by linarith) ht
  calc
    t*z = K*(t*(z/K)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hK.le

lemma increment_upper (ht : 1 ≤ t) (hK : 0 < K) (hz : 0 < 1+z/K) :
    increment t K z ≤ t*z*(1+z/K)^(t-1) := by
  have h := power_tangent ht zero_le_one hz
  rw [Real.one_rpow] at h
  have h' : (1+z/K)^t-1 ≤ t*(z/K)*((1+z/K)^t / (1+z/K)) := by
    rw [← mul_div_assoc,le_div_iff₀ hz]
    linarith only [h]
  rw [increment,Real.rpow_sub_one hz.ne']
  refine (mul_le_mul_of_nonneg_left h' hK.le).trans_eq ?_
  ring_nf
  field_simp

/-- Two tangent inequalities suffice even if the increments alternate in sign or vanish. -/
theorem increment_tendsto (ht : 1 ≤ t) {B Z : ℕ → ℝ}
    (hB : Tendsto B atTop atTop) (hZ : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun i => increment t (B i) (Z i)) atTop (𝓝 (t*z)) := by
  have hw : Tendsto (fun i => 1+Z i/B i) atTop (𝓝 1) := by
    simpa only [add_zero] using (hZ.div_atTop hB).const_add 1
  have he := (hB.eventually_gt_atTop 0).and (hw.eventually_const_lt zero_lt_one)
  have hh := (hZ.const_mul t).mul (hw.rpow_const (Or.inl one_ne_zero) (p := t-1))
  rw [Real.one_rpow,mul_one] at hh
  exact (hZ.const_mul t).squeeze' hh
    (he.mono fun _ h => increment_lower ht h.1 h.2.le)
    (he.mono fun _ h => increment_upper ht h.1 h.2)

noncomputable def criticalShift (t α c U : ℝ) : ℝ :=
  α + c^(1/t) * U^(-(1/t))

noncomputable def criticalTerm (t α c K U : ℝ) : ℝ :=
  (1 + criticalShift t α c U / K)^t

lemma criticalTerm_eq (ht : 1 ≤ t) (hK : 0 < K) (hc : 0 ≤ c) (hU : 0 < U) (α : ℝ) :
    fixedTerm t (1+α/K) (c/K^t) U = criticalTerm t α c K U := by
  have ht' : 0 < t := by linarith
  rw [fixedTerm,criticalTerm,criticalShift,Real.div_rpow (by positivity) hU.le,
    Real.div_rpow hc (by positivity),one_div, Real.rpow_rpow_inv hK.le ht'.ne',
    Real.rpow_neg hU.le]
  congr 1
  ring

lemma criticalTerm_at_w (ht : 1 ≤ t) (hK : 0 < K) (hw : 0 < w) (hU : 0 < U) (α : ℝ) :
    fixedTerm t (1+α/K) (K*w^t) U = criticalTerm t α (K^(t+1)*w^t) K U := by
  rw [← criticalTerm_eq ht hK (by positivity) hU,Real.rpow_add_one hK.ne']
  have hh : 0 < K^t := by positivity
  rw [mul_assoc,mul_div_cancel_left₀ _ hh.ne']

lemma critical_height_eq (t α : ℝ) (n j : ℕ) :
    criticalHeight t α n j = fixedHeight t (1+α/(j:ℝ)) n := by
  rw [criticalHeight,fixedHeight,mul_comm]

lemma critical_factor (d k : ℕ → ℕ) (t α : ℝ) (N : ℕ) (s : Role) (x y : ℝ) (hk : 0 < k N) :
    (criticalProblem d k t α).cost N s x y =
      (k N:ℝ)^t * (fixedProblem d k t (1+α/k N)).cost N s x y := by
  have h : 0 < (k N:ℝ) := by positivity
  simp only [criticalProblem,fixedProblem,edgeProblem,critical_height_eq,Real.rpow_add_one h.ne',
    mul_assoc]

/-- An edge is determined by the grid and the budget. Keep this
conversion independent of the two possibly complicated cost functions. -/
lemma edge_change {b b' z z' : ℕ → ℝ}
    (h : (edgeProblem d k b z t).Edge N s x y) :
    (edgeProblem d k b' z' t).Edge N s x y := by
  obtain ⟨M,hm,i,hi,hr,hx,hy⟩ := h
  exact ⟨M,⟨hm.1,hm.2.1,hm.2.2⟩,i,hi,hr,hx,hy⟩

lemma critical_edge_fixed (h : (criticalProblem d k t α).Edge N s x y) :
    (fixedProblem d k t (1+α/(k N:ℝ))).Edge N s x y :=
  edge_change h

lemma critical_pair_bound (ht : 1 ≤ t) (hζ : 0 ≤ 1 + α/(k N:ℝ)) (hd : 0 < d N)
    (hk : 0 < k N) (he : (criticalProblem d k t α).Edge N s x y) (hxy : x < y)
    (hc : 0 < c) (hu : 0 < u) (hv : 0 < v)
    (hU : (k N:ℝ)/d N * u = U) (hV : (k N:ℝ)/d N * v = V)
    (hs : U+V ≤ (k N:ℝ) * (y-x))
    (hm : (x+U/k N) * criticalTerm t α c (k N) U +
      (1-y+V/k N) * criticalTerm t α c (k N) V ≤ 1) :
    c ≤ (criticalProblem d k t α).cost N s x y := by
  have hK : 0 < (k N:ℝ) := by positivity
  have hu' : 0 < U := by rw [← hU]; positivity
  have hv' : 0 < V := by rw [← hV]; positivity
  rw [critical_factor _ _ _ _ _ _ _ _ hk,← div_le_iff₀' (by positivity : 0 < (k N:ℝ)^t)]
  apply fixed_pair_bound ht hζ hd hk (critical_edge_fixed he) hxy (by positivity) hu hv hU hV hs
  rwa [criticalTerm_eq ht hK hc.le hu',criticalTerm_eq ht hK hc.le hv']

end StructureCompetition.CubicTransition
