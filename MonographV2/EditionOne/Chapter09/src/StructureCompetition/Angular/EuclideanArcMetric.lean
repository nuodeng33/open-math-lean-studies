module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Euclidean metric calculation for the closed direction arc in ANGULAR §3.
The angle of the midpoint of the omitted arc is zero (up to rotation).
No sextic, component identification or optimizer hypothesis is used. -/
@[expose] public section
open Real
namespace StructureCompetition.Angular.EuclideanArcMetric

/-- Same unit-circle parametrization as `Angular.ray`, without importing the
full presentation/topology development. -/
noncomputable abbrev unitDir (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

theorem dist_sq (θ β r : ℝ) :
    dist (unitDir θ) (r • unitDir β) ^ 2 = 1 + r^2 - 2*r*cos (θ-β) := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    unitDir, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_sub]
  nlinarith only [Real.sin_sq_add_cos_sq θ,
    congrArg (· * r^2) (Real.sin_sq_add_cos_sq β)]

/-- Cosine of any direction outside the omitted open arc is bounded above
by its common boundary value. -/
theorem cos_le_on_arc {δ β : ℝ} (hδ : 0 ≤ δ) (hβ : δ ≤ β)
    (hβ' : β ≤ 2*π-δ) : cos β ≤ cos δ := by
  by_cases h : β ≤ π
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hδ h hβ
  · have hh := Real.cos_le_cos_of_nonneg_of_le_pi (x := δ) (y := 2*π-β) hδ
        (by linarith) (by linarith)
    simpa [Real.cos_sub] using hh

/-- Nearest point on a bounding ray when the angle gap is at most π/2. -/
theorem nearest_ray {θ β : ℝ} (h : |θ-β| ≤ π/2) :
    0 ≤ cos (θ-β) ∧ dist (unitDir θ) (cos (θ-β) • unitDir β) = |sin (θ-β)| := by
  have hcos := Real.cos_nonneg_of_mem_Icc (show θ-β ∈ Set.Icc (-(π/2)) (π/2) from abs_le.mp h)
  refine ⟨hcos, ?_⟩
  have hs := dist_sq θ β (cos (θ-β))
  have ha := sq_abs (sin (θ-β))
  nlinarith only [hs, Real.sin_sq_add_cos_sq (θ-β), ha,
    dist_nonneg (x:=unitDir θ) (y:=cos (θ-β) • unitDir β), abs_nonneg (sin (θ-β))]


/-- The cone over a closed angle interval, literally the coordinates of
the original chapter's `Angular.arcCone`. -/
def closedArc (a b : ℝ) : Set ℂ :=
  {z | ∃ θ ∈ Set.Icc a b, ∃ r : ℝ, 0 ≤ r ∧ z = r • unitDir θ}

theorem unit_turn (m : ℝ) {z : ℂ} (hz : ‖z‖=1) :
    ∃ θ ∈ Set.Icc m (m+2*π), unitDir θ = z := by
  have hp : 0 < 2*π := by linarith [Real.pi_pos]
  refine ⟨toIcoMod hp m z.arg, Set.Ico_subset_Icc_self (toIcoMod_mem_Ico hp m z.arg), ?_⟩
  rw [toIcoMod, unitDir, Complex.ofReal_sub, Complex.ofReal_zsmul,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_mul_I_periodic.sub_zsmul_eq]
  simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

theorem arc_zero {a b : ℝ} (hab : a ≤ b) : (0:ℂ) ∈ closedArc a b :=
  ⟨a, ⟨le_rfl,hab⟩,0,le_rfl,(zero_smul ℝ _).symm⟩

theorem nearest_boundary {θ β δ : ℝ} (hδ : δ ≤ π/2) (hθ : |θ-β| ≤ δ) :
    ∃ r : ℝ, 0 ≤ r ∧ dist (unitDir θ) (r • unitDir β) ≤ sin δ := by
  obtain ⟨hr, he⟩ := nearest_ray (hθ.trans hδ)
  refine ⟨_,hr,he.le.trans ?_⟩
  by_cases h : 0 ≤ θ-β
  · rw [abs_of_nonneg h] at hθ
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos]))]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hδ hθ
  · rw [abs_of_neg (lt_of_not_ge h)] at hθ
    have hn : 0 ≤ -(θ-β) := by linarith
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hn (by linarith [Real.pi_pos])
    rw [← abs_neg, ← Real.sin_neg, abs_of_nonneg hs]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hδ hθ

theorem upper_long {m δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ π/2) {z : ℂ} (hz : ‖z‖=1) :
    Metric.infDist z (closedArc (m+δ) (m+2*π-δ)) ≤ sin δ := by
  obtain ⟨θ,⟨hθ,hθ'⟩,rfl⟩ := unit_turn m hz
  have hle : m+δ ≤ m+2*π-δ := by linarith [Real.pi_pos]
  by_cases hl : θ < m+δ
  · obtain ⟨r,hr,h⟩ := nearest_boundary (θ:=θ) (β:=m+δ) h₁ (abs_le.mpr ⟨by linarith,by linarith⟩)
    exact (Metric.infDist_le_dist_of_mem (s:=closedArc _ _) ⟨_,⟨le_rfl,hle⟩,r,hr,rfl⟩).trans h
  by_cases hu : m+2*π-δ < θ
  · obtain ⟨r,hr,h⟩ := nearest_boundary (θ:=θ) (β:=m+2*π-δ) h₁ (abs_le.mpr ⟨by linarith,by linarith⟩)
    exact (Metric.infDist_le_dist_of_mem (s:=closedArc _ _) ⟨_,⟨hle,le_rfl⟩,r,hr,rfl⟩).trans h
  have mem : unitDir θ ∈ closedArc (m+δ) (m+2*π-δ) :=
    ⟨θ, ⟨le_of_not_gt hl, le_of_not_gt hu⟩,1,zero_le_one,(one_smul ℝ _).symm⟩
  simpa [Metric.infDist_zero_of_mem mem] using
    (Real.sin_nonneg_of_nonneg_of_le_pi h₀ (by linarith [Real.pi_pos]))

theorem lower_midpoint {m δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ π/2) :
    sin δ ≤ Metric.infDist (unitDir m) (closedArc (m+δ) (m+2*π-δ)) := by
  apply (Metric.le_infDist ⟨0,arc_zero (by linarith [Real.pi_pos])⟩).2
  rintro z ⟨β,⟨hb,hb'⟩,r,hr,rfl⟩
  have hc := cos_le_on_arc (β:=β-m) h₀ (by linarith) (by linarith)
  rw [← Real.cos_neg, neg_sub] at hc
  have hs := dist_sq m β r
  have ha := Real.sin_sq_add_cos_sq δ
  nlinarith only [hs, ha, sq_nonneg (r-cos δ), mul_nonneg hr (sub_nonneg.mpr hc),
    dist_nonneg (x:=unitDir m) (y:=r • unitDir β), Real.sin_nonneg_of_nonneg_of_le_pi h₀ (by linarith [Real.pi_pos])]


/-- Worst Euclidean distance to a closed arc-cone. The omitted direction
arc has length `2*δ`; no compactness or attainment assumption is needed. -/
theorem worst_arc {m δ : ℝ} (h₀ : 0 ≤ δ) (hπ : δ ≤ π) :
    IsGreatest ((fun z : ℂ => Metric.infDist z
      (closedArc (m+δ) (m+2*π-δ))) '' {z : ℂ | ‖z‖=1})
      (if δ ≤ π/2 then sin δ else 1) := by
  have hu : ‖unitDir m‖=1 := Complex.norm_exp_ofReal_mul_I _
  have hle : m+δ ≤ m+2*π-δ := by linarith
  have hzero : (0:ℂ) ∈ closedArc (m+δ) (m+2*π-δ) := arc_zero hle
  split_ifs with h
  · exact ⟨⟨unitDir m,hu,le_antisymm (upper_long h₀ h hu) (lower_midpoint h₀ h)⟩,
      by rintro _ ⟨z,hz,rfl⟩; exact upper_long h₀ h hz⟩
  · have hup : ∀ z : ℂ, ‖z‖=1 → Metric.infDist z (closedArc (m+δ) (m+2*π-δ)) ≤ 1 := by
      intro z hz
      simpa [hz] using Metric.infDist_le_dist_of_mem (x:=z) hzero
    have hm : 1 ≤ Metric.infDist (unitDir m) (closedArc (m+δ) (m+2*π-δ)) := by
      apply (Metric.le_infDist ⟨0,hzero⟩).2
      rintro _ ⟨β,⟨hb,hb'⟩,r,hr,rfl⟩
      have hc := cos_le_on_arc (β:=β-m) h₀ (by linarith) (by linarith)
      rw [← Real.cos_neg, neg_sub] at hc
      have hn : cos δ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
      nlinarith only [dist_sq m β r,sq_nonneg r,mul_nonpos_of_nonneg_of_nonpos hr (hc.trans hn),
        dist_nonneg (x:=unitDir m) (y:=r • unitDir β)]
    exact ⟨⟨unitDir m,hu,le_antisymm (hup _ hu) hm⟩,
      by rintro _ ⟨z,hz,rfl⟩; exact hup _ hz⟩

/-- Purely metric corollary ready for the longest sextic component: the
half-angle formula starts from precisely the bounds and cosine proved by
`SixLift.angle_bounds` and `SixLift.cosine`. -/
theorem longest_sextic_arc {m ψ η : ℝ} (hψ₀ : 0 ≤ ψ) (hψπ : ψ ≤ π)
    (hcos : cos ψ = -10 * Real.sqrt 5 / Real.sqrt (500+η^2)) :
    IsGreatest ((fun z : ℂ => Metric.infDist z
      (closedArc (m+ψ/2) (m+2*π-ψ/2))) '' {z : ℂ | ‖z‖=1})
      (Real.sqrt ((1 + 10*Real.sqrt 5 / Real.sqrt (500+η^2))/2)) := by
  have H := worst_arc (m:=m) (δ:=ψ/2) (by linarith) (by linarith [Real.pi_pos])
  rw [ite_eq_left (by linarith : ψ/2 ≤ π/2)] at H
  have ht := Real.cos_two_mul (ψ/2)
  rw [show 2*(ψ/2)=ψ by ring,hcos] at ht
  have hsq : (sin (ψ/2))^2 = (1+10*Real.sqrt 5/Real.sqrt (500+η^2))/2 := by
    rw [neg_mul,neg_div] at ht
    nlinarith only [ht,Real.sin_sq_add_cos_sq (ψ/2)]
  rw [← hsq, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))]
  exact H


/-- Exactly the two angular candidates in ANGULAR §3. Both have the same
sharp worst error, and together cover every point of the *plane*. -/
theorem two_long_outputs {ψ η : ℝ} (h₀ : 0 ≤ ψ) (hπ : ψ ≤ π)
    (hc : cos ψ = -10 * Real.sqrt 5 / Real.sqrt (500+η^2)) :
    let W := Real.sqrt ((1+10*Real.sqrt 5/Real.sqrt (500+η^2))/2)
    IsGreatest ((fun z : ℂ => Metric.infDist z (closedArc ψ (2*π))) ''
      {z : ℂ | ‖z‖=1}) W ∧
    IsGreatest ((fun z : ℂ => Metric.infDist z (closedArc 0 (2*π-ψ))) ''
      {z : ℂ | ‖z‖=1}) W ∧
    closedArc ψ (2*π) ∪ closedArc 0 (2*π-ψ) = Set.univ := by
  intro W
  have h₁ := longest_sextic_arc (m:=ψ/2) h₀ hπ hc
  rw [show ψ/2+ψ/2=ψ by ring, show ψ/2+2*π-ψ/2=2*π by ring] at h₁
  have h₂ := longest_sextic_arc (m:= -(ψ/2)) h₀ hπ hc
  rw [neg_add_cancel,show -(ψ/2)+2*π-ψ/2=2*π-ψ by ring] at h₂
  refine ⟨h₁,h₂,Set.eq_univ_of_forall fun z => ?_⟩
  let w := unitDir z.arg
  have hw : ‖w‖=1 := Complex.norm_exp_ofReal_mul_I _
  have he : z = ‖z‖ • w := by
    rw [Complex.real_smul]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  obtain ⟨θ,⟨hl,hu⟩,hθ⟩ := unit_turn 0 hw
  rw [← hθ] at he
  by_cases hp : ψ ≤ θ
  · exact Or.inl ⟨θ,⟨hp,by linarith⟩,‖z‖,norm_nonneg _,he⟩
  · exact Or.inr ⟨θ,⟨hl,by linarith⟩,‖z‖,norm_nonneg _,he⟩

#print axioms dist_sq
#print axioms nearest_ray
#print axioms worst_arc
#print axioms longest_sextic_arc
#print axioms two_long_outputs
end StructureCompetition.Angular.EuclideanArcMetric
