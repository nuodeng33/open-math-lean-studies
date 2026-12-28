import StructureCompetition.Transition45.Transition
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Along a ray with a positive wall derivative, replace its parameter by t²
and lift the two signed roots to analytic germs at zero. A lift specified
only on the right has the same germ, by uniqueness of analytic continuation. -/
namespace MF25.NILWitness
open StructureCompetition.Transition45 Filter Set Topology
noncomputable section

theorem sqrt_eventually_right {P : ℝ → Prop}
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), P (t^2)) : ∀ᶠ t in 𝓝[>] (0:ℝ), P t := by
  have ht : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact Real.sqrt_pos.mpr ht'
  filter_upwards [ht.eventually h,self_mem_nhdsWithin] with t h' ht'
  rwa [Real.sq_sqrt (le_of_lt ht')] at h'

theorem right_analytic_germ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : ℝ → X} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (h : f =ᶠ[𝓝[>] (0:ℝ)] g) : f =ᶠ[𝓝 (0:ℝ)] g := by
  apply (hf.eventually_eq_or_eventually_ne hg).resolve_right
  intro hn
  obtain ⟨_,he,ne⟩ := (h.and (hn.filter_mono (nhdsGT_le_nhdsNE 0))).exists
  exact ne he

variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : P} {R : P × ℝ → X} {w : P → ℝ} {q : ℝ → P}

theorem analytic_pair_square (aR : AnalyticAt ℝ R (p,0)) (aw : AnalyticAt ℝ w p)
    (aq : AnalyticAt ℝ q 0) (q0 : q 0 = p) (w0 : w p = 0)
    (pos : 0 < deriv (w ∘ q) 0) :
    ∃ Z : Bool → ℝ → X, (∀ i, AnalyticAt ℝ (Z i) 0) ∧ (∀ i, Z i 0 = R (p,0)) ∧
      (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), Z i t = R (q (t^2),radical i (w (q (t^2))))) ∧
      ∀ t, Z false t = Z true (-t) := by
  let D := dslope (w ∘ q) 0
  let Z := fun i (t : ℝ) => R (q (t^2), t * radical i (D (t^2)))
  have h0 : (0:ℝ)^2 = 0 := by norm_num
  have ht : AnalyticAt ℝ (fun t : ℝ => t^2) 0 := analyticAt_id.pow 2
  have hq := aq.comp_of_eq ht h0
  have hd := ((aw.comp_of_eq aq q0).dslope 0).comp_of_eq ht h0
  have hD : 0 < D (0^2) := by simpa only [h0,D,dslope_same] using pos
  refine ⟨Z,fun i => ?_,fun i => ?_,fun i => ?_,fun t => ?_⟩
  · have hr : AnalyticAt ℝ (fun t : ℝ => radical i (D (t^2))) 0 :=
      (radical_analytic i hD).comp_of_eq hd rfl
    exact aR.comp_of_eq (hq.prod (analyticAt_id.mul hr)) (by simp [q0])
  · simp [Z,q0]
  · filter_upwards [self_mem_nhdsWithin] with t h
    have e : w (q (t^2)) = t^2 * D (t^2) := by
      simpa only [D,sub_zero,smul_eq_mul,Function.comp_apply,q0,w0] using
        (sub_smul_dslope (w ∘ q) 0 (t^2)).symm
    dsimp only [Z]
    rw [e]
    cases i <;> simp [radical,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq (le_of_lt h)]
  simp [Z,radical]

theorem radical_pair_tangent (aR : AnalyticAt ℝ R (p,0)) (aw : AnalyticAt ℝ w p)
    (aq : AnalyticAt ℝ q 0) (q0 : q 0 = p) (w0 : w p = 0)
    (pos : 0 < deriv (w ∘ q) 0)
    (Z : Bool → ℝ → X) (az : ∀ i, AnalyticAt ℝ (Z i) 0)
    (ze : ∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), Z i t = R (q (t^2),radical i (w (q (t^2))))) :
    deriv (Z false) 0 = -deriv (Z true) 0 := by
  obtain ⟨U,au,_,ue,flip⟩ := analytic_pair_square aR aw aq q0 w0 pos
  have z (i) : Z i =ᶠ[𝓝 (0:ℝ)] U i :=
    right_analytic_germ (az i) (au i) (by
      filter_upwards [ze i,ue i] with t e h
      exact e.trans h.symm)
  have h := (au true).differentiableAt.hasDerivAt.scomp_of_eq (0:ℝ)
    (hasDerivAt_id' (0:ℝ)).neg (Eq.symm neg_zero)
  have ef : U false = U true ∘ (fun t : ℝ => -t) := funext flip
  rw [(z false).deriv_eq,(z true).deriv_eq,ef]
  simpa only [neg_smul,one_smul] using! h.deriv

#print axioms sqrt_eventually_right
#print axioms analytic_pair_square
#print axioms radical_pair_tangent
end
end MF25.NILWitness
