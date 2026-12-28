import RadicalPairTangent

/-! Every signed lift actually solves the original residual on a full
neighbourhood of zero, by analyticity and equality on the positive side. -/
namespace MF25.NILWitness
open StructureCompetition.Transition45 Filter Set Topology
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : P × X → Y} {p : P} {x : X} {w : P → ℝ} {R : P × ℝ → X} {q : ℝ → P}

theorem square_physical_residual
    (sh : Sheets F p x w (fun i u => R (u,radical i (w u))))
    (aR : AnalyticAt ℝ R (p,0)) (R0 : R (p,0) = x) (aF : AnalyticAt ℝ F (p,x))
    (aq : AnalyticAt ℝ q 0) (q0 : q 0 = p) (pos : 0 < deriv (w ∘ q) 0) :
    ∃ Z : Bool → ℝ → X, (∀ i, AnalyticAt ℝ (Z i) 0) ∧ (∀ i, Z i 0 = x) ∧
      (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), Z i t = R (q (t^2),radical i (w (q (t^2))))) ∧
      ∀ i, ∀ᶠ t in 𝓝 (0:ℝ), F (q (t^2),Z i t) = 0 := by
  obtain ⟨Z,az,cz,ze,_⟩ := analytic_pair_square aR sh.analytic aq q0 sh.wall_zero pos
  have cent (i) : Z i 0 = x := (cz i).trans R0
  refine ⟨Z,az,cent,ze,fun i => ?_⟩
  have ht : AnalyticAt ℝ (fun t : ℝ => t^2) 0 := analyticAt_id.pow 2
  have g : AnalyticAt ℝ (fun t : ℝ => q (t^2)) 0 :=
    aq.comp_of_eq ht (by norm_num)
  have a : AnalyticAt ℝ (fun t : ℝ => F (q (t^2),Z i t)) 0 :=
    aF.comp_of_eq (g.prod (az i)) (by simp [cent,q0])
  apply right_analytic_germ a (analyticAt_const (v := (0:Y)))
  have et : Tendsto (fun t : ℝ => q (t^2)) (𝓝[>] (0:ℝ)) (𝓝 p) := by
    simpa only [show (0:ℝ)^2 = 0 by norm_num,q0] using
      g.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  let D := dslope (w ∘ q) 0
  have d0 : 0 < D 0 := by simpa only [D,dslope_same] using pos
  have hd : AnalyticAt ℝ (fun t : ℝ => D (t^2)) 0 :=
    ((sh.analytic.comp_of_eq aq q0).dslope 0).comp_of_eq ht (by norm_num)
  have dp := hd.continuousAt.eventually (eventually_gt_nhds (show 0 < D (0^2) by simpa using d0))
  filter_upwards [et.eventually sh.exists_near,ze i,dp.filter_mono nhdsWithin_le_nhds]
    with t near h eq
  have e : w (q (t^2)) = t^2 * D (t^2) := by
    simpa only [D,sub_zero,smul_eq_mul,Function.comp_apply,q0,sh.wall_zero] using
      (sub_smul_dslope (w ∘ q) 0 (t^2)).symm
  have hw : 0 ≤ w (q (t^2)) := e.symm ▸ mul_nonneg (sq_nonneg t) (le_of_lt eq)
  rw [h]
  exact near hw i

#print axioms square_physical_residual
end
end MF25.NILWitness
