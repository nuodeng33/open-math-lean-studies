import StructureCompetition.Transition45.Transition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! A witness in each signed chamber from the actual first-order data on
straight rays. A coincidence on the same site would force a coincidence
between two sites, where the first-order velocities already separate. -/
namespace StructureCompetition.Transition45
open Set Filter Topology
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4000

variable {P X M : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  {W S : P × Shape → Shape} {p : P} {x v : Shape} {σ : Signs}
  {V : Set (P × Shape)} {r : ℝ}
  {b : ∀ i, Tag i → P × Shape → X}
  {m : (P × Shape) × X → M} {k : (P × Shape) × X → ℝ}

def signedD (W : P × Shape → Shape) (p : P) (x : Shape) : Shape →L[ℝ] Shape :=
  fderiv ℝ W (p,x) ∘L .inr ℝ P Shape

def signedRay (p : P) (x v : Shape) (t : ℝ) : P × Shape := (p,x+t • v)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
@[simp] theorem signedRay_zero (p : P) (x v : Shape) :
    signedRay p x v 0 = (p,x) := by simp [signedRay]

theorem signedRay_deriv (p : P) (x v : Shape) :
    HasDerivAt (signedRay p x v) (0,v) 0 := by
  have h : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  exact (hasDerivAt_const _ p).prodMk h

theorem signedRay_chamber (ha : AnalyticAt ℝ W (p,x)) (hz : W (p,x) = 0)
    (h : chamber σ (signedD W p x v)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), chamber σ (W (signedRay p x v t)) := by
  have hd : HasDerivAt (W ∘ signedRay p x v) (signedD W p x v) 0 :=
    ha.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (signedRay_deriv p x v) (signedRay_zero p x v).symm
  have hm : Tendsto (fun t : ℝ => t⁻¹ • W (signedRay p x v t)) (𝓝[>] 0)
      (𝓝 (signedD W p x v)) := by
    simpa only [Function.comp_apply,zero_add,signedRay_zero,hz,sub_zero] using
      hd.tendsto_slope_zero_right
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [ht,hm.eventually ((chamber_open σ).eventually_mem h)] with t hp hh
  have hc : chamber σ (t⁻¹ • W (signedRay p x v t)) := hh
  intro i
  have hi := hc i
  rw [Pi.smul_apply,smul_eq_mul] at hi
  split at hi <;> rename_i e
  · rw [ite_eq_left e]
    exact pos_of_mul_pos_right hi (inv_pos.mpr hp).le
  · rw [ite_eq_right e]
    exact neg_of_mul_neg_right hi (inv_pos.mpr hp).le

theorem velocity_direction (h : Regular W (p,x)) (speed : Site → Shape →L[ℝ] M)
    (inj : Function.Injective speed) (σ : Signs) :
    ∃ v, chamber σ (signedD W p x v) ∧ ∀ i j, i ≠ j → speed i v ≠ speed j v := by
  have avoid : Generic (univ : Set Shape) (fun v => ∀ i j, i ≠ j → speed i v ≠ speed j v) := by
    refine Generic.all isOpen_univ fun i => Generic.all isOpen_univ fun j => ?_
    by_cases e : i = j
    · exact Generic.trivial fun _ he => (he e).elim
    obtain ⟨w,hw⟩ : ∃ w, speed i w ≠ speed j w := by
      by_contra! eq
      exact e (inj (ContinuousLinearMap.ext eq))
    simp only [ne_eq,e,not_false_eq_true,true_implies]
    exact analytic_test isPreconnected_univ (fun x _ => (speed i).analyticAt x)
      (fun x _ => (speed j).analyticAt x) (mem_univ w) hw
  let y : Shape := fun i => if σ i then 1 else -1
  have hy : chamber σ y := by
    intro i
    by_cases hi : σ i = true <;> simp [y,hi]
  obtain ⟨e,he⟩ := h
  have d : signedD W p x = e.toContinuousLinearMap := he.symm
  have hv : chamber σ (signedD W p x (e.symm y)) := by
    rw [d]
    simpa using hy
  have side := (signedD W p x).continuous.continuousAt.eventually
    ((chamber_open σ).eventually_mem hv)
  obtain ⟨v,hn,hv⟩ := ((avoid.often _ (mem_univ _)).and_eventually side).exists
  exact ⟨v,hv,hn⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem SignedNeighborhood.witnessed_from_rays (h : SignedNeighborhood W S p x r V)
    (speed : Site → Shape →L[ℝ] M) (inj : Function.Injective speed) (center : M)
    (velocity : ∀ σ v, chamber σ (signedD W p x v) →
      ∀ i : Index σ, Tendsto (fun t : ℝ => t⁻¹ • (observe σ b m i (signedRay p x v t) - center))
        (𝓝[>] 0) (𝓝 (speed i.val.1 v)))
    (nonzero : ∀ σ v, chamber σ (signedD W p x v) →
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i : Index σ, observe σ b k i (signedRay p x v t) ≠ 0)
    (coincide : ∀ σ v, chamber σ (signedD W p x v) →
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j : Index σ, i ≠ j → i.val.1 = j.val.1 →
        observe σ b m i (signedRay p x v t) = observe σ b m j (signedRay p x v t) →
        ∃ d : Index σ, i.val.1 ≠ d.val.1 ∧
          observe σ b m i (signedRay p x v t) = observe σ b m d (signedRay p x v t)) :
    Witnessed r S b m k p := by
  apply h.seed
  intro σ
  obtain ⟨v,hv,hd⟩ := velocity_direction h.chart.regular speed inj σ
  have hits := signedRay_chamber h.chart.analytic h.chart.image hv
  have hh := velocity σ v hv
  have sep : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j : Index σ, i.val.1 ≠ j.val.1 →
      observe σ b m i (signedRay p x v t) ≠ observe σ b m j (signedRay p x v t) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases e : i.val.1 = j.val.1
    · exact Eventually.of_forall fun _ hn => (hn e).elim
    have ne := ((hh i).sub (hh j)).eventually_ne (sub_ne_zero.mpr (hd _ _ e))
    filter_upwards [ne] with t ht _ he
    exact ht (sub_eq_zero.mpr (congrArg (fun u => t⁻¹ • (u - center)) he))
  have lim : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have ct : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa using ((ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  intro bad
  obtain ⟨t,side,distinct,nz,glue,no⟩ := (hits.and (sep.and
      ((nonzero σ v hv).and ((coincide σ v hv).and (lim.eventually bad))))).exists
  apply no
  refine ⟨side,?_,nz⟩
  intro i j hij he
  by_cases same : i.val.1 = j.val.1
  · obtain ⟨d,diff,eq⟩ := glue i j hij same he
    exact distinct i d diff eq
  exact distinct i j same he

#print axioms signedRay_chamber
#print axioms velocity_direction
#print axioms SignedNeighborhood.witnessed_from_rays
end
end StructureCompetition.Transition45
