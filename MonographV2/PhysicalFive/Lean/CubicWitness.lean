import VelocityWitness
import FoldIndexGlue

/-! Keep the strict sign cone and the 21 velocity inequalities while avoiding
any finite collection of additional proper linear kernels. -/
namespace StructureCompetition.Transition45
open Set Filter Topology
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4000

variable {P X M : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  {W S : P × Shape → Shape} {p : P} {x : Shape}
  {V : Set (P × Shape)} {r : ℝ}
  {b : ∀ i, Tag i → P × Shape → X}
  {m : (P × Shape) × X → M} {k : (P × Shape) × X → ℝ}

theorem cone_avoid {ι : Type*} [Finite ι] (a : ι → Shape →L[ℝ] M)
    (ha : ∀ i, a i ≠ 0) : Generic (univ : Set Shape) (fun v => ∀ i, a i v ≠ 0) := by
  apply Generic.all isOpen_univ
  intro i
  obtain ⟨v,hv⟩ : ∃ v, a i v ≠ 0 := by
    by_contra! bad
    exact ha i (ContinuousLinearMap.ext bad)
  exact analytic_test isPreconnected_univ (fun x _ => (a i).analyticAt x)
    (fun _ _ => analyticAt_const) (mem_univ v) hv

theorem good_velocity_direction (h : Regular W (p,x)) (speed : Site → Shape →L[ℝ] M)
    (inj : Function.Injective speed) {good : Shape → Prop} (ok : Generic univ good) (σ : Signs) :
    ∃ v, chamber σ (signedD W p x v) ∧ good v ∧ ∀ i j, i ≠ j → speed i v ≠ speed j v := by
  obtain ⟨v,hv,hd⟩ := velocity_direction h speed inj σ
  have hnear : ∀ᶠ u in 𝓝 v, ∀ i j, i ≠ j → speed i u ≠ speed j u := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ ne => (ne e).elim
    have n := ((speed i).continuous.continuousAt.sub (speed j).continuous.continuousAt).eventually_ne
      (sub_ne_zero.mpr (hd i j e))
    exact n.mono fun _ he _ => sub_ne_zero.mp he
  have side := (signedD W p x).continuous.continuousAt.eventually ((chamber_open σ).eventually_mem hv)
  obtain ⟨u,hu,hs,hd⟩ := ((ok.often v (mem_univ _)).and_eventually (side.and hnear)).exists
  exact ⟨u,hs,hu,hd⟩

theorem SignedNeighborhood.witnessed_from_cubic (h : SignedNeighborhood W S p x r V)
    (speed : Site → Shape →L[ℝ] M) (inj : Function.Injective speed) (center : M)
    {good : Shape → Prop} (ok : Generic univ good)
    (ray : ∀ σ v, chamber σ (signedD W p x v) → good v →
      let q := signedRay p x v
      (∀ i : Index σ, Tendsto (fun t : ℝ => t⁻¹ • (observe σ b m i (q t) - center))
        (𝓝[>] 0) (𝓝 (speed i.val.1 v))) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i : Index σ, observe σ b k i (q t) ≠ 0) ∧
      (∀ j, included σ (mixed j) → ∀ᶠ t in 𝓝[>] (0:ℝ),
        m (q t,b (mixed j) false (q t)) ≠ m (q t,b (mixed j) true (q t)))) :
    Witnessed r S b m k p := by
  apply h.seed
  intro σ
  obtain ⟨v,hv,goodv,hd⟩ := good_velocity_direction h.chart.regular speed inj ok σ
  let q := signedRay p x v
  have hits := signedRay_chamber h.chart.analytic h.chart.image hv
  obtain ⟨hh,nz,distinct⟩ := ray σ v hv goodv
  have sep : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j : Index σ, i.val.1 ≠ j.val.1 →
      observe σ b m i (q t) ≠ observe σ b m j (q t) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i.val.1 = j.val.1
    · exact Eventually.of_forall fun _ hn => (hn e).elim
    have ne := ((hh i).sub (hh j)).eventually_ne (sub_ne_zero.mpr (hd _ _ e))
    filter_upwards [ne] with t ht _ he
    exact ht (sub_eq_zero.mpr (congrArg (fun u => t⁻¹ • (u - center)) he))
  have mixed_ne : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, included σ (mixed j) →
      m (q t,b (mixed j) false (q t)) ≠ m (q t,b (mixed j) true (q t)) := by
    refine eventually_all.mpr fun j => ?_
    by_cases he : included σ (mixed j)
    · exact (distinct j he).mono fun _ h _ => h
    exact Eventually.of_forall fun _ e => (he e).elim
  have lim : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have ct : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa using ((ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  intro bad
  obtain ⟨t,side,diff,nonzero,within,no⟩ := (hits.and (sep.and
      (nz.and (mixed_ne.and (lim.eventually bad))))).exists
  apply no
  refine ⟨side,?_,nonzero⟩
  intro i j hij he
  by_cases same : i.val.1 = j.val.1
  · obtain ⟨d,ne,eq⟩ := MF25.SameFold.labels_glue σ (q t) b m
      (fun j vis e => (within j vis e).elim) i j hij same he
    exact diff i d ne eq
  exact diff i j same he

#print axioms cone_avoid
#print axioms good_velocity_direction
#print axioms SignedNeighborhood.witnessed_from_cubic
end
end StructureCompetition.Transition45
