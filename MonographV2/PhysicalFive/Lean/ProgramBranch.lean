import GaugeAnalytic
import StructureCompetition.Transition45.Implicit
import StructureCompetition.Marks45.Regularity

/-! No sign restriction on the leading coefficient. The implicit parameter
is the vector of all 45 coefficients in the ordinary monomial basis. -/
namespace MF25.OrdinaryGauge.AnalyticProgram
open StructureCompetition Physical45 Marks45 Polynomial
open Set Filter Topology
open scoped Polynomial ContDiff
noncomputable section
set_option maxRecDepth 5600
set_option maxHeartbeats 1250000


open IsolatedGaps
theorem translate_regular {P : Ambient} (h : P 44 ≠ 0) : AnalyticAt ℝ translation P :=
  (coord_at P 43).neg.div (analyticAt_const.mul (coord_at P 44)) (by
    change (44:ℝ)*P 44 ≠ 0
    exact mul_ne_zero (by norm_num) h)

theorem reduction_regular {P : Ambient} (h : P 44 ≠ 0) :
    AnalyticAt ℝ (fun v => readLin (reduced v)) P := by
  apply AnalyticAt.pi (f := fun (i : Fin 45) v => (reduced v).coeff i.val)
  intro i
  simp_rw [reduced,smul_eq_C_mul,coeff_C_mul]
  apply ((coord_at P 44).inv h).mul
  apply analytic_shift_formula (u:=translation) (f:=fun v => make v) (translate_regular h)
  · exact fun v => make_height v
  intro j
  simp_rw [make_get]
  exact coord_at P j

theorem entry_regular (y : Center) {P : Ambient} (hp : P 44 ≠ 0) (i : Fin 45) :
    AnalyticAt ℝ (fun Q => entry y.a y.b y.c i (reduced Q)) P := by
  have he : AnalyticAt ℝ (fun v => extract y.a y.b y.c (reduced v)) P :=
    ((changeBasis y.a y.b y.c).symm.toContinuousLinearEquiv.analyticAt _).comp (reduction_regular hp)
  simp only [entry_fin]
  exact (coord_at _ i).comp he

theorem active_regular (y : Center) {τ : ℝ} (ht : τ ≠ 0) {P : Ambient} (hp : P 44 ≠ 0) :
    AnalyticAt ℝ (fun Q => active y.a y.b y.c τ (reduced Q)) P := by
  apply AnalyticAt.pi (f := fun i Q => active y.a y.b y.c τ (reduced Q) i)
  intro i
  have h := slot_bounds i
  exact (entry_regular y hp ⟨slot i,by omega⟩).div analyticAt_const (pow_ne_zero _ ht)

def system (y : Center) (τ : ℝ) (w : Ambient × Marks45.Chart) : Active :=
  model (y.tableAt τ) w.2 - active y.a y.b y.c τ (reduced w.1)

theorem analytic_system (y : Center) {τ : ℝ} (ht : τ ≠ 0)
    {P : Ambient} (hp : P 44 ≠ 0) (z : Marks45.Chart) :
    AnalyticAt ℝ (system y τ) (P,z) := by
  have h₁ : AnalyticAt ℝ (fun w : Ambient × Marks45.Chart => (y.tableAt τ,w.2)) (P,z) :=
    analyticAt_const.prod analyticAt_snd
  have h₂ : AnalyticAt ℝ (Prod.fst : Ambient × Marks45.Chart → Ambient) (P,z) :=
    analyticAt_fst
  have ha := (model_smooth.contDiffAt (x := (y.tableAt τ,z))).analyticAt.comp_of_eq h₁ rfl
  have hb := (active_regular y ht hp).comp h₂
  exact ha.sub hb

theorem system_regular {y : Center} {τ : ℝ} (ht : τ ≠ 0)
    {P : Ambient} (hp : P 44 ≠ 0) {z : Marks45.Chart} :
    Transition45.Regular (system y τ) (P,z) ↔ Regular (model (y.tableAt τ)) z := by
  have hd := (analytic_system y ht hp z).differentiableAt.hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) P z)
  constructor
  · rintro ⟨L,e⟩
    refine ⟨L,?_⟩
    rw [e]
    simpa only [Function.comp_def,system,sub_add_cancel] using
      hd.add_const (active y.a y.b y.c τ (reduced P))
  rintro ⟨L,hL⟩
  exact ⟨L,(hd.unique (hL.sub_const (active y.a y.b y.c τ (reduced P)))).symm⟩

theorem regular_branch {y : Center} {τ : ℝ} (ht : τ ≠ 0)
    {P : Ambient} (hp : P 44 ≠ 0) {z : Marks45.Chart} (hf : Fitted y τ P z)
    (hr : Regular (model (y.tableAt τ)) z) :
    ∃ U : Set Ambient, IsOpen U ∧ P ∈ U ∧ ∃ s : Ambient → Marks45.Chart,
      Transition45.Branch (system y τ) 0 P z s ∧
      ∀ Q ∈ U, AnalyticAt ℝ s Q ∧ Q 44 ≠ 0 ∧ Fitted y τ Q (s Q) ∧
        Regular (model (y.tableAt τ)) (s Q) := by
  have ha := analytic_system y ht hp z
  have hi := (system_regular ht hp).mpr hr
  obtain ⟨s,hs,br⟩ := Transition45.analytic_branch ha hi (y := 0) (sub_eq_zero.mpr hf.2)
  have st : ∀ᶠ Q in 𝓝 P, Strict (s Q) :=
    hs.continuousAt.eventually (strict_open.mem_nhds (show Strict (s P) by rw [br.start];exact hf.1))
  have H : ∀ᶠ Q in 𝓝 P, AnalyticAt ℝ s Q ∧ Q 44 ≠ 0 ∧ Fitted y τ Q (s Q) ∧
      Regular (model (y.tableAt τ)) (s Q) := by
    filter_upwards [hs.eventually_analyticAt, (coord_at P 44).continuousAt.eventually_ne hp,
      st,br.solves,br.graph.eventually (hi.near ha)] with Q ah hQ hst hsol hinv
    exact ⟨ah,hQ,⟨hst,sub_eq_zero.mp hsol⟩,(system_regular ht hQ).mp hinv⟩
  obtain ⟨U,hU,o,m⟩ := mem_nhds_iff.mp H
  exact ⟨U,o,m,s,br,fun _ h => hU h⟩

#print axioms regular_branch
end
end MF25.OrdinaryGauge.AnalyticProgram
