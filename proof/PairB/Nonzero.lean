module

public import PairB.Residues

/-! PAIR-CHARTS. At a nonzero pole fix the proportionality constant and solve in the third visible row. -/
@[expose] public section
namespace MultiplicationBudget.PairB
open Filter Topology Set ABCCommon Polynomial
noncomputable section

variable (z : Data) (k : ℝ) (i : Plane)

def solveC := parallelRow i.1 k (weight z i.1) (z.1 5) (z.1 2) (Y₁ z i.1)
def solveF := parallelRow i.1 k (weight z i.1) (z.1 6) (z.1 3) (Y₂ z i.1 i.2 (z.1 2))

def chart := trial z i.1 i.2 (z.1 2) (z.1 3) (solveC z k i) (solveF z k i)

def eqn := i.2 - z.2.1 3*i.1 - k*hom (chart z k i) 1 i.1 2

lemma chart_cont (h : 1-k*weight z i.1*i.1 ≠ 0) : ContinuousAt (chart z k) i := by
  apply trial_cont z continuous_fst.continuousAt continuous_snd.continuousAt
    continuousAt_const continuousAt_const
  · unfold solveC parallelRow Y₁
    unfold weight at h ⊢
    fun_prop (disch := assumption)
  unfold solveF parallelRow Y₂
  unfold weight at h ⊢
  fun_prop (disch := assumption)

lemma eqn_crosses : Crosses (eqn z k) (k*(2*z.1 2*z.1 3)) := by
  refine ⟨fun _ => 1,continuousAt_const,one_ne_zero,?_⟩
  intro u
  simp only [eqn,chart,at_zero,mul_zero,sub_zero,mul_one]

lemma chart_test (h : 1-k*weight z i.1*i.1 ≠ 0) (hp : 0 < i.1) (he : eqn z k i = 0) :
    chart z k i ∈ closure realized := by
  have hm : x (chart z k i) = k • hom (chart z k i) 1 i.1 := by
    obtain ⟨ha,hb⟩ := two_rows z i.1 i.2 (z.1 2) (z.1 3) (solveC z k i) (solveF z k i)
    funext j
    rw [Pi.smul_apply,smul_eq_mul]
    fin_cases j
    · erw [chart,ha]
      exact solve_parallelRow h
    · erw [chart,hb]
      exact solve_parallelRow h
    change i.2 + -z.2.1 3*i.1 = k*hom (chart z k i) 1 i.1 2
    rw [neg_mul,←sub_eq_add_neg]
    exact sub_eq_zero.mp he
  apply trial_mem _ _ _ _ _ _ _ hp
  exact show parallel (x (chart z k i)) (hom (chart z k i) 1 i.1) from
    by rw [hm]; exact (parallel.scale _ _).swap

theorem nonzero_mem (hh : z.1 4 = 0) (hw : z.1 7 = 0) (he : x z = k • atPole z.1) :
    z ∈ closure realized := by
  let a := k*(2*z.1 2*z.1 3)
  have ha := congrFun he 0
  have hb := congrFun he 1
  have hr := congrFun he 2
  simp [x,atPole,hw] at ha hb hr
  have hc : solveC z k (0,a) = z.2.1 0 := by
    simp [solveC,parallelRow,weight,Y₁];linarith
  have hf : solveF z k (0,a) = z.2.1 1 := by
    simp [solveF,parallelRow,weight,Y₂];linarith
  have he' : chart z k (0,a) = z := by
    rw [chart,hc,hf,show a = z.2.1 2 from hr.symm]
    exact trial_id hh hw
  rw [←he']
  apply root_limit (chart_cont z k _ (by simp)) (eqn_crosses z k)
  have nd : Continuous (fun p : Plane => 1-k*weight z p.1*p.1) := by unfold weight; fun_prop
  filter_upwards [nd.continuousAt.eventually_ne (x := (0,a)) (by simp : _ ≠ (0:ℝ))] with p hp
  exact ⟨(continuous_snd.continuousAt.sub (continuousAt_const.mul continuous_fst.continuousAt)).sub
    (continuousAt_const.mul (home_cont (chart_cont z k p hp))),chart_test z k p hp⟩

end
end MultiplicationBudget.PairB
