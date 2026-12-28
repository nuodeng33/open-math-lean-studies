module

public import PairB.Residues

/-! PAIR-CHARTS. When both leading pole coefficients vanish, vary the multiplier and solve for them instead. -/
@[expose] public section
namespace MultiplicationBudget.PairB
open Filter Topology Set ABCCommon Polynomial
noncomputable section

variable (z : Data) (i : Plane)

def solveU := vanishingRow i.1 i.2 (weight z i.1) (z.1 5) (z.2.1 0) (Y₁ z i.1)
def solveV := vanishingRow i.1 i.2 (weight z i.1) (z.1 6) (z.2.1 1)
  (Y₂ z i.1 (z.2.1 2) (solveU z i))

def zeroChart := trial z i.1 (z.2.1 2) (solveU z i) (solveV z i) (z.2.1 0) (z.2.1 1)

def zeroEqn := hom (zeroChart z i) 1 i.1 2 - i.2*(z.2.1 2-z.2.1 3*i.1)

lemma zeroChart_cont (h : weight z i.1 ≠ 0) : ContinuousAt (zeroChart z) i := by
  have hu : ContinuousAt (solveU z) i := by
    unfold solveU vanishingRow Y₁
    unfold weight at h ⊢
    fun_prop (disch := assumption)
  apply trial_cont z continuous_fst.continuousAt continuousAt_const hu _
    continuousAt_const continuousAt_const
  unfold solveV vanishingRow Y₂
  unfold weight at h ⊢
  fun_prop (disch := assumption)

lemma zeroEqn_crosses (hr : z.2.1 2 ≠ 0) : Crosses (zeroEqn z) 0 := by
  refine ⟨fun a => 2*a*(z.2.1 0 + z.1 5)*(z.2.1 1 + z.1 6) - z.2.1 2,by fun_prop,
    by simpa using hr,?_⟩
  intro a
  simp [zeroEqn,zeroChart,at_zero,solveU,solveV,vanishingRow,Y₁,Y₂,weight]
  ring

lemma zeroChart_test (h : weight z i.1 ≠ 0) (hp : 0 < i.1) (he : zeroEqn z i = 0) :
    zeroChart z i ∈ closure realized := by
  have hm : hom (zeroChart z i) 1 i.1 = i.2 • x (zeroChart z i) := by
    obtain ⟨ha,hb⟩ := two_rows z i.1 (z.2.1 2) (solveU z i) (solveV z i) (z.2.1 0) (z.2.1 1)
    funext j
    rw [Pi.smul_apply,smul_eq_mul]
    fin_cases j
    · erw [zeroChart,ha]
      exact solve_vanishingRow h
    · erw [zeroChart,hb]
      exact solve_vanishingRow h
    change hom (zeroChart z i) 1 i.1 2 = i.2*(z.2.1 2 + -z.2.1 3*i.1)
    rw [neg_mul,←sub_eq_add_neg]
    exact sub_eq_zero.mp he
  apply trial_mem _ _ _ _ _ _ _ hp
  exact show parallel (x (zeroChart z i)) (hom (zeroChart z i) 1 i.1) from
    by rw [hm]; exact parallel.scale _ _

theorem zero_mem (hh : z.1 4 = 0) (hw : z.1 7 = 0) (hu : z.1 2 = 0)
    (hv : z.1 3 = 0) (hr : z.2.1 2 ≠ 0) : z ∈ closure realized := by
  have he : zeroChart z (0,0) = z := by
    have ha : solveU z (0,0) = z.1 2 := by simp [solveU,vanishingRow,Y₁,weight,hu]
    have hb : solveV z (0,0) = z.1 3 := by simp [solveV,vanishingRow,Y₂,weight,hv]
    rw [zeroChart,ha,hb]
    exact trial_id hh hw
  rw [←he]
  apply root_limit (zeroChart_cont z _ (by simp [weight])) (zeroEqn_crosses z hr)
  have nd : Continuous (fun p : Plane => weight z p.1) := by unfold weight; fun_prop
  filter_upwards [nd.continuousAt.eventually_ne (x := (0,0)) (by simp [weight] : _ ≠ (0:ℝ))] with p hp
  exact ⟨(home_cont (zeroChart_cont z p hp)).sub (continuous_snd.continuousAt.mul
      (continuousAt_const.sub (continuousAt_const.mul continuous_fst.continuousAt))),
    zeroChart_test z p hp⟩

end
end MultiplicationBudget.PairB
