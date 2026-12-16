import ParityOddShift

/-! A Borel physical event for the selected segment. Membership is
    defined only through the original iterate and its scalar limits. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed Filter MeasureTheory
open scoped Topology

variable {η s δ R : ℝ} {S : State}

def Trace (η : ℝ) (S : State) :=
  0 < endpoint η S ∧ Qlo < qRay (endpoint η S) ∧ qRay (endpoint η S) ≤ Qhi ∧
  Tendsto (fun n => distSq (terminal η (endpoint η S)) (Z η n S)) atTop (𝓝 0) ∧
  ∀ n : ℕ, a (Z η n S) * a (Z η (n+1) S) < 0

def Entry (η δ R : ℝ) := {S : State | Trace η S ∧ 0 < a S ∧ a S < R ∧
    energy (unpack S)-tRay η (endpoint η S) < δ}

theorem energy_m : Measurable energy := by unfold energy;fun_prop
theorem state_energy_m : Measurable (fun S => energy (unpack S)) :=
  energy_m.comp unpack.measurable
theorem qRay_m : Measurable qRay := by unfold qRay;fun_prop
theorem tRay_m (η : ℝ) : Measurable (tRay η) := by unfold tRay;fun_prop
theorem terminal_m (η : ℝ) : Measurable (terminal η) :=
  (show Continuous (terminal η) by unfold terminal ray;fun_prop).measurable

section
attribute [local irreducible] Z endpoint qRay tRay terminal

theorem trace_generic (p q : State → ℝ) (f g : ℕ → State → ℝ)
    (hp : Measurable p) (hq : Measurable q) (hf : ∀ n, Measurable (f n))
    (hg : ∀ n, Measurable (g n)) : MeasurableSet
    {S | 0 < p S ∧ Qlo < q S ∧ q S ≤ Qhi ∧
        Tendsto (fun n => f n S) atTop (𝓝 0) ∧ ∀ n, g n S < 0} := by
  simp only [Set.setOf_and,Set.setOf_forall]
  exact (measurableSet_lt measurable_const hp).inter
    ((measurableSet_lt measurable_const hq).inter ((measurableSet_le hq measurable_const).inter
    ((measurableSet_tendsto (l:=atTop) (𝓝 0) hf).inter
     (MeasurableSet.iInter fun n => measurableSet_lt (hg n) measurable_const))))

theorem distSq_m {V : State → Hidden} {H : State → State}
    (hv : Measurable V) (hh : Measurable H) :
    Measurable (fun S => distSq (V S) (H S)) := by
  have cf : Continuous (fun r : Hidden => size r) := by unfold size;fun_prop
  have h1 : Measurable (fun S => u (H S) - V S) := (um.comp hh).sub hv
  have h2 : Measurable (fun S => a (H S)^2) := (am.comp hh).pow_const 2
  exact (cf.measurable.comp h1).add h2

theorem trace_m (η : ℝ) : MeasurableSet {S | Trace η S} := by
  apply trace_generic (endpoint η) (fun S => qRay (endpoint η S))
    (fun n S => distSq (terminal η (endpoint η S)) (Z η n S))
    (fun n S => a (Z η n S) * a (Z η (n+1) S))
  · exact endpoint_m η
  · exact qRay_m.comp (endpoint_m η)
  · intro n
    exact distSq_m ((terminal_m η).comp (endpoint_m η)) (zm η n)
  · intro n
    exact (am.comp (zm η n)).mul (am.comp (zm η (n+1)))

theorem Entry_m (η δ R : ℝ) : MeasurableSet (Entry η δ R) := by
  simp only [Entry,Set.setOf_and]
  exact (trace_m η).inter ((measurableSet_lt measurable_const am).inter
    ((measurableSet_lt am measurable_const).inter
      (measurableSet_lt (state_energy_m.sub ((tRay_m η).comp (endpoint_m η))) measurable_const)))

end

theorem trace_of_end (he : 0 < η) (hs : 0 < s)
    (hy : ToEnd η (fun n => Z η n S) (terminal η s))
    (hl : Qlo < qRay s) (hu : qRay s ≤ Qhi) (hf : EveryFlip (fun n => Z η n S)) :
    Trace η S := by
  rw [Trace,endpoint_spec he hy]
  refine ⟨hs,hl,hu,distSq_zero hy.2.2.2.1 hy.2.2.2.2 tendsto_const_nhds,?_⟩
  intro n
  rcases lt_or_gt_of_ne (hy.2.1 n) with hn|hn
  · exact mul_neg_of_neg_of_pos hn ((hf n).mpr hn.not_gt)
  exact mul_neg_of_pos_of_neg hn
    (lt_of_le_of_ne (le_of_not_gt (fun h => (hf n).mp h hn)) (hy.2.1 _))

theorem trace_flip (h : Trace η S) : EveryFlip (fun n => Z η n S) := by
  intro n
  have hx := mul_neg_iff.mp (h.2.2.2.2 n)
  dsimp only
  rcases hx with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact iff_of_false hb.not_gt (not_not.mpr ha)
  · exact iff_of_true hb ha.not_gt

theorem trace_end (h : Trace η S) :
    ToEnd η (fun n => Z η n S) (terminal η (endpoint η S)) := by
  refine ⟨fun _ => rfl,fun n => ?_,fun k => ⟨k,le_rfl,trace_flip h k⟩,
    radius_zero (P:=fun n => Z η n S) h.2.2.2.1⟩
  exact left_ne_zero_of_mul (h.2.2.2.2 n).ne

theorem shift_trace (he : 0 < η) (h : Trace η S) : Trace η (Z η 1 S) := by
  refine trace_of_end he h.1 (shift_toEnd (trace_end h)) h.2.1 h.2.2.1 ?_
  intro n
  simp only [reset,← Nat.add_assoc]
  exact trace_flip h (1+n)

end MAIS.CoinLine.Parity.Original
