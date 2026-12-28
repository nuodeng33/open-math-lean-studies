module

public import PairC.Data

/-! PAIR-CHARTS. The completed cross-parameter graph is closed at every finite position. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

variable {X : Type*} [TopologicalSpace X] {P : X → Base} {A : X → Aux}
    {B : X → ℝ} {Y : X → Six}

lemma ct_sums (hp : Continuous P) (ha : Continuous A) (hb : Continuous B) :
    Continuous (fun i => sums (P i) (A i) (B i)) := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [sums] <;> fun_prop

lemma ct_cross (hp : Continuous P) (ha : Continuous A) (hb : Continuous B) :
    Continuous (fun i => cross (P i) (A i) (B i)) := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [cross] <;> fun_prop

lemma ct_trial (hp : Continuous P) (ha : Continuous A) (hy : Continuous Y) (hb : Continuous B) :
    Continuous (fun i => trial (P i) (A i) (Y i) (B i)) :=
  (q_continuous.comp (hp.prodMk (ct_sums hp ha hb))).sub ((continuous_const (y := (4:ℝ))).smul
    (hy.sub (hb.smul (Z_continuous.comp hp))))

lemma ct_record (hp : Continuous P) (ha : Continuous A) (hb : Continuous B) (hy : Continuous Y) :
    Continuous (fun i => record (P i) (A i) (B i) (Y i)) :=
  hp.prodMk ((ct_cross hp ha hb).prodMk
    ((hb.smul (Z_continuous.comp hp)).add ((continuous_const (y := (4:ℝ)⁻¹)).smul
      ((q_continuous.comp (hp.prodMk (ct_sums hp ha hb))).sub hy))))

def trials : Set (Data × ℝ) := {z | finiteTrial z.1 z.2}

theorem closed_trials : IsClosed trials := by
  have hm : Continuous (fun z : Data × ℝ =>
      (z.1.1,trial z.1.1 z.1.2.1 z.1.2.2 z.2)) :=
    continuous_fst.fst.prodMk (ct_trial continuous_fst.fst continuous_fst.snd.fst
      continuous_fst.snd.snd continuous_snd)
  rw [trials]
  simp only [finiteTrial,ofPred_and]
  refine IsClosed.inter ?_ (test_closed.preimage hm)
  simp only [Cross,ofPred_and]
  apply IsClosed.inter <;> apply isClosed_eq <;> fun_prop

end
end MultiplicationBudget.PairC
