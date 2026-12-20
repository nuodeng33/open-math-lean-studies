module

public import GaussianFreeze
public import MaskExtension
public import AnalyticTransport

@[expose] public section

/-! Finite-time absolute continuity in the exact rebased zero-diversity
and full mixed-label dynamics; no post-update independence is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory MAIS.Smooth
open scoped NNReal
namespace MAIS.CoinLine
open Chamber
variable {m L : ℕ} {v : ℝ≥0}

theorem rowHaar : Measure.IsAddHaarMeasure (volume : Measure Mixed.Row) := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  letI : Measure.IsAddHaarMeasure (volume : Measure Hidden) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × ℝ))
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Hidden)

attribute [local instance] rowHaar

theorem netHaar (m : ℕ) : Measure.IsAddHaarMeasure (volume : Measure (Net m)) := by
  exact Measure.pi.isAddHaarMeasure (fun _ : Fin m => (volume : Measure Mixed.Row))

attribute [local instance] netHaar

theorem Mixed.initial_ac (m : ℕ) (hv : v ≠ 0) :
    Mixed.initial m v ≪ (volume : Measure (Net m)) := by
  have ha := gaussianReal_absolutelyContinuous 0 hv
  have hr : Mixed.rowLaw v ≪ (volume : Measure Mixed.Row) := ha.prod (ha.prod (ha.prod ha))
  induction m with
  | zero =>
    unfold Mixed.initial
    rw [Measure.pi_of_empty,Measure.volume_pi_eq_dirac]
  | succ m h =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Mixed.Row) 0
    have h1 : MeasurePreserving e (Mixed.initial (m+1) v)
        ((Mixed.rowLaw v).prod (Mixed.initial m v)) :=
      measurePreserving_piFinSuccAbove (fun _ => Mixed.rowLaw v) 0
    have h2 : MeasurePreserving e volume ((volume : Measure Mixed.Row).prod (volume : Measure (Net m))) :=
      volume_preserving_piFinSuccAbove (fun _ => Mixed.Row) 0
    have hh := e.symm.measurableEmbedding.absolutelyContinuous_map (hr.prod h)
    rw [(MeasurePreserving.symm e h1).map_eq, (MeasurePreserving.symm e h2).map_eq] at hh
    exact hh

def pureMap (L : ℕ) (η : ℝ) (K : Pattern m (Fin L)) : Net m → Net m :=
  extension train (fun _ => 1) (fun _ => 1 / (L : ℝ)) η K

theorem pure_step (L : ℕ) (η : ℝ) (S : Net m) :
    step L η S = pureMap L η (actual train S) S := by
  funext j
  unfold pureMap
  rw [extension_formula]
  have h (i : Fin L) :
      1 / (L : ℝ) * residual (margin train (fun _ => 1) (actual train S) i S) * 1 = beta S i := by
    rw [margin_actual]
    simp [Smooth.residual,beta,div_eq_mul_inv,mul_comm]
  simp only [h,step,mask,actual,z]
  rfl

theorem train_sep (i : Fin L) : 0 < 1 * ((train i).2 - (train i).1) := by
  simp only [train,one_mul]
  exact sub_pos.mpr (by exact_mod_cast i.isLt)

theorem pure_ac (L : ℕ) (η : ℝ) {ν : Measure (Net m)} (hν : ν ≪ volume) (n : ℕ) :
    ν.map (fun S => run L η S n) ≪ volume := by
  have he : (fun S : Net m => run L η S n) = (step L η)^[n] := by
    induction n with
    | zero => rfl
    | succ n h =>
      rw [Function.iterate_succ', ← h]
      rfl
  rw [he]
  exact masked_iterates_ac volume (pureMap (m := m) L η)
    (fun K => extension_analytic _ _ _ _ K)
    (fun K => extension_regular _ _ _ _ K train_sep)
    (fun S => ⟨_,pure_step L η S⟩) (measurable_step _ _ _) hν n

namespace Mixed

theorem full_step (L : ℕ) (ε η : ℝ) (S : Net m) :
    update L ε η S = extension x label (weight ε) η
      (actual (x (L := L)) S) S := by
  funext j
  rw [extension_formula]
  simp only [margin_actual,update,live,actual,g,residual,Smooth.residual,div_eq_mul_inv]
  rfl

theorem data_sep (i : Datum L) : 0 < label i * ((x i).2 - (x i).1) := by
  simp only [label,x]
  split
  · next h => rw [one_mul]; exact sub_pos.mpr (by exact_mod_cast h)
  · next h =>
    have h' := lt_of_le_of_ne (le_of_not_gt h) (encoded i).2.2.2.1.symm
    rw [neg_one_mul,neg_sub]
    exact sub_pos.mpr (by exact_mod_cast h')

theorem mixed_ac (L : ℕ) (ε η : ℝ) {ν : Measure (Net m)} (hν : ν ≪ volume) (n : ℕ) :
    ν.map (fun S => evolve L ε η S n) ≪ volume := by
  have he : (fun S : Net m => evolve L ε η S n) = (update L ε η)^[n] := by
    induction n with
    | zero => rfl
    | succ n h =>
      rw [Function.iterate_succ', ← h]
      rfl
  rw [he]
  exact masked_iterates_ac volume (extension (m := m) (x (L := L)) label (weight ε) η)
    (extension_analytic _ _ _ _)
    (fun K => extension_regular _ _ _ _ K data_sep)
    (fun S => ⟨_,full_step L ε η S⟩) (update_m _ _ _ _) hν n
end Mixed

theorem finite_laws (m L : ℕ) (ε η : ℝ) (hv : v ≠ 0) (n : ℕ) :
    (Mixed.initial m v).map (fun S => run L η S n) ≪ volume ∧
    (Mixed.initial m v).map (fun S => Mixed.evolve L ε η S n) ≪ volume :=
  ⟨pure_ac L η (Mixed.initial_ac m hv) n, Mixed.mixed_ac L ε η (Mixed.initial_ac m hv) n⟩

#print axioms finite_laws
end MAIS.CoinLine
