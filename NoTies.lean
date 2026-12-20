module

public import FiniteLaws

@[expose] public section

/-! At nondegenerate variance, no countable-time coordinate or gate tie
occurs almost surely. A zero logit is not excluded blindly: its activation
mask must be empty. -/
noncomputable section
open MeasureTheory Set MAIS.Smooth Filter
open scoped NNReal
namespace MAIS.CoinLine
open Chamber
attribute [local instance] netHaar
variable {m L : ℕ} {v : ℝ≥0}

def clean (S : Net m) (x : Point) : Prop :=
  (∀ j, (S j).1 ≠ 0 ∧ (S j).2.1 ≠ 0 ∧ (S j).2.2.1 ≠ 0 ∧
    (S j).2.2.2 ≠ 0 ∧ gate (S j).2 x ≠ 0) ∧
  (f S x = 0 → ∀ j, gate (S j).2 x < 0)

theorem ae_nonzero {g : Net m → ℝ}
    (hg : ∀ S, AnalyticAt ℝ g S) {a : Net m} (ha : g a ≠ 0) :
    ∀ᵐ S ∂volume, g S ≠ 0 :=
  measure_eq_zero_iff_ae_notMem.mp (analytic_null volume (fun S _ => hg S) ha)

theorem ae_rows (j : Fin m) (x : Point) :
    ∀ᵐ S : Net m ∂volume, (S j).1 ≠ 0 ∧ (S j).2.1 ≠ 0 ∧
      (S j).2.2.1 ≠ 0 ∧ (S j).2.2.2 ≠ 0 ∧ gate (S j).2 x ≠ 0 := by
  let a : Net m := fun _ => (1,1,1,1)
  let u : Net m := fun _ => (1,1,0,0)
  have hu (S : Net m) := analyticAt_snd.comp (analytic_row j S)
  have hv (S : Net m) := analyticAt_snd.comp (hu S)
  exact (ae_nonzero (fun S => analyticAt_fst.comp (analytic_row j S))
      (a := a) (by simp [a])).and
    ((ae_nonzero (fun S => analyticAt_fst.comp (hu S)) (a := a) (by simp [a])).and
      ((ae_nonzero (fun S => analyticAt_fst.comp (hv S)) (a := a) (by simp [a])).and
        ((ae_nonzero (fun S => analyticAt_snd.comp (hv S)) (a := a) (by simp [a])).and
          (ae_nonzero (analytic_gate j x) (a := u) (by simp [u,gate])))))

def polyRead (J : Finset (Fin m)) (x : Point) (S : Net m) : ℝ :=
  ∑ j ∈ J, (S j).1 * gate (S j).2 x

def onRows (x : Point) (S : Net m) :=
  O8PureMask.active (fun j => gate (S j).2 x)

theorem polyRead_actual (x : Point) (S : Net m) : polyRead (onRows x S) x S = f S x := by
  simp only [polyRead,onRows,O8PureMask.active,Finset.sum_filter,f,term]
  apply Finset.sum_congr rfl
  intro j _
  split
  · next h => rw [max_eq_left h.le]
  · next h => rw [max_eq_right (le_of_not_gt h),mul_zero]

theorem ae_clean (m : ℕ) (x : Point) : ∀ᵐ S : Net m ∂volume, clean S x := by
  have hp : ∀ᵐ S : Net m ∂volume, ∀ J : Finset (Fin m), J.Nonempty → polyRead J x S ≠ 0 := by
    apply ae_all_iff.mpr
    intro J
    by_cases hj : J.Nonempty
    · have hg (S : Net m) : AnalyticAt ℝ (polyRead J x) S :=
        Finset.analyticAt_fun_sum _ (fun j _ =>
          (analyticAt_fst.comp (analytic_row j S)).mul (analytic_gate j x S))
      let u : Net m := fun _ => (1,1,0,0)
      have h : polyRead J x u ≠ 0 := by
        have := Finset.card_pos.mpr hj
        simp [polyRead,u,gate,this.ne']
      exact (ae_nonzero hg h).mono fun _ he _ => he
    · exact Eventually.of_forall fun _ he => (hj he).elim
  filter_upwards [ae_all_iff.mpr (fun j : Fin m => ae_rows j x),hp] with S hs hq
  refine ⟨hs,fun he j => ?_⟩
  by_contra! hu
  have hpos := lt_of_le_of_ne hu (hs j).2.2.2.2.symm
  exact hq (onRows x S) ⟨j,by simp [onRows,O8PureMask.active,hpos]⟩
    ((polyRead_actual x S).trans he)

theorem finite_no_ties (m L : ℕ) (ε η : ℝ) (hv : v ≠ 0) :
    ∀ᵐ S ∂Mixed.initial m v, ∀ n : ℕ,
      (∀ i : Fin L, clean (run L η S n) (train i)) ∧ clean (run L η S n) (probe L) ∧
      (∀ i : Mixed.Datum L, clean (Mixed.evolve L ε η S n) (Mixed.x i)) ∧
      clean (Mixed.evolve L ε η S n) (probe L) := by
  apply ae_all_iff.mpr
  intro n
  obtain ⟨h,h'⟩ := finite_laws m L ε η hv n
  have a (x : Point) : ∀ᵐ S ∂Mixed.initial m v, clean (run L η S n) x :=
    ae_of_ae_map (measurable_run L m η n).aemeasurable ((ae_clean m x).filter_mono h.ae_le)
  have b (x : Point) : ∀ᵐ S ∂Mixed.initial m v, clean (Mixed.evolve L ε η S n) x :=
    ae_of_ae_map (Mixed.evolve_m m L ε η n).aemeasurable ((ae_clean m x).filter_mono h'.ae_le)
  exact (ae_all_iff.mpr (fun i => a (train i))).and ((a (probe L)).and
    ((ae_all_iff.mpr (fun i => b (Mixed.x i))).and (b (probe L))))

#print axioms finite_no_ties
end MAIS.CoinLine
