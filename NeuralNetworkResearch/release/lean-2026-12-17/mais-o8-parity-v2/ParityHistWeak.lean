import ParityHistTrack
import ParityHistArea
/-! Weak limits of actual and ideal histories, with finite mass proved
on the bounded initial chart. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory Filter
open scoped ENNReal NNReal Classical
variable [Fintype ι] {P : Guard ι} {T U : Set ℝ}

open scoped Topology
variable {a b : ℝ} {f : ℕ → Base → ℝ} {l : Base → ℝ} {v : Base}

open MAIS.CoinLine.ParityChart

theorem finite_base {S : Set Base} (h : S ⊆ T ×ˢ D.box) (ht : volume T < ∞) :
    volume S < ∞ := by
  apply (measure_mono h).trans_lt
  rw [Measure.volume_eq_prod,Measure.prod_prod]
  exact ENNReal.mul_lt_top ht D.compact.measure_lt_top

theorem actual_finite (D : Dynamics ι) (P : Guard ι) (r a b : ℝ) :
    volume (actualBand D P r a b 0) < ∞ := by
  refine finite_base (D:=D) (T:=window D r a b 0) ?_ isCompact_Icc.measure_lt_top
  intro v h
  obtain ⟨w,hw⟩ := Set.mem_iUnion.mp h
  exact ⟨hw.2.1,(hw.1.1 0).2.2⟩

theorem ideal_finite (D : Dynamics ι) (P : Guard ι) (r a b : ℝ) :
    volume (idealBand D P r a b 0) < ∞ := by
  refine finite_base (D:=D) (T:=window D r a b 0) ?_ isCompact_Icc.measure_lt_top
  rintro v ⟨ht,w,hw,_⟩
  exact ⟨ht,(hw 0).2.2⟩

theorem weak_of_iInter {S : ℕ → Set Base} {J : Set Base}
    (hm : ∀ n, MeasurableSet (S n)) (hd : Antitone S) (ht : volume (S 0) < ∞)
    (he : (⋂ n, S n) = J) (hf : ∀ n, Measurable (f n)) (hl : Measurable l)
    (htend : ∀ x ∈ J, Tendsto (fun n => f n x) atTop (𝓝 (l x))) :
    WeakTests (fun n => projected (f n) (S n)) (projected l J) ∧
      IsFiniteMeasure (projected l J) := by
  let μ := volume.restrict (S 0)
  haveI : IsFiniteMeasure μ := ⟨by
    change (volume.restrict (S 0)) Set.univ < ∞
    rw [Measure.restrict_apply_univ]
    exact ht⟩
  have hh := weak_tests_survival (μ:=μ) hm hd hf hl (by rw [he]; exact htend)
  have hR (n : ℕ) : μ.restrict (S n) = volume.restrict (S n) :=
    Measure.restrict_restrict_of_subset (hd (Nat.zero_le n))
  have hR' : μ.restrict (⋂ n, S n) = volume.restrict (⋂ n, S n) :=
    Measure.restrict_restrict_of_subset (iInter_subset S 0)
  simp_rw [hR,hR',he] at hh
  refine ⟨hh,⟨?_⟩⟩
  rw [projected,Measure.map_apply hl MeasurableSet.univ,Set.preimage_univ,
    Measure.restrict_apply_univ,←he]
  exact (measure_mono (iInter_subset S 0)).trans_lt ht

theorem actual_weak (W : Patch D P T r) (hs : window D r a b 0 ⊆ T)
    (hf : agrees D P r f) (hm : ∀ n, Measurable (f n)) (hl : Measurable l)
    (ht : ∀ x ∈ forever D P r, Tendsto (fun n => f n x) atTop (𝓝 (l x))) :
    WeakTests (fun n => projected (f n) (actualBand D P r a b n))
      (projected l (forever D P r ∩ l ⁻¹' Set.Icc a b)) ∧
      IsFiniteMeasure (projected l (forever D P r ∩ l ⁻¹' Set.Icc a b)) := by
  obtain ⟨hd,he⟩ := actual_inter W hs hf ht
  exact weak_of_iInter (actual_band_m W hs) hd (actual_finite ..) he hm hl
    (fun x hx => ht x hx.1)

theorem ideal_weak (W : Patch D P T r) (hs : window D r a b 0 ⊆ T) :
    WeakTests (fun n => projected Prod.fst (idealBand D P r a b n))
      (ParityChart.density (volume.restrict T) ((Set.Icc a b).indicator (idealArea D P))) ∧
      IsFiniteMeasure (ParityChart.density (volume.restrict T) ((Set.Icc a b).indicator (idealArea D P))) := by
  obtain ⟨hd,he⟩ := ideal_inter D P W.room.1.1 a b
  rw [←idealArea_cut W.borel measurableSet_Icc
    ((window_zero D W.room.1.1 a b 0).trans hs)]
  exact weak_of_iInter (f:=fun _ => Prod.fst) (ideal_band_m W hs) hd (ideal_finite ..) he
    (fun _ => measurable_fst) measurable_fst (fun _ _ => tendsto_const_nhds)

end MAIS.CoinLine.Parity.History

