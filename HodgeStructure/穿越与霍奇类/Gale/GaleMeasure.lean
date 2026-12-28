import GaleLift

open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace GaleCharge


def row (a : C) (k : ℤ) (z : C) := a + k • z

theorem row_preserves (a : C) {k : ℤ} (hk : k ≠ 0) :
    MeasurePreserving (row a k) volume volume :=
  (measurePreserving_add_left volume a).comp (Measure.measurePreserving_zsmul volume hk)

theorem change {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {p : Measure Y} {u : X → Y} (h : MeasurePreserving u m p)
    {f : Y → ℝ} (hf : Measurable f) :
    ∫ z, f (u z) ∂m = ∫ y, f y ∂p := by
  calc
    _ = ∫ y, f y ∂m.map u := (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by rw [h.map_eq]

theorem norm_center (x : C) : ‖center x‖ ≤ 1/2 :=
  by rw [Real.norm_eq_abs, abs_le]; exact ⟨(center_bounds x).1.le,(center_bounds x).2⟩

theorem center_int : Integrable center := by
  exact (integrable_const (1/2 : ℝ)).mono' center_meas.aestronglyMeasurable (.of_forall norm_center)

theorem center_quad : Integrable (fun x => center x ^ 2) := by
  simp_rw [sq]
  exact center_int.bdd_mul center_int.aestronglyMeasurable (.of_forall norm_center)

theorem ae_away : ∀ᵐ z : C, center z ≠ 1/2 := by
  have hz : ∀ᵐ z : C, z ≠ ((1/2 : ℝ) : C) := by
    rw [ae_iff]
    simp
  filter_upwards [hz] with z h he
  exact h (by rw [← coe_center z, he])

theorem gap_line {g : C → ℝ} (hgi : Integrable (fun z => (g z)^2)) (a : C)
    {k : ℤ} (hk : k ≠ 0) (hr : ∀ z, (g z : C) = row a k z) :
    (1:ℝ)/12 ≤ ∫ z, (g z)^2 ∧
    ((∫ z, (g z)^2) = 1/12 → ∀ᵐ z, g z = center (row a k z)) := by
  have hm := row_preserves a hk
  have he : ∫ z, center (row a k z)^2 = 1/12 :=
    (change hm (center_meas.pow_const (2 : ℕ))).trans center_second
  have hi : Integrable (fun z => center (row a k z)^2) :=
    (hm.integrable_comp center_quad.aestronglyMeasurable).2 center_quad
  have le : (fun z => center (row a k z)^2) ≤ᵐ[volume] fun z => (g z)^2 :=
    .of_forall fun z => (center_min (hr z)).1
  refine ⟨he ▸ integral_mono_ae hi hgi le, fun h => ?_⟩
  have eq := (integral_eq_iff_of_ae_le hi hgi le).mp (he.trans h.symm)
  filter_upwards [eq, hm.quasiMeasurePreserving.ae ae_away] with z hz ha
  exact ((center_min (hr z)).2 hz).resolve_right ha

end GaleCharge
