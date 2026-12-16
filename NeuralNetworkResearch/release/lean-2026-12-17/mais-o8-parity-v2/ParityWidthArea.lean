import ParityWidthSplit
import Mathlib.Data.Real.Sqrt

/-! Projected lengths dominate area and are stable under branch stretching. -/
noncomputable section
namespace MAIS.CoinLine.Parity.PolySize
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal Classical

variable {ι : Type} [Fintype ι] {U : ι → Set Point} {P S : Set Point} {ρ N L : ℝ}

theorem width_nn (P : Set Point) : 0 ≤ width P := by unfold width;positivity

theorem dist_width (hp : IsCompact P) (hc : Convex ℝ P)
    {x y : Point} (hx : x ∈ P) (hy : y ∈ P) : dist x y ≤ width P := by
  have hf : Convex ℝ (Prod.fst '' P) := hc.linear_image (LinearMap.fst ℝ ℝ ℝ)
  have hs : Convex ℝ (Prod.snd '' P) := hc.linear_image (LinearMap.snd ℝ ℝ ℝ)
  rw [Prod.dist_eq,width]
  refine max_le ?_ ?_
  · exact (segment_le (hp.image continuous_fst) hf (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)).trans
      (le_add_of_nonneg_right (by positivity))
  · exact (segment_le (hp.image continuous_snd) hs (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)).trans
      (le_add_of_nonneg_left (by positivity))

theorem area_width (hp : IsCompact P) : volume.real P ≤ width P ^ 2 := by
  let X := Prod.fst '' P
  let Y := Prod.snd '' P
  have hxy : P ⊆ X ×ˢ Y := fun _ h => ⟨⟨_,h,rfl⟩,⟨_,h,rfl⟩⟩
  have hfin : volume (X ×ˢ Y) ≠ ⊤ :=
    ((hp.image continuous_fst).prod (hp.image continuous_snd)).measure_lt_top.ne
  refine (measureReal_mono hxy hfin).trans ?_
  have hcalc : volume.real (X ×ˢ Y) = volume.real X * volume.real Y := by
    rw [measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul]
    rfl
  rw [hcalc,pow_two]
  exact mul_le_mul (le_add_of_nonneg_right (by positivity : 0 ≤ volume.real Y))
    (le_add_of_nonneg_left (by positivity : 0 ≤ volume.real X)) (by positivity) (width_nn _)

theorem survive_width (hp : IsCompact P) (hs : IsCompact S) :
    volume.real (P ∩ S) ≤ width P * Real.sqrt (volume.real S) := by
  have hl := (measureReal_mono (μ:=volume) (Set.inter_subset_left (s:=P) (t:=S))
    hp.measure_lt_top.ne).trans (area_width hp)
  have hr := measureReal_mono (μ:=volume) (Set.inter_subset_right (s:=P) (t:=S))
    hs.measure_lt_top.ne
  have hc := mul_le_mul hl hr (by positivity) (sq_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (width_nn _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity),sq]
  exact hc

theorem short_interval {B : Set ℝ} (hb : IsCompact B) (hl : 0 ≤ L)
    (hh : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ L) :
    volume.real B ≤ L := by
  have h1 : volume.real B ≤ diam B :=
    ENNReal.toReal_mono hb.isBounded.ediam_ne_top (Real.volume_le_diam _)
  exact h1.trans (diam_le_of_forall_dist_le hl hh)

theorem width_image {F : Point → Point}
    (hp : IsCompact P) (hc : Convex ℝ P) (hl : 0 ≤ L)
    (hf : ContinuousOn F P) (hu : ∀ x ∈ P, ∀ y ∈ P, dist (F x) (F y) ≤ L * dist x y) :
    width (F '' P) ≤ 2*L * width P := by
  have h := hp.image_of_continuousOn hf
  have hd (x) (hx : x ∈ P) (y) (hy : y ∈ P) :
      max (dist (F x).1 (F y).1) (dist (F x).2 (F y).2) ≤ L*width P := by
    rw [←Prod.dist_eq]
    exact (hu _ hx _ hy).trans (mul_le_mul_of_nonneg_left (dist_width hp hc hx hy) hl)
  have hlw := mul_nonneg hl (width_nn P)
  rw [mul_assoc,two_mul]
  refine add_le_add (short_interval (h.image continuous_fst) hlw ?_)
    (short_interval (h.image continuous_snd) hlw ?_)
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact (le_max_left _ _).trans (hd _ hx _ hy)
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact (le_max_right _ _).trans (hd _ hx _ hy)

end MAIS.CoinLine.Parity.PolySize
