import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith

/-! A thin-slab estimate by disjoint translations. The sets being
    estimated need not be measurable. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Packing
open MeasureTheory Measure Set Metric
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
theorem slab (f : E → ℝ) (hc : Continuous f) (v : E) (d : ℝ)
    (hv : ∀ x : E, ∀ t : ℝ, f (t • v + x) = t*d + f x)
    (R C : ℝ) (hd : 2*C < d) (hp : 0 < d)
    {N : ℕ} (hN : 0 < N) {X : Set E} (hb : ∀ x ∈ X, ‖x‖ ≤ R)
    (hf : ∀ x ∈ X, (N:ℝ) * |f x| ≤ C) :
    (N:ℝ≥0∞) * μ X ≤ μ (closedBall (0:E) (‖v‖+R)) := by
  let S := closedBall (0:E) R ∩ {x | (N:ℝ) * |f x| ≤ C}
  have hS : X ⊆ S := fun x hx =>
    ⟨mem_closedBall.mpr (by rw [dist_zero_right]; exact hb x hx),hf x hx⟩
  have hs : IsClosed S :=
    isClosed_closedBall.inter (isClosed_le (continuous_const.mul hc.abs) continuous_const)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  let t (j : Fin N) := (j.val:ℝ) / N
  let A (j : Fin N) := (fun x => t j • v + x) ⁻¹' S
  have hm (j : Fin N) : MeasurableSet (A j) :=
    (hs.preimage (continuous_const.add continuous_id)).measurableSet
  have hh (j : Fin N) (x : E) (hx : x ∈ A j) :
      |(j.val : ℝ)*d + N*f x| ≤ C := by
    have he : (N:ℝ) * |f (t j • v + x)| ≤ C := hx.2
    rw [hv,←abs_of_pos hn,←abs_mul] at he
    rwa [show (j.val:ℝ)*d + N*f x = N*(t j*d + f x) by
      unfold t;field_simp]
  have hl (i j : Fin N) (h : i < j) : Disjoint (A i) (A j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hi : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    linarith [abs_le.mp (hh i x hx),abs_le.mp (hh j x hy),mul_le_mul_of_nonneg_right hi hp.le]
  have disj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim (hl i j) (fun h => (hl j i h).symm)
  have bound : (⋃ j, A j) ⊆ closedBall (0:E) (‖v‖+R) := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    have ht : |t j| ≤ 1 := by
      unfold t
      rw [abs_of_nonneg (by positivity),div_le_iff₀ hn,one_mul]
      exact_mod_cast j.isLt.le
    apply mem_closedBall.mpr
    apply (dist_triangle x (t j • v + x) 0).trans
    apply add_le_add _ (mem_closedBall.mp hj.1)
    rw [dist_comm,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  have hh' := measure_mono (μ:=μ) bound
  rw [measure_iUnion disj hm,tsum_fintype] at hh'
  simp only [A,measure_preimage_add,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hh'
  exact (mul_le_mul_left' (measure_mono hS) _).trans hh'

open Module
abbrev haus (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] :=
  (μH[(finrank ℝ X : ℝ)] : Measure X)

theorem inverse_bound {X : Set E} {F : E → E} {n : ℕ}
    (h : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ (2:ℝ)^n * dist (F x) (F y)) :
    haus E X ≤ ((2:ℝ≥0∞)^n)^finrank ℝ E * haus E (F '' X) := by
  have hi : InjOn F X := by
    intro x hx y hy he
    have hh := h x hx y hy
    rw [he,dist_self,mul_zero] at hh
    exact dist_le_zero.mp hh
  have hl : LipschitzOnWith ((2:ℝ≥0)^n) (Function.invFunOn F X) (F '' X) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hi.leftInvOn_invFunOn hx,hi.leftInvOn_invFunOn hy]
    simpa only [NNReal.coe_pow,NNReal.coe_ofNat] using h x hx y hy
  have hh := hl.hausdorffMeasure_image_le (Nat.cast_nonneg (α:=ℝ) (finrank ℝ E))
  rw [hi.invFunOn_image (Subset.rfl : X ⊆ X),ENNReal.rpow_natCast] at hh
  simpa [haus] using hh

theorem small {a b : ℝ≥0∞} (hb : b ≠ ∞)
    (h : ∀ n : ℕ, (2:ℝ≥0∞)^n * a ≤ b) : a = 0 := by
  have ha : a ≠ ∞ := ne_top_of_le_ne_top hb (by simpa using h 0)
  by_contra hh
  have hp := ENNReal.toReal_pos hh ha
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (b.toReal / a.toReal) (by norm_num : (1:ℝ)<2)
  have hu := ENNReal.toReal_mono hb (h n)
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat] at hu
  exact ((div_lt_iff₀ hp).mp hn).not_ge hu

end MAIS.CoinLine.Parity.Packing
