import TriangleCoordinates

noncomputable section

namespace TriangleReturn

open Finset
open scoped RealInnerProductSpace

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype J]

theorem pureExpand (t : Tri E) (b : OrthonormalBasis I ℝ E) (x : E) :
    t x x x = ∑ j, ⟪b j,x⟫* ∑ k, ⟪b k,x⟫*t x (b j) (b k) := by
  simp_rw [linExpansion]
  exact (linExpansion ((t x).flip x) b x).symm

theorem continuousPure [FiniteDimensional ℝ E] (t : Tri E) (b : OrthonormalBasis I ℝ E) :
    Continuous (fun x => t x x x) := by
  simp_rw [pureExpand t b]
  apply continuous_finsetSum
  intro j _
  apply Continuous.mul (continuous_const.inner continuous_id)
  apply continuous_finsetSum
  intro k _
  exact Continuous.mul (continuous_const.inner continuous_id)
    (((t.flip (b j)).flip (b k)).continuous_of_finiteDimensional)

theorem topIf {t : Tri E} {y : E} (hy : ‖y‖=1) (hn : t y y y ≠ 0)
    (hh : ∀ z : E, ‖z‖=1 → (t z z z)^2 ≤ (t y y y)^2) :
    Top ((t y y y)⁻¹ • t) y := by
  refine ⟨hy,?_,?_⟩
  · simp only [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hn]
  intro v
  by_cases hv : v=0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  have h0 : ‖‖v‖⁻¹ • v‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have he := hh _ h0
  simp only [LinearMap.smul_apply,map_smul,smul_eq_mul] at he ⊢
  field_simp at he ⊢
  exact (div_le_iff₀ (sq_pos_of_ne_zero hn)).mpr he

theorem maximize [FiniteDimensional ℝ E] (t : Tri E) (b : OrthonormalBasis I ℝ E)
    {x : E} (hx : ‖x‖=1) (hn : t x x x ≠ 0) :
    ∃ y : E, t y y y ≠ 0 ∧ (t x x x)^2 ≤ (t y y y)^2 ∧ Top ((t y y y)⁻¹ • t) y := by
  have h0 (v : E) : v ∈ Metric.sphere (0 : E) 1 ↔ ‖v‖=1 := by
    rw [Metric.mem_sphere, dist_zero_right]
  obtain ⟨y,hy,he⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn ⟨x,(h0 x).mpr hx⟩
    ((continuousPure t b).pow 2).continuousOn
  have ht : ∀ z : E, ‖z‖=1 → (t z z z)^2 ≤ (t y y y)^2 := fun z hz => he ((h0 z).mpr hz)
  have hp : t y y y ≠ 0 := by
    have h := ht x hx
    intro hq
    nlinarith [sq_pos_of_ne_zero hn]
  exact ⟨y,hp,ht x hx,topIf ((h0 y).mp hy) hp ht⟩

end TriangleReturn
