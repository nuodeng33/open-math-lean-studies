module

public import FixedXC.SpatialOrder
public import PolygonXC.Chain
public import PolygonXC.GlobalColumns
public import FixedXC.RankReduction
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Dimension.Free

/-!
The planar dictionary argument from PolygonXC.Rank and PolygonXC.Planar
for signed rank-three factors with arbitrary column types. A finite
choice of tests suffices for the normalizing affine section even when
the entire family is infinite.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedXC.Spatial

open PolygonXC Module
variable {n : ℕ} {J : Type}

/-- Parametrize a vector space of dimension at most two. -/
private theorem two_span {V : Type} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (h : finrank ℝ V ≤ 2) :
    ∃ u v : V, ∀ w : V, ∃ x y : ℝ, w = x • u + y • v := by
  have hl : finrank ℝ V ≤ finrank ℝ (Fin 2 → ℝ) := by simpa using h
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp hl
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨g ![1,0], g ![0,1], fun w ↦ ⟨f w 0, f w 1, ?_⟩⟩
  have e : f w = (f w 0) • (![1,0] : Fin 2 → ℝ) + (f w 1) • (![0,1] : Fin 2 → ℝ) := by
    funext i
    fin_cases i <;> simp
  have t := LinearMap.congr_fun hg w
  rw [LinearMap.comp_apply, e, map_add, map_smul, map_smul, LinearMap.id_apply] at t
  exact t.symm

private theorem aggregate (v : Fin n → Row 3) (F : J → Row 3 →ₗ[ℝ] ℝ)
    (hnn : ∀ i j, 0 ≤ F j (v i)) :
    ∃ H : Row 3 →ₗ[ℝ] ℝ, (∀ i, 0 ≤ H (v i)) ∧
      ∀ i, H (v i) = 0 → ∀ j, F j (v i) = 0 := by
  classical
  have one (i) : ∃ h : Row 3 →ₗ[ℝ] ℝ, (∀ k, 0 ≤ h (v k)) ∧
      (h (v i) = 0 → ∀ j, F j (v i) = 0) := by
    by_cases h : ∀ j, F j (v i) = 0
    · exact ⟨0,fun _ ↦ le_rfl,fun _ ↦ h⟩
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact ⟨F j,fun k ↦ hnn k j,fun h ↦ (hj h).elim⟩
  choose h hp hz using one
  refine ⟨∑ i, h i, ?_, ?_⟩
  · intro i
    rw [LinearMap.sum_apply]
    exact Finset.sum_nonneg fun j _ ↦ hp j i
  intro i hi
  rw [LinearMap.sum_apply] at hi
  exact hz i ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hp j i)).mp hi i (Finset.mem_univ i))

/-- A common nonnegative dictionary for tests on vectors in rank three. -/
theorem three_width (hn : 0 < n) (v : Fin n → Row 3)
    (F : J → Row 3 →ₗ[ℝ] ℝ) (hnn : ∀ i j, 0 ≤ F j (v i)) :
    ∃ r : ℕ, (r : ℝ) ≤ 168 * Real.sqrt n + 5 ∧ Width (fun i j ↦ F j (v i)) r := by
  classical
  obtain ⟨H,hp,hz⟩ := aggregate v F hnn
  by_cases hall : ∀ i, H (v i) = 0
  · refine ⟨0, by rw [Nat.cast_zero]; positivity, fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun j ↦
      ⟨0, fun _ ↦ le_rfl, fun i ↦ ?_⟩⟩
    simp [hz i (hall i)]
  push Not at hall
  obtain ⟨t, ht⟩ := hall
  have sur : Function.Surjective H := by
    intro c
    refine ⟨(c / H (v t)) • v t, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ ht]
  have hker : finrank ℝ H.ker ≤ 2 := by
    have h := H.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur, finrank_top, Module.finrank_self] at h
    simp only [Row, finrank_pi, Fintype.card_fin] at h
    change 1 + finrank ℝ H.ker = 3 at h
    omega
  obtain ⟨a,b,hab⟩ := two_span hker
  let g (i) := if H (v i) = 0 then t else i
  let w i := (H (v (g i)))⁻¹ • v (g i)
  have hgp (i) : 0 < H (v (g i)) := by
    unfold g
    split
    · exact lt_of_le_of_ne (hp _) (Ne.symm ht)
    · next h => exact lt_of_le_of_ne (hp _) (Ne.symm h)
  have hw (i) : H (w i) = 1 := by
    unfold w
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hgp i).ne']
  have dif (i) : w i - w t ∈ H.ker := by
    rw [LinearMap.mem_ker, map_sub, hw, hw, sub_self]
  choose x y hxy using fun i ↦ hab ⟨_,dif i⟩
  obtain ⟨r,U,hr,hU,rep⟩ := affineWidth_of_chainBound (by norm_num) Blocks.chain_bound hn x y
  refine ⟨r, by linarith, fun i k ↦ H (v i) * U i k,
    fun i k ↦ mul_nonneg (hp i) (hU i k), fun j ↦ ?_⟩
  have agree (i) : F j a.val * x i + F j b.val * y i + F j (w t) = F j (w i) := by
    have hh := congrArg (fun z : H.ker ↦ F j z.val) (hxy i)
    change F j (w i - w t) = F j (x i • a.val + y i • b.val) at hh
    simp only [map_sub, map_add, map_smul, smul_eq_mul] at hh
    linarith
  obtain ⟨c,hc,he⟩ := rep (F j a.val) (F j b.val) (F j (w t)) (by
    intro i
    rw [agree]
    exact (show 0 ≤ F j ((H (v (g i)))⁻¹ • v (g i)) by
      rw [map_smul, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (hgp i).le) (hnn _ _)))
  refine ⟨c,hc,fun i ↦ ?_⟩
  simp only [mul_assoc, ← Finset.mul_sum, ← he, agree]
  by_cases hi : H (v i) = 0
  · rw [hz i hi, hi, zero_mul]
  unfold w
  rw [map_smul, smul_eq_mul, show g i = i by simp [g,hi], ← mul_assoc,
    mul_inv_cancel₀ hi, one_mul]


/-- The uniform rank-three bound, with no finiteness assumption on columns. -/
theorem width_of_rank (hn : 0 < n) (M : Matrix (Fin n) J ℝ)
    (hnn : ∀ i j, 0 ≤ M i j) (h : M.rank ≤ 3) :
    ∃ r : ℕ, (r : ℝ) ≤ 168 * Real.sqrt n + 5 ∧ Width M r := by
  obtain ⟨v, hv⟩ := factor_of_rank_le M h
  choose c hc using hv
  let f (j : J) : Row 3 →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ z ⬝ᵥ c j
      map_add' := fun _ _ ↦ add_dotProduct _ _ _
      map_smul' := fun a z ↦ smul_dotProduct a z _ }
  have he : (fun i j ↦ f j (v i)) = (fun i j ↦ M i j) :=
    funext fun i ↦ funext fun j ↦ (hc j i).symm
  have hnn' (i j) : 0 ≤ f j (v i) := by
    change 0 ≤ (fun i j ↦ f j (v i)) i j
    rw [he]
    exact hnn i j
  obtain ⟨r,hr,hw⟩ := three_width hn v f hnn'
  rw [he] at hw
  exact ⟨r,hr,hw⟩

end FixedXC.Spatial
