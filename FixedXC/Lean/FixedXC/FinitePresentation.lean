module

public import FixedXC.FacetList
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A bounded finite system has finitely many extreme points and is their
convex hull. The proof uses the active constraints to characterize vertices,
then the compact convex form of Krein–Milman. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Presented

variable {d n : ℕ} {P : Set (Point d)} {S : AffineSubspace ℝ (Point d)}
    {f : Fin n → Point d →ₗ[ℝ] ℝ} {b : Fin n → ℝ}

private theorem as_intersection (h : Presented P S f b) :
    P = (S : Set (Point d)) ∩ ⋂ i, {x | -b i ≤ f i x} := by
  ext x
  rw [h x]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  constructor <;> intro hi <;> linarith

theorem convex (h : Presented P S f b) : Convex ℝ P := by
  rw [as_intersection h]
  exact S.convex.inter (convex_iInter fun i ↦ convex_halfSpace_ge (f i).isLinear _)

theorem closed (h : Presented P S f b) : IsClosed P := by
  rw [as_intersection h]
  exact S.isClosed_of_finiteDimensional.inter
    (isClosed_iInter fun i ↦ isClosed_le continuous_const (f i).continuous_of_finiteDimensional)

private theorem small_step (u v : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, u i = 0 → v i = 0) :
    ∃ e : ℝ, 0 < e ∧ ∀ i, 0 ≤ u i + e * v i ∧ 0 ≤ u i - e * v i := by
  let B := ∑ i, |v i| / u i
  have hn (i : Fin n) : 0 ≤ |v i| / u i := div_nonneg (abs_nonneg _) (hu i)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ ↦ hn i)
  have hp := add_pos_of_nonneg_of_pos hB zero_lt_one
  refine ⟨(B + 1)⁻¹, inv_pos.mpr hp, fun i ↦ ?_⟩
  have hh : |(B + 1)⁻¹ * v i| ≤ u i := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp]
    rcases (hu i).eq_or_lt with hi | hi
    · rw [hv i hi.symm, ← hi, abs_zero, mul_zero]
    · have hsingle : |v i| / u i ≤ B :=
        Finset.single_le_sum (fun j _ ↦ hn j) (Finset.mem_univ i)
      exact (div_le_iff₀ hi).mp (hsingle.trans (le_add_of_nonneg_right zero_le_one))
  exact ⟨by linarith only [(abs_le.mp hh).1], sub_nonneg.mpr (abs_le.mp hh).2⟩

/-- A point can be moved a little in both directions along any line
preserving the equalities and its tight inequalities. -/
theorem move (h : Presented P S f b) {x y : Point d} (hx : x ∈ P) (hy : y ∈ P)
    (hz : ∀ i, f i x + b i = 0 → f i y + b i = 0) :
    ∃ a : ℝ, 0 < a ∧ x + a • (x - y) ∈ P ∧ x - a • (x - y) ∈ P := by
  obtain ⟨hxs, hp⟩ := (h x).mp hx
  have hys := ((h y).mp hy).1
  have hv (i) (hi : f i x + b i = 0) : f i (x-y) = 0 := by
    rw [map_sub]
    linarith only [hi, hz i hi]
  obtain ⟨a, ha, hm⟩ := small_step _ _ hp hv
  have hs (c : ℝ) : x + c • (x-y) ∈ S := by
    rw [add_comm]
    exact S.smul_vsub_vadd_mem c hxs hys hxs
  refine ⟨a, ha, (h _).mpr ⟨hs a, fun i ↦ ?_⟩, (h _).mpr ⟨?_, fun i ↦ ?_⟩⟩
  · rw [map_add, map_smul, smul_eq_mul]
    linarith only [(hm i).1]
  · simpa only [neg_smul, sub_eq_add_neg] using hs (-a)
  · rw [map_sub, map_smul, smul_eq_mul]
    linarith only [(hm i).2]

theorem extremePoints_finite (h : Presented P S f b) : (P.extremePoints ℝ).Finite := by
  let trace (x : Point d) := {i | f i x + b i = 0}
  have hi : Set.InjOn trace (P.extremePoints ℝ) := by
    intro x hx y hy he
    obtain ⟨hx', htx⟩ := h.convex.mem_extremePoints_iff_forall_add_sub.mp hx
    have hz (i) (hi : f i x + b i = 0) : f i y + b i = 0 := by
      change i ∈ trace y
      rw [← he]
      exact hi
    obtain ⟨a, ha, h₁, h₂⟩ := h.move hx' hy.1 hz
    exact sub_eq_zero.mp ((smul_eq_zero.mp (htx _ h₁ h₂)).resolve_left ha.ne')
  exact Set.Finite.of_injOn (Set.mapsTo_univ trace _) hi Set.finite_univ

theorem hull_extremePoints (h : Presented P S f b) (hb : Bornology.IsBounded P) :
    convexHull ℝ (P.extremePoints ℝ) = P := by
  have hc := Metric.isCompact_iff_isClosed_bounded.mpr ⟨h.closed, hb⟩
  have hk := closure_convexHull_extremePoints hc h.convex
  rwa [(h.extremePoints_finite.isCompact_convexHull ℝ).isClosed.closure_eq] at hk

/-- A bounded finite presentation gives a finite list of precisely the
extreme points. No assumption on the affine dimension is required. -/
theorem vertices (h : Presented P S f b) (hne : P.Nonempty) (hb : Bornology.IsBounded P) :
    ∃ (t : ℕ) (p : Fin t → Point d), 0 < t ∧ Function.Injective p ∧
      Set.range p = P.extremePoints ℝ ∧ convexHull ℝ (Set.range p) = P := by
  have hm := h.hull_extremePoints hb
  have hx : (P.extremePoints ℝ).Nonempty := convexHull_nonempty_iff.mp (hm.symm ▸ hne)
  let _ := h.extremePoints_finite.fintype
  let _ := hx.to_subtype
  let e := (Fintype.equivFin (P.extremePoints ℝ)).symm
  let p := Subtype.val ∘ e
  have he : Set.range p = P.extremePoints ℝ := by
    ext x
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (show p i ∈ P.extremePoints ℝ from (e i).property),
      fun hx ↦ ⟨e.symm ⟨x,hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩⟩
  exact ⟨_, p, Fintype.card_pos, Subtype.val_injective.comp e.injective,
    he, by rw [he, hm]⟩

end FixedXC.Presented
