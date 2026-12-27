module

public import RA18.SparseShearSecond
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! A nonzero common shear for each admissible partition of the active selections. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Shear
open Matrix Finset Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A B : Matrix ι (Fin r) ℝ} {w v b : ι → ℝ} {h x : Fin r → ℝ} {S : Finset ι}

private theorem perpendicular {κ : Type} [Fintype κ]
    (M : κ → ι → ℝ) (hc : Fintype.card κ < Fintype.card ι) :
    ∃ b : ι → ℝ, b ≠ 0 ∧ ∀ k, b ⬝ᵥ M k = 0 := by
  let C := Matrix.of M
  by_contra! hn
  have hi : Function.Injective C.mulVecLin := by
    apply (injective_iff_map_eq_zero C.mulVecLin).mpr
    intro b he
    by_contra h
    obtain ⟨k,hk⟩ := hn b h
    rw [dotProduct_comm] at hk
    exact hk (congrFun he k)
  have hv := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,Module.finrank_pi] at hv
  exact hc.not_ge hv

theorem partition [DecidableEq ι] (hm : Minimum A w) (T : Finset (Finset ι))
    (hT : T ⊆ tightSets A w) (hr : T.card < r)
    (hn : (tightSets A w \ T).card < Fintype.card ι) :
    ∃ (b : ι → ℝ) (h : Fin r → ℝ), b ≠ 0 ∧ h ≠ 0 ∧
      ∀ k : ℝ, (∀ S ∈ tightSets A w \ T, Control A w b S k) → Split A w b h k := by
  let X := fun S : T => pickNull hm ⟨S.val,hT S.property⟩
  let U := tightSets A w \ T
  let Y := fun (S : U) (i : ι) =>
    if i ∈ S.val then (A *ᵥ pickNull hm ⟨S.val,(mem_sdiff.mp S.property).1⟩) i else 0
  obtain ⟨h,hh,hx⟩ := perpendicular X (by simpa only [Fintype.card_coe,Fintype.card_fin] using hr)
  obtain ⟨b,hb,hy⟩ := perpendicular Y (by simpa only [Fintype.card_coe] using hn)
  refine ⟨b,h,hb,hh,fun k hk S hS => ?_⟩
  obtain ⟨hz,hg⟩ := pickNull_ok hm ⟨S,hS⟩
  refine ⟨_,hz,hg,?_⟩
  by_cases hs : S ∈ T
  · exact Or.inl (hx ⟨S,hs⟩)
  refine Or.inr ⟨?_,hk _ (mem_sdiff.mpr ⟨hS,hs⟩)⟩
  have ht := hy ⟨S,mem_sdiff.mpr ⟨hS,hs⟩⟩
  simpa only [Y,dotProduct,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter] using ht

/-- Seven contacts on six labels give one test for each pair of contacts.
The bound holds simultaneously for all choices of the covariance reduction
that are justified by the interpolated costs on the other five triples. -/
theorem seven {A : Frame 6 3} {w : Fin 6 → ℝ} (hm : Minimum A w)
    (hi : LinearIndependent ℝ (moment A)) (hc : (tightSets A w).card = 7)
    (T : Finset (Finset (Fin 6))) (hT : T ⊆ tightSets A w) (ht : T.card = 2) :
    ∃ (b : Fin 6 → ℝ) (h : Fin 3 → ℝ), b ≠ 0 ∧ h ≠ 0 ∧
      ∃ C : Coordinates A b h, (∑ i, (C.L *ᵥ w) i) = 0 ∧
      ∀ k : ℝ, (∀ S ∈ tightSets A w \ T, Control A w b S k) →
        Split A w b h k ∧
        0 ≤ ∑ i, ((C.L *ᵥ (C.L *ᵥ w)) i - (C.Q *ᵥ w) i - k * C.R i) := by
  obtain ⟨b,h,hb,hh,hs⟩ := partition hm T hT (by omega)
    (by rw [card_sdiff_of_subset hT,hc,ht,Fintype.card_fin];decide)
  obtain ⟨C⟩ := coordinates hi (by decide) b h
  have h0 : Split A w b h 0 := hs 0 fun S hS =>
    floor hm (mem_sdiff.mp hS).1 (sum_nonneg fun i _ => mul_nonneg (hm.pos i).le (sq_nonneg _))
  refine ⟨b,h,hb,hh,C,(C.necessary h0 hm).1,fun k hk => ?_⟩
  exact ⟨hs k hk,(C.necessary (hs k hk) hm).2⟩

end RA18.Weight.Shear
