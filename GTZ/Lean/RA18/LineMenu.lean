module

public import StructureCompetition.NormRobustness
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith

/-! For a finite spanning family of lines under a smooth norm, the
minimum menu size at which the error drops below one equals the rank.
The smooth-norm boundary and covering theorems are from the companion
formalization of Structural Competition in Computation. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open StructureCompetition Finset
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [Finite H] [Nonempty H]
    {v : H → E} {r j : ℕ}

def lines (v : H → E) (h : H) : Set E := (Submodule.span ℝ {v h} : Submodule ℝ E)

omit [FiniteDimensional ℝ E] [Nontrivial E] [Finite H] [Nonempty H] in
private theorem spans_lines (hv : Submodule.span ℝ (Set.range v) = ⊤) :
    Submodule.span ℝ (⋃ h, lines v h) = ⊤ := by
  apply top_unique
  rw [← hv]
  refine Submodule.span_mono ?_
  rintro _ ⟨i,rfl⟩
  exact Set.mem_iUnion.mpr ⟨i,Submodule.subset_span (Set.mem_singleton _)⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [Finite H] [Nonempty H] in
private theorem few_lines (hd : Module.finrank ℝ E = r) (T : Finset H) (ht : T.card < r) :
    Submodule.span ℝ (⋃ h ∈ T, lines v h) ≠ ⊤ := by
  intro he
  have htop : Submodule.span ℝ (Set.range fun h : T => v h.val) = ⊤ := by
    apply top_unique
    rw [← he]
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨h,hh,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range.mpr ⟨⟨h,hh⟩,rfl⟩))
  have hle := finrank_range_le_card (R := ℝ) (fun h : T => v h.val)
  change Module.finrank ℝ (Submodule.span ℝ (Set.range fun h : T => v h.val)) ≤ _ at hle
  rw [htop,finrank_top,hd,Fintype.card_coe] at hle
  exact ht.not_ge hle

theorem line_threshold_lower
    (hd : Module.finrank ℝ E = r) (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hs : ∀ x : E, x ≠ 0 → DifferentiableAt ℝ (fun y : E => ‖y‖) x)
    (hj : 1 ≤ j) (hlt : j < r) :
    W_inf (lines v) (Metric.sphere 0 1) < 1 ∧ W (lines v) (Metric.sphere 0 1) j = 1 :=
  smooth_norm_strict_advantage_of_span (lines v)
    (fun _ => Submodule.zero_mem _) (fun _ t _ _ hx => Submodule.smul_mem _ t hx)
    (fun _ _ hx => Submodule.neg_mem _ hx) hs hj (spans_lines hv)
    (fun T _ hT => few_lines hd T (hT.trans_lt hlt))


theorem line_threshold_upper
    (hd : Module.finrank ℝ E = r) (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hs : ∀ x : E, x ≠ 0 → DifferentiableAt ℝ (fun y : E => ‖y‖) x)
    (hj : 1 ≤ j) (hle : r ≤ j) :
    W (lines v) (Metric.sphere 0 1) j < 1 := by
  classical
  obtain ⟨K,f,hf,hspan,hi⟩ := exists_linearIndependent' ℝ v
  rw [hv] at hspan
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofInjective _ hf
  have hn : Nonempty K := Fintype.card_pos_iff.mp <| lt_of_lt_of_le
    (show 0 < Module.finrank ℝ (Submodule.span ℝ (Set.range (v ∘ f))) by
      rw [hspan,finrank_top]; exact Module.finrank_pos)
    (finrank_range_le_card (v ∘ f))
  have hc : Fintype.card K ≤ j := hi.fintype_card_le_finrank.trans (hd.le.trans hle)
  let L := lines (v ∘ f)
  let S := Metric.sphere (0:E) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have he : W_inf L S < 1 :=
    (boundary_smooth_norm_iff_span L (fun _ => Submodule.zero_mem _)
      (fun _ t _ _ hx => Submodule.smul_mem _ t hx)
      (fun _ _ hx => Submodule.neg_mem _ hx) hs).mpr (spans_lines hspan)
  obtain ⟨_,_,_,hmax⟩ := exists_max_infDist_globalClosure L hS hne
  let c := (W_inf L S + 1)/2
  have h₁ : W_inf L S < c := by unfold c;linarith
  have h₂ : c < 1 := by unfold c;linarith
  refine lt_of_le_of_lt ((W_le_iff_closed_nbhd_cover (lines v) hS hne hj c).mpr ?_) h₂
  refine ⟨univ.image f,univ_nonempty.image _,card_image_le.trans (by rwa [card_univ]),?_⟩
  intro x hx
  have hlt := (hmax x hx).trans_lt h₁
  rw [globalClosure,Metric.infDist_closure] at hlt
  obtain ⟨i⟩ := hn
  have hne' : (⋃ k, L k).Nonempty := ⟨0,Set.mem_iUnion.mpr ⟨i,Submodule.zero_mem _⟩⟩
  obtain ⟨y,hy,hxy⟩ := (Metric.infDist_lt_iff hne').mp hlt
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hy
  refine Set.mem_iUnion₂.mpr ⟨f k,mem_image_of_mem _ (mem_univ _),?_⟩
  change strategyErr (lines v) (f k) x ≤ c
  rw [strategyErr_eq_infDist_S]
  exact (Metric.infDist_le_dist_of_mem (show y ∈ lines v (f k) from hk)).trans hxy.le

theorem line_threshold
    (hd : Module.finrank ℝ E = r) (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hs : ∀ x : E, x ≠ 0 → DifferentiableAt ℝ (fun y : E => ‖y‖) x)
    (hj : 1 ≤ j) :
    (W (lines v) (Metric.sphere 0 1) j < 1 ↔ r ≤ j) ∧
    (j < r → W_inf (lines v) (Metric.sphere 0 1) < 1 ∧ W (lines v) (Metric.sphere 0 1) j = 1) := by
  refine ⟨⟨fun h => ?_,line_threshold_upper hd hv hs hj⟩,line_threshold_lower hd hv hs hj⟩
  by_contra! hh
  exact (line_threshold_lower hd hv hs hj hh).2.not_lt h

end RA18.Weight
