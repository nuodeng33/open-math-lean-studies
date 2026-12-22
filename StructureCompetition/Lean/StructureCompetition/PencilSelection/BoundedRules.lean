module

public import StructureCompetition.PencilSelection.LocalBounds

/-!
# Uniformly bounded choices on two open projective domains

PENCIL-SELECTION.md §3. Projective open sets are represented by
open cones in the punctured real plane. The functions and domains
are invariant under every nonzero scalar. A directed compactness
argument on the unit sphere gives one bound for both rules.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


structure BoundedRule (P : Prefix) (F G : ℝ[X]) (R B : ℝ)
    (U : Set Pair) (f : Pair → Selection) : Prop where
  opens : IsOpen U
  avoids : ∀ v ∈ U, v ≠ 0
  saturated : ∀ v ∈ U, ∀ k : ℝ, k ≠ 0 → k • v ∈ U
  homogeneous : HomogeneousRule f
  valid : ∀ v ∈ U, SelectsAt P F G R v (f v)
  regular : ∀ v ∈ U, AnalyticSelection f v
  bound : ∀ v ∈ U, WithinBound F G B (f v)

def TwoRules (P : Prefix) (F G : ℝ[X]) (R : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∃ (U : Bool → Set Pair) (f : Bool → Pair → Selection),
    (∀ i, BoundedRule P F G R B (U i) (f i)) ∧
    ∀ v : Pair, v ≠ 0 → ∃ i, v ∈ U i

variable {P : Prefix} {F G : ℝ[X]} {R : ℝ} {f : Pair → Selection}

theorem HomogeneousRule.bounded (h : HomogeneousRule f) (P : Prefix) (F G : ℝ[X]) (R B : ℝ) :
    BoundedRule P F G R B (ruleDomain P F G R B f) f :=
  ⟨ruleDomain_open _ _ _ _ _ _,fun _ hv => hv.1,
    fun _ hv _ hk => h.saturated hv hk,h,
    fun _ hv => hv.2.self_of_nhds.1,fun _ hv => hv.2.self_of_nhds.2.1,
    fun _ hv => hv.2.self_of_nhds.2.2⟩

theorem projective_unit {v : Pair} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ Metric.sphere (0:Pair) 1 := by
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem bound_both {g : Bool → Pair → Selection} (hh : ∀ i, HomogeneousRule (g i))
    (hc : ∀ v : Pair, v ≠ 0 → ∃ i, GoodNear P F G R id (g i) v) :
    TwoRules P F G R := by
  let V := fun B : ℝ => ⋃ i, ruleDomain P F G R B (g i)
  have ho (B : ℝ) : IsOpen (V B) := isOpen_iUnion fun _ => ruleDomain_open _ _ _ _ _ _
  have hm {a b : ℝ} (h : a ≤ b) : V a ⊆ V b :=
    Set.iUnion_mono fun _ => ruleDomain_mono h
  have hs : Metric.sphere (0:Pair) 1 ⊆ ⋃ B, V B := by
    intro v hv
    have hn : v ≠ 0 := by
      rw [Metric.mem_sphere,dist_zero_right] at hv
      exact norm_ne_zero_iff.mp (hv.symm ▸ one_ne_zero)
    obtain ⟨i,hi⟩ := hc v hn
    obtain ⟨B,_,hb⟩ := local_bound hn hi
    exact Set.mem_iUnion.mpr ⟨B,Set.mem_iUnion.mpr ⟨i,hb⟩⟩
  obtain ⟨b,hb⟩ := (isCompact_sphere _ _).elim_directed_cover V ho hs fun i j =>
    ⟨max i j,hm (le_max_left _ _),hm (le_max_right _ _)⟩
  let B := max b 1
  refine ⟨B,lt_of_lt_of_le one_pos (le_max_right _ _),
    fun i => ruleDomain P F G R B (g i),g,fun i => (hh i).bounded P F G R B,?_⟩
  intro v hv
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hm (le_max_left b 1) (hb (projective_unit hv)))
  have hn := norm_ne_zero_iff.mpr hv
  exact ⟨i,by simpa only [smul_inv_smul₀ hn] using (hh i).saturated hi hn⟩

theorem two_rules {D : Chart} {a b : ℝ} (hh : P.h ≠ 0)
    (ha : GoodRoot D P a) (hb : GoodRoot D P b) (hne : a ≠ b)
    (hi : GoodInfinity D P) (hr : Realizes P F G D) (R : ℝ) :
    TwoRules P F G R := by
  obtain ⟨_,hg,hc⟩ := homogeneous_rules hh ha hb hne hi hr R
  exact bound_both hg hc

end
end StructureCompetition.PencilSelection
