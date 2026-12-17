module

public import MAISO2Fibers

@[expose] public section

/-! The strict success neighborhoods form an open cover of the compact
space of policies. A finite family of scalar tests controls that cover.
No continuity of a policy in the task is used. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

variable {Q : Type}

open scoped Uniformity

theorem control {A : Type} {U : A → Set (Policy Q)} (ho : ∀ a, IsOpen (U a))
    (hc : univ ⊆ ⋃ a, U a) :
    ∃ (s : Finset Q) (d : Q → ℝ), (∀ q ∈ s, 0 < d q) ∧
    ∀ z : Policy Q, ∃ a, ∀ π, (∀ q ∈ s, dist (z q) (π q) < d q) → π ∈ U a := by
  obtain ⟨V,hV,h⟩ := lebesgue_number_lemma isCompact_univ ho hc
  change V ∈ 𝓤 (Q → Coin) at hV
  rw [Pi.uniformity] at hV
  have hb := Filter.HasBasis.iInf' (fun q : Q =>
    (@Metric.uniformity_basis_dist Coin _).comap (fun a : Policy Q × Policy Q => (a.1 q,a.2 q)))
  obtain ⟨⟨s,d⟩,⟨hs,hd⟩,hsub⟩ := hb.mem_iff.mp hV
  refine ⟨hs.toFinset,d,fun q hq => hd q (hs.mem_toFinset.mp hq),?_⟩
  intro z
  obtain ⟨a,ha⟩ := h z (mem_univ z)
  refine ⟨a,?_⟩
  intro π hp
  apply ha
  apply hsub
  refine mem_iInter₂.mpr (fun q hq => ?_)
  change dist (π q) (z q) < d q
  simpa only [dist_comm (π q) (z q)] using hp q (hs.mem_toFinset.mpr hq)

variable {S : Law Q K}

def values (S : Law Q K) :=
  {t : ℝ | ∃ C : Family K, active C ∧ small C ∧ (∃ π, C ≤ fiber S π) ∧ radius C = t}

def floorValue (S : Law Q K) := sSup (values S)

theorem radius_score {C : Family K} (hc : ∀ i, IsCompact (C i)) (ha : active C) :
    radius C = score C := (ambient hc ha).1.csInf_eq

theorem floor_max [Nonempty G] (hs : ∀ i, IsClosed (S i)) (ha : viable S) :
    IsGreatest (values S) (floorValue S) ∧
    (∀ π, score (fiber S π) ≤ floorValue S) ∧ 0 ≤ floorValue S := by
  obtain ⟨w,hw,hmax⟩ := max_active hs ha
  obtain ⟨C,hC,ht,hac,he⟩ := thin (slice_compact hs w) hw
  have hg : IsGreatest (values S) (score (fiber S w)) := by
    refine ⟨⟨C,hac,ht,⟨w,hC⟩,(radius_score (small_compact ht) hac).trans he⟩,?_⟩
    rintro t ⟨D,hd,hsm,⟨π,hπ⟩,rfl⟩
    rw [radius_score (small_compact hsm) hd]
    obtain ⟨μ,hμ⟩ := all_upper (slice_compact hs π)
    exact le_trans (safe_lower (small_compact hsm) hd (safe_E D μ)
      (fun i x hx => hμ i x (hπ i hx))) (hmax π)
  rw [floorValue,hg.csSup_eq]
  exact ⟨hg,hmax,score_nn (slice_compact hs w)⟩

theorem budget_lower [Nonempty G] (hs : ∀ i, IsClosed (S i)) (ha : viable S)
    {ζ : ℝ} (hz : ζ ∈ Ico (0:ℝ) (1/2)) (N : ℕ) :
    floorValue S ≤ R S ζ N := by
  obtain ⟨C,hc,hsm,⟨π,hπ⟩,he⟩ := (floor_max hs ha).1.1
  rw [← he,radius_score (small_compact hsm) hc]
  exact common_lower hz N (small_compact hsm) hc hπ

theorem finite_tests [Nonempty G] (hs : ∀ i, IsClosed (S i)) (ha : viable S)
    {t : ℝ} (ht : floorValue S < t) :
    ∃ (s : Finset Q) (d : Q → ℝ), (∀ q ∈ s, 0 < d q) ∧
    ∀ z : Policy Q, ∃ μ : Randomized K, ∀ π : Policy Q,
      (∀ q ∈ s, dist (z q) (π q) < d q) → ∀ i x, (π,x) ∈ S i → E μ i x < t := by
  have hc : univ ⊆ ⋃ μ, tube S t μ := by
    intro π _
    obtain ⟨μ,hμ⟩ := all_upper (slice_compact hs π)
    exact mem_iUnion.mpr ⟨μ,fun i x hx =>
      lt_of_le_of_lt ((hμ i x hx).trans ((floor_max hs ha).2.1 π)) ht⟩
  exact control (tube_open hs t) hc

#print axioms floor_max
#print axioms budget_lower
#print axioms finite_tests

end
end MAIS.O2.Radius
