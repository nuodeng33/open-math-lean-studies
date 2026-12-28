module

public import StructureCompetition.SignedGluing.LiftBounds

/-!
# A positive, locally bounded coefficient weight

SIGNED-GLUING.md §4. The weight depends only on uniform test and
lifting inequalities. Its definition never uses distance to the
seven-product cone.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def liftPrice (K δ M : ℝ) := max (M*M*K*K) (M/δ*K)

def prices (z : Code) : Set ℝ :=
  {c | ∃ (S : Set TrialSpace) (K δ M : ℝ), SmallRule S K δ ∧
    (∀ i, z.1 i ∈ S) ∧ LiftBound z K M ∧ c = liftPrice K δ M}

def weight (z : Code) := sInf (prices z)

variable {z : Code} {B : Set Code}

theorem prices_compact (hB : IsCompact B) (hr : ∀ x ∈ B, ready x) :
    ∃ c : ℝ, ∀ x ∈ B, c ∈ prices x := by
  obtain ⟨K,δ,h⟩ := both_rule hB hr
  obtain ⟨M,hm⟩ := lift_bound hB hr h.one
  exact ⟨_,fun x hx => ⟨_,K,δ,M,h,both_mem hx,hm x hx,rfl⟩⟩

theorem price_one : (1:ℝ) ∈ lowerBounds (prices z) := by
  rintro _ ⟨_,K,δ,M,h,_,g,rfl⟩
  have hm := one_le_mul_of_one_le_of_one_le g.one g.one
  have hk := one_le_mul_of_one_le_of_one_le hm h.one
  exact (one_le_mul_of_one_le_of_one_le hk h.one).trans (le_max_left _ _)

theorem ready.nonempty (h : ready z) : (prices z).Nonempty := by
  obtain ⟨c,hc⟩ := prices_compact (isCompact_singleton (x:=z)) (by simpa using h)
  exact ⟨c,hc _ (Set.mem_singleton z)⟩

theorem ready.positive (h : ready z) : 0 < weight z :=
  zero_lt_one.trans_le (le_csInf h.nonempty price_one)

theorem weight_compact (hB : IsCompact B) (hr : ∀ x ∈ B, ready x) :
    ∃ C : ℝ, ∀ x ∈ B, 0 < weight x ∧ weight x ≤ C := by
  obtain ⟨c,hc⟩ := prices_compact hB hr
  exact ⟨c,fun x hx => ⟨(hr x hx).positive,csInf_le ⟨1,price_one⟩ (hc x hx)⟩⟩

theorem ready.local_bound (h : ready z) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 z, 0 < weight x ∧ weight x ≤ C := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ready_open.mem_nhds h)
  obtain ⟨C,hc⟩ := weight_compact (isCompact_closedBall z r) (fun _ hx => hs hx)
  exact ⟨C,Filter.mem_of_superset (Metric.closedBall_mem_nhds z hr) (fun x hx => hc x hx)⟩

end
end StructureCompetition.SignedGluing
