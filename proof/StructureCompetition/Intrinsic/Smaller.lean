module

public import StructureCompetition.Intrinsic.SlackCost

/-! A lift from a positive shell loses at least one active index. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Lift
open RealProjection SemiGeometry Metric Module
open scoped Classical
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ι : Type} {c : HeightRule E ι} {f : E → Y} {L : Set Y}

variable [Fintype ι] {J : Finset ι} {x v : E} {r R t : ℝ} {B N k m : ℕ}

omit [NormedSpace ℝ Y] in
lemma smaller (hf : far c J x R) (hv : v ∈ c.domain) (le : gap v x < R)
    (hp : 0 < infDist (f v) (centerSet c f J x R)) : active c v ⊂ J := by
  constructor
  · intro i hi
    by_contra bad
    exact (hf v le.le i bad).ne' (active_mem.mp hi)
  intro sub
  have inside : f v ∈ centerSet c f J x R := by
    refine ⟨v,⟨⟨le.le,fun i hi => ?_⟩,hv⟩,rfl⟩
    have eq := active_mem.mp (sub hi)
    exact ⟨eq,hv i eq⟩
  exact hp.ne' (infDist_zero_of_mem inside)

variable [FiniteDimensional ℝ Y]

lemma Data.shell_cost (D : Data c f L) (hf : far c J x R)
    (hn : (centerSet c f J x R).Nonempty) (hJ : J.card ≤ m+1)
    (old : Valid c f L k m) (ht : 0 < t) (hi : initial c f L J B N x r R t) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), secondTest c f L J B N k ((x,r,R),t,a) := by
  have compact : IsCompact (shell c f L J x r R B t) :=
    compact_level (D.compact_center hf le_rfl) hn D.closed t B _
  apply common_cost (P := fun y a => y ∈ f '' (buffer c J x R N k t a ∩ c.domain)) compact (show shell c f L J x r R B t ⊆ L from fun _ h => h.1)
  intro y hy
  obtain ⟨v,hv,rfl,le,h⟩ := hi y hy
  have lt := Finset.card_lt_card (smaller hf hv le (ht.trans_eq hy.2.1))
  exact (old v hv (by omega)).buffer le h

end Lift

end
end StructureCompetition.Intrinsic
