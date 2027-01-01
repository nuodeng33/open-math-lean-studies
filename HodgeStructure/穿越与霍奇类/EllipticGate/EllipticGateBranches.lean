import EllipticGateSupport
open Set Filter Topology Module StructureCompetition SupportChoice
noncomputable section
namespace EllipticGate

variable {I H T B : Type} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  (s : System ℂ H I) (π : H →ₗ[ℂ] T) (m : B → Set I)

variable [TopologicalSpace B] [Finite I]

def decisive (p : Pts (response s π m)) : Prop :=
  ∀ b, out (response s π m) p ∈ response s π m b → m b = m (par (response s π m) p)

/-- For two nested distinct supports one can extend the smaller one
in a direction outside the larger. -/
def extensions : Prop := ∀ a b : B, m a ⊂ m b → ∃ c, m a ⊆ m c ∧ ¬ m c ⊆ m b

theorem cannot_gain (hc : closedHits m)
    (hker : ∀ i, full s i = LinearMap.ker π ⊓ joint s Set.univ)
    (hread : ∀ i, ∃ x ∈ reading s i, π x ≠ 0)
    {p : Pts (response s π m)} (hp : p ∈ openLocus (out (response s π m)))
    {b : B} (hb : out (response s π m) p ∈ response s π m b) :
    m b ⊆ m (par (response s π m) p) :=
  (recover_plan s π hker hread).mp
    (open_forces _ (upper_response s π m hc) hp hb)

theorem unique_open (hc : closedHits m) (he : extensions m)
    (hker : ∀ i, full s i = LinearMap.ker π ⊓ joint s Set.univ)
    (hread : ∀ i, ∃ x ∈ reading s i, π x ≠ 0)
    {p : Pts (response s π m)} (hp : p ∈ openLocus (out (response s π m))) :
    decisive s π m p := by
  intro b hb
  have hu {d : B} := cannot_gain s π m hc hker hread hp (b := d)
  refine Subset.antisymm (hu hb) ?_
  by_contra h
  obtain ⟨c,hc',hn⟩ := he _ _ ⟨hu hb,h⟩
  exact hn (hu (d := c) (growing s π hc' hb))

end EllipticGate
