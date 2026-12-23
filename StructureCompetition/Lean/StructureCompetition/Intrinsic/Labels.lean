module

public import StructureCompetition.Intrinsic.LevelContact

/-! Constant labels on the finite pieces descend continuously across every point of contact. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Contact
open RealProjection SemiGeometry
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type} {c : HeightRule E ι} {S : Set E} {k : ℕ}

variable {Z : Type} [TopologicalSpace Z]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma finite_glue {α : Type} [Finite α] {g : E → Z} {D : Set E} (A : α → Set E)
    (cover : ∀ x ∈ D, ∃ i, x ∈ A i)
    (same : ∀ i, ∀ x ∈ D, ∀ y ∈ D, x ∈ closure (A i) → y ∈ A i → g y = g x) :
    ContinuousOn g D := by
  intro x hx
  have near : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ A i → x ∈ closure (A i) := by
    rw [eventually_all]
    intro i
    by_cases h : x ∈ closure (A i)
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy he
    exact False.elim (hy (subset_closure he))
  intro U hu
  change g ⁻¹' U ∈ 𝓝[D] x
  filter_upwards [self_mem_nhdsWithin,near.filter_mono nhdsWithin_le_nhds] with y hy hn
  obtain ⟨i,hi⟩ := cover y hy
  change g y ∈ U
  rw [same i x hx y hy (hn i hi) hi]
  exact mem_of_mem_nhds hu

variable [Finite ι]

def Descends (c : HeightRule E ι) (k : ℕ) :=
  ∀ (Z : Type) [TopologicalSpace Z] [TotallyDisconnectedSpace Z] [Nonempty Z],
    ∀ (T : Set (E × ℝ)), Represents c k T → ∀ g : E × ℝ → Z, ContinuousOn g T →
      ∃ f : E → Z, ContinuousOn f c.domain ∧ ∀ z ∈ T, g z = f z.1

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem label_descent {α : Type} [Finite α] (hk : 0 < k) (A : α → Set (E × ℝ))
    (cover : ∀ x ∈ c.domain, ∃ i, x ∈ Prod.fst '' A i)
    (sub : ∀ i, A i ⊆ layer c k) (conn : ∀ i, IsPreconnected (A i))
    (reach : ∀ i, Reaches c k (Prod.fst '' A i)) : Descends c k := by
  intro Z _ _ _ T h g hg
  choose t ht using fun x : E => show ∃ t : ℝ, x ∈ c.domain → (x,t) ∈ layer c k from by
    by_cases hx : x ∈ c.domain
    · obtain ⟨s,hs,he⟩ := c.exists_height k hk hx
      exact ⟨s,fun _ => ⟨hs,he⟩⟩
    exact ⟨0,fun h' => False.elim (hx h')⟩
  let f := fun x => g (x,t x)
  have eq : ∀ z ∈ T, g z = f z.1 := fun z hz =>
    h.constant hg hz (h.1 (ht _ (h.2 _ hz).1))
  refine ⟨f,finite_glue (fun i => Prod.fst '' A i) cover ?_,eq⟩
  rintro i x hx _ _ hcl ⟨a,ha,rfl⟩
  have sub' := (sub i).trans h.1
  exact (eq a (sub' ha)).symm.trans
    (h.limit hk hg sub' (conn i) (reach i) ha (h.1 (ht x hx)) hcl).symm

end Contact

end
end StructureCompetition.Intrinsic
