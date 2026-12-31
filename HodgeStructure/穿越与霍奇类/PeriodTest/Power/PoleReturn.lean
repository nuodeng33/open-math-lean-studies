import PoleOrbit

/-! The analytic implication and the geometric fixed-part identification
are explicit assumptions. No comparison theorem is encoded in this file. -/
namespace PolePowers

variable {K V G S : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Group G] [CommRing S] {p : Probe S}

/-- A single frame producing the infinite system and the invariant conclusion.
The orbit condition is an input about analytic continuation of the true periods. -/
theorem fixedFrame (u : Entry p) (scale : p.Scale) :
    ∃ f : Fin p.k → S, p.Cut (Set.range f) ∧
      (∀ x ∈ Set.range f, p.w x ≤ p.L) ∧
      ∀ (r : NodeAction K V G) (P : Submodule K V) (x v : V),
        ((∀ H ∈ Ideal.span (Set.range f) ^ 2, ∀ a, H ^ (a+1) ∈ p.E a) →
          ∀ g, r.ρ g x ∈ P) →
        v ∉ P →
        (∀ h, (∀ g, r.ρ g h = h) → r.pair h v = 0) →
        ∀ g, r.ρ g x = x := by
  obtain ⟨f, cut, bound, all⟩ := stableSubsystem u scale
  refine ⟨f, cut, bound, ?_⟩
  intro r P x v analytic out orth
  exact r.force P x v (analytic all) out orth

/-- A class with zero ambient projection can be read from the support alone.
Here proj is the map *onto the vanishing part*. -/
theorem projected (r : NodeAction K V G) (x : V) (A B : Submodule K V)
    (proj : V →ₗ[K] V) (base : proj x = x) (zero : A ≤ LinearMap.ker proj)
    (fixed : ∀ g, r.ρ g x = x)
    (support : ∀ h, (∀ g, r.ρ g h = h) → h ∈ A ⊔ B) :
    ∃ b ∈ B, proj b = x := by
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp (support _ fixed)
  refine ⟨b, hb, ?_⟩
  have h := congrArg proj e
  rw [map_add, LinearMap.mem_ker.mp (zero ha), zero_add, base] at h
  exact h

theorem supportFrame (u : Entry p) (scale : p.Scale) :
    ∃ f : Fin p.k → S, p.Cut (Set.range f) ∧
      (∀ x ∈ Set.range f, p.w x ≤ p.L) ∧
      ∀ (r : NodeAction K V G) (P A B : Submodule K V) (x v : V)
        (proj : V →ₗ[K] V),
        ((∀ H ∈ Ideal.span (Set.range f) ^ 2, ∀ a, H ^ (a+1) ∈ p.E a) →
          ∀ g, r.ρ g x ∈ P) →
        v ∉ P →
        (∀ h, h ∈ A ⊔ B → r.pair h v = 0) →
        (∀ h, (∀ g, r.ρ g h = h) → h ∈ A ⊔ B) →
        proj x = x → A ≤ LinearMap.ker proj → ∃ b ∈ B, proj b = x := by
  obtain ⟨f, cut, bound, fix⟩ := fixedFrame (K := K) (V := V) (G := G) u scale
  refine ⟨f, cut, bound, ?_⟩
  intro r P A B x v proj analytic out orth support base zero
  have fixed := fix r P x v analytic out (fun h hf ↦ orth h (support h hf))
  exact projected r x A B proj base zero fixed support

end PolePowers
