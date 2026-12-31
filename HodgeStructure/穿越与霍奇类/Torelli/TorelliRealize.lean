import TorelliFinite

noncomputable section
namespace Torelli

open LinearMap Module

variable {E P G : Type*} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup P] [Module ℚ P] [Group G]

variable {ρ : G →* (E ≃ₗ[ℚ] E)} {π : E →ₗ[ℚ] P}
  {V I ι : Type*} [AddCommGroup V] [Module ℚ V]
  {L : AddSubgroup (P →ₗ[ℚ] V)}

theorem correct_generator (s : Selection ρ π I L) (x : E) :
    ∃ y, π y = π x ∧ ∀ i, ρ (s.label i) y = y := by
  obtain ⟨c,hc⟩ := s.moved x
  obtain ⟨v,hv⟩ := s.basis c
  refine ⟨x - s.inc v,by rw [map_sub,s.zero,sub_zero],?_⟩
  intro i
  have hvi : s.scalar i v = c i := congrFun hv i
  have hu := s.moved_inc v i
  rw [hvi,← hc i] at hu
  rw [map_sub]
  apply sub_eq_zero.mp
  calc
    _ = (ρ (s.label i) x - x) - (ρ (s.label i) (s.inc v) - s.inc v) := by abel
    _ = 0 := by rw [hu,sub_self]

theorem no_blind_input (s : Selection ρ π I L)
    (survives : ∀ x, (∀ g, ρ g x = x) → x = 0)
    (trivial : ∀ g x, π (ρ g x) = π x)
    (onto : Function.Surjective π)
    (p : P) (kill : ∀ a ∈ L, a p = 0) : p = 0 := by
  obtain ⟨x,rfl⟩ := onto p
  obtain ⟨y,hy,hfix⟩ := correct_generator s x
  rw [← hy]
  apply orbit_zero ρ π survives trivial
  apply finite_motion ρ _ s.index
  rintro g (⟨i,rfl⟩ | hg)
  · exact hfix i
  · obtain ⟨a,ha,h⟩ := s.action g hg
    exact sub_eq_zero.mp (by rw [h y,hy,kill a ha,map_zero])

variable [Module.Finite ℚ P] [Module.Finite ℚ V] {v : ι → V} {φ : ι → Module.Dual ℚ V}

/-- From a finite-index selection and connected sphere graph to an
actual positive integer multiple of every specified matrix. -/
theorem build (s : Selection ρ π I L)
    (survives : ∀ x, (∀ g, ρ g x = x) → x = 0)
    (trivial : ∀ g x, π (ρ g x) = π x)
    (onto : Function.Surjective π)
    (invariant : ∀ i, ∀ a ∈ L, (LinearMap.id + (φ i).smulRight (v i)).comp a ∈ L)
    (connect : ∀ i j, Relation.ReflTransGen (linked v φ) i j)
    (hv : Submodule.span ℚ (Set.range v) = ⊤)
    (hp : ∀ y : V, (∀ i, φ i y = 0) → y = 0)
    (a : P →ₗ[ℚ] V) : ∃ k : ℕ, 0 < k ∧ k • a ∈ L :=
  actual invariant connect hv hp (no_blind_input s survives trivial onto) a

end Torelli
