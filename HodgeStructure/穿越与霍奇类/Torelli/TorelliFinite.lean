import TorelliAction

noncomputable section
namespace Torelli
open LinearMap Module

variable {E P G : Type*} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup P] [Module ℚ P] [Group G]

variable (ρ : G →* (E ≃ₗ[ℚ] E)) (π : E →ₗ[ℚ] P)

def stabilizerOf (x : E) : Subgroup G where
  carrier := {g | ρ g x = x}
  one_mem' := move_one ρ x
  mul_mem' {g h} (hg : ρ g x = x) (hh : ρ h x = x) := by
    change ρ (g*h) x = x
    rw [move_mul,hh,hg]
  inv_mem' {g} (hg : ρ g x = x) := by
    change ρ g⁻¹ x = x
    apply (ρ g).injective
    rw [← move_mul,mul_inv_cancel,move_one,hg]

def Cosets (S : Set G) : Prop :=
  ∃ r : Finset G, ∀ g : G, ∃ a ∈ r, ∃ h ∈ Subgroup.closure S, g = a*h

theorem finite_motion (S : Set G) (hc : Cosets S) (x : E)
    (hs : ∀ g ∈ S, ρ g x = x) : (orbitOf ρ x).Finite := by
  obtain ⟨r,hr⟩ := hc
  have hw : Subgroup.closure S ≤ stabilizerOf ρ x :=
    by rw [Subgroup.closure_le]; exact fun g hg => hs g hg
  apply (r.finite_toSet.image (fun g => ρ g x)).subset
  rintro _ ⟨g,rfl⟩
  obtain ⟨a,ha,h,hh,rfl⟩ := hr g
  have he : ρ h x = x := hw hh
  exact ⟨a,ha,by change ρ a x = ρ (a*h) x; rw [move_mul,he]⟩

variable {V I : Type*} [AddCommGroup V] [Module ℚ V]

/-- Finite index is needed only for one set of lifts of a basis of
transvections, together with the translations in the kernel. -/
structure Selection (ρ : G →* (E ≃ₗ[ℚ] E)) (π : E →ₗ[ℚ] P)
    (I : Type*) (L : AddSubgroup (P →ₗ[ℚ] V)) where
  inc : V →ₗ[ℚ] E
  zero : ∀ v, π (inc v) = 0
  label : I → G
  scalar : I → Module.Dual ℚ V
  dir : I → E
  basis : Function.Surjective (fun v : V => fun i => scalar i v)
  moved : ∀ x, ∃ c : I → ℚ, ∀ i, ρ (label i) x - x = c i • dir i
  moved_inc : ∀ v i, ρ (label i) (inc v) - inc v = scalar i v • dir i
  extra : Set G
  action : ∀ g ∈ extra, ∃ u ∈ L, ∀ x, ρ g x - x = inc (u (π x))
  index : Cosets (Set.range label ∪ extra)

end Torelli
