import PoleBudget
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Group.Subgroup.Lattice

/-! A linear-algebraic form of the monodromy argument. -/
namespace PolePowers

variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]

structure NodeAction (K V G : Type*) [Field K] [AddCommGroup V] [Module K V] [Group G] where
  ρ : G →* (V ≃ₗ[K] V)
  nodes : Set G
  generate : Subgroup.closure nodes = ⊤
  conjugate : ∀ a ∈ nodes, ∀ b ∈ nodes, ∃ g, b*g = g*a
  rankOne : ∀ a ∈ nodes, ∀ x, ρ a x ≠ x →
    ∀ y, ∃ c : K, ρ a y - y = c • (ρ a x - x)
  pair : V ≃ₗ[K] (V →ₗ[K] K)
  preserve : ∀ g x y, pair (ρ g x) (ρ g y) = pair x y

namespace NodeAction
variable (r : NodeAction K V G)

theorem generators (x : V) (fixed : ∀ g ∈ r.nodes, r.ρ g x = x) :
    ∀ g, r.ρ g x = x := by
  intro g
  have mem : g ∈ Subgroup.closure r.nodes := r.generate.symm ▸ Subgroup.mem_top _
  induction mem using Subgroup.closure_induction with
  | mem a ha => exact fixed a ha
  | one => rw [map_one]; rfl
  | mul a b _ _ ia ib =>
    rw [map_mul]
    change r.ρ a (r.ρ b x) = x
    rw [ib, ia]
  | inv a _ ia =>
    calc
      r.ρ a⁻¹ x = r.ρ a⁻¹ (r.ρ a x) := congrArg (r.ρ a⁻¹) ia.symm
      _ = r.ρ (a⁻¹*a) x := by rw [map_mul]; rfl
      _ = x := by rw [inv_mul_cancel, map_one]; rfl

theorem images (P : Submodule K V) (x : V) (orbit : ∀ g, r.ρ g x ∈ P)
    (a : G) (ha : a ∈ r.nodes) (moves : r.ρ a x ≠ x) :
    ∀ b ∈ r.nodes, ∀ y, r.ρ b y - y ∈ P := by
  intro b hb y
  obtain ⟨g, eq⟩ := r.conjugate a ha b hb
  have h : r.ρ b (r.ρ g x) = r.ρ (g*a) x := by rw [← eq, map_mul]; rfl
  have ne : r.ρ b (r.ρ g x) ≠ r.ρ g x := by
    rw [h, map_mul]
    exact fun he ↦ moves ((r.ρ g).injective he)
  obtain ⟨c, hc⟩ := r.rankOne b hb _ ne y
  rw [hc, h]
  exact P.smul_mem _ (P.sub_mem (orbit _) (orbit _))

theorem invariantDual (φ : V →ₗ[K] K)
    (zero : ∀ b ∈ r.nodes, ∀ y, φ (r.ρ b y - y) = 0) :
    ∀ g, r.ρ g (r.pair.symm φ) = r.pair.symm φ := by
  apply r.generators
  intro b hb
  apply r.pair.injective
  ext y
  obtain ⟨u, rfl⟩ := (r.ρ b).surjective y
  rw [r.preserve, r.pair.apply_symm_apply]
  exact (sub_eq_zero.mp ((map_sub φ (r.ρ b u) u).symm.trans (zero b hb u))).symm

theorem force (P : Submodule K V) (x v : V)
    (orbit : ∀ g, r.ρ g x ∈ P) (out : v ∉ P)
    (orth : ∀ h, (∀ g, r.ρ g h = h) → r.pair h v = 0) :
    ∀ g, r.ρ g x = x := by
  apply r.generators
  intro a ha
  by_contra hn
  have incl := r.images P x orbit a ha hn
  obtain ⟨φ, hv, ker⟩ := Submodule.exists_le_ker_of_notMem out
  have fix := r.invariantDual φ (fun b hb y ↦ ker (incl b hb y))
  apply hv
  simpa using orth _ fix

end NodeAction
end PolePowers
