module

public import FixedXC.BoundedGraph
public import FixedXC.SlackBalance
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! An arbitrary bounded nonempty affine slice given by finitely many
inequalities can be lifted from its slack values on the whole slice. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC

variable {d n r : ℕ}

/-- All points of the set are used as columns. The row count is the number of
inequalities in the given presentation. -/
def slacks (P : Set (Point d)) (f : Fin n → Point d →ₗ[ℝ] ℝ) (b : Fin n → ℝ)
    (i : Fin n) (x : P) : ℝ := f i x.val + b i

/-- A presentation allows an arbitrary affine subspace, with no charge for
its defining equations. Inequalities may be redundant. -/
def Presented (P : Set (Point d)) (S : AffineSubspace ℝ (Point d))
    (f : Fin n → Point d →ₗ[ℝ] ℝ) (b : Fin n → ℝ) : Prop :=
  ∀ x, x ∈ P ↔ x ∈ S ∧ ∀ i, 0 ≤ f i x + b i

namespace Graph

variable {P : Set (Point d)} {S : AffineSubspace ℝ (Point d)}
  {f : Fin n → Point d →ₗ[ℝ] ℝ} {b : Fin n → ℝ}

/-- An identity between an affine test and a linear readout holds on the
affine span of all encoded points as soon as it holds at every sample. -/
private theorem test_at_span (c : P → Fin r → ℝ) (l : Point d →ₗ[ℝ] ℝ) (a : ℝ)
    (u : Fin r → ℝ) (h : ∀ x : P, l x.val + a = ∑ k, u k * c x k)
    (z : Space d r) (hz : z ∈ affineSpan ℝ (Set.range (lift c))) :
    l (base d r z) + a = ∑ k, u k * extra d r z k := by
  let F := (l.comp (base d r)).toAffineMap + AffineMap.const ℝ _ a
  let G : Space d r →ₗ[ℝ] ℝ :=
    (∑ k : Fin r, u k • (LinearMap.proj k : (Fin r → ℝ) →ₗ[ℝ] ℝ)).comp (extra d r)
  have hg (w) : G w = ∑ k, u k * extra d r w k := by simp [G]
  have he : Set.EqOn F G.toAffineMap (Set.range (lift c)) := by
    rintro _ ⟨x, rfl⟩
    change l (base d r (lift c x)) + a = G (lift c x)
    rw [hg, base_lift, extra_lift, h]
  rw [← hg]
  exact AffineMap.eqOn_affineSpan he hz

private theorem base_in_space (h : Presented P S f b) (c : P → Fin r → ℝ)
    (z : Space d r) (hz : z ∈ affineSpan ℝ (Set.range (lift c))) :
    base d r z ∈ S := by
  have hs : affineSpan ℝ (Set.range (lift c)) ≤ S.comap (base d r).toAffineMap := by
    apply affineSpan_le.mpr
    rintro _ ⟨x, rfl⟩
    change base d r (lift c x) ∈ S
    rw [base_lift]
    exact ((h _).mp x.property).1
  exact hs hz

end Graph

open Graph

/-- A nonnegative factorization of the slack of a bounded affine slice gives
a bounded extended formulation of the same size. The lifted coordinates sum
to a continuous affine function of the projected point. -/
theorem formulation_of_slack_width {P : Set (Point d)} {S : AffineSubspace ℝ (Point d)}
    {f : Fin n → Point d →ₗ[ℝ] ℝ} {b : Fin n → ℝ} (hne : P.Nonempty)
    (hb : Bornology.IsBounded P) (h : Presented P S f b) (hw : Width (slacks P f b) r) :
    HasExtendedFormulation P r := by
  obtain ⟨U, c, hu, hc, he, hs⟩ := balance_coefficients hw
  let g := ∑ i, f i
  let a := ∑ i, b i
  have ht (x : P) : g x.val + a = ∑ k, (1 : ℝ) * c x k := by
    simpa only [slacks, g, a, LinearMap.sum_apply, Finset.sum_add_distrib, one_mul] using hs x
  refine Graph.extension hne hb c hc
    (F := fun x ↦ g x + a) ((g.continuous_of_finiteDimensional).add continuous_const) ?_
  intro z hz hz₀
  refine ⟨(h _).mpr ⟨base_in_space h c z hz, fun i ↦ ?_⟩, ?_⟩
  · rw [test_at_span c (f i) (b i) (U i) (he i) z hz]
    exact Finset.sum_nonneg (fun k _ ↦ mul_nonneg (hu i k) (hz₀ k))
  · simpa only [one_mul] using (test_at_span c g a (fun _ ↦ 1) ht z hz).symm

/-- Interchanging the roles of the ambient coordinates and the tests gives
a signed factor of inner dimension `d+1` on the inequality index. -/
theorem slack_coordinates (P : Set (Point d)) (f : Fin n → Point d →ₗ[ℝ] ℝ)
    (b : Fin n → ℝ) :
    ∃ B : Fin n → Fin (d+1) → ℝ, ∀ x : P, ∃ c : Fin (d+1) → ℝ,
      ∀ i, slacks P f b i x = ∑ k, B i k * c k := by
  let E := EuclideanSpace.basisFun (Fin d) ℝ
  refine ⟨fun i ↦ Fin.cons (b i) (fun k ↦ f i (E k)), fun x ↦
    ⟨Fin.cons 1 (fun k ↦ x.val k), fun i ↦ ?_⟩⟩
  have he : f i x.val = ∑ k, x.val k * f i (E k) := by
    have h := congrArg (f i) (E.sum_repr x.val).symm
    simpa only [map_sum, map_smul, smul_eq_mul, E, EuclideanSpace.basisFun_repr] using h
  rw [Fin.sum_univ_succ]
  simp only [slacks, he, Fin.cons_zero, Fin.cons_succ, mul_one, add_comm, mul_comm]

end FixedXC
