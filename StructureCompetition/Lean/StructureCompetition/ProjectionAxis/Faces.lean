module

public import StructureCompetition.ProjectionAxis.FlagData

/-! Closed tests that are constant on equal supports descend to every face. -/
@[expose] public section
namespace StructureCompetition.ProjectionAxis
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked Triangulation
open scoped Classical
noncomputable section

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : I → Set (E × ℝ)} {n : ℕ}

variable {V : Type} [Fintype V] {x y : V → ℝ}

theorem close_face {S : Set (V → ℝ)} (closed : IsClosed S)
    (hx : normalized x) (hy : normalized y) (sub : support y ⊆ support x)
    (whole : ∀ z, normalized z → support z = support x → z ∈ S) : y ∈ S := by
  let f : ℝ → V → ℝ := fun t v => t*x v + (1-t)*y v
  have cont : Continuous f := by unfold f;fun_prop
  have included : Set.Ioo (0:ℝ) 1 ⊆ f ⁻¹' S := by
    intro t ht
    have left : 0 < t := ht.1
    have right := sub_pos.mpr ht.2
    apply whole (f t)
    · constructor
      · intro v
        exact add_nonneg (mul_nonneg left.le (hx.1 v)) (mul_nonneg right.le (hy.1 v))
      unfold f
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hx.2,hy.2]
      ring
    ext v
    change 0 < t*x v + (1-t)*y v ↔ 0 < x v
    constructor
    · intro pos
      by_contra bad
      have xz := le_antisymm (not_lt.mp bad) (hx.1 v)
      have yz := le_antisymm (not_lt.mp (show ¬ 0 < y v from fun e => bad (sub e))) (hy.1 v)
      simp [xz,yz] at pos
    intro pos
    exact add_pos_of_pos_of_nonneg (mul_pos left pos) (mul_nonneg right.le (hy.1 v))
  have mem : (0:ℝ) ∈ closure (Set.Ioo (0:ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl,zero_le_one⟩
  have h : f 0 ∈ S := closure_minimal included (closed.preimage cont) mem
  have eq : f 0 = y := by funext v;simp [f]
  rwa [eq] at h

variable [PartialOrder V] {b : Bands D n} (r : BaseFlags b V)

theorem BaseFlags.same_support (hx : x ∈ r.K) (hy : y ∈ r.K)
    (eq : support x = support y) : SameTests b.tests (r.g x) (r.g y) := by
  obtain ⟨v,hv⟩ := r.greatest x hx
  exact r.marks x hx y hy v hv (eq ▸ hv)

theorem BaseFlags.wall_eq (hx : x ∈ r.K) (i j : Fin (n+1)) :
    b.wall i (r.g x) = b.wall j (r.g x) ↔
      ∀ v ∈ support x, b.wall i (r.g (vertex v)) = b.wall j (r.g (vertex v)) := by
  constructor
  · intro eq v hv
    let W := {a | b.wall i a = b.wall j a}
    have closed : IsClosed W := isClosed_eq (b.continuous i) (b.continuous j)
    have hc := r.continuous.preimage_isClosed_of_isClosed r.compact.isClosed closed
    have sub : support (vertex v) ⊆ support x := by
      rw [support_vertex]
      exact singleton_subset_iff.mpr hv
    have all (z : V → ℝ) (hn : normalized z) (he : support z = support x) :
        z ∈ r.K ∩ r.g ⁻¹' W := by
      have hz := r.faces x hx z hn he.subset
      exact ⟨hz,(b.equal _ (r.mem_base hx) _ (r.mem_base hz)
        (r.same_support hx hz he.symm) i j).mp eq⟩
    exact (close_face hc (r.simplex x hx) (vertex_normalized v) sub all).2
  intro all
  obtain ⟨v,hv⟩ := r.greatest x hx
  have mem := r.vertex_mem hx hv.1
  have tests := r.marks x hx _ mem v hv (greatest_vertex _)
  exact (b.equal _ (r.mem_base hx) _ (r.mem_base mem) tests i j).mpr (all v hv.1)

end
end StructureCompetition.ProjectionAxis
