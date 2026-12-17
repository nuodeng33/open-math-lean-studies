module

public import MAISO2Plan

@[expose] public section

/-! Closed compatibility relations over an arbitrary parameter space.
The center's domain of strict success is open by the tube lemma.
In particular score has a true maximum, even when represented graphs vanish. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology NNReal
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

variable {Q : Type}

omit [Fintype G] in
theorem E_continuous (μ : Randomized K) (i : G) : Continuous (E μ i) := by
  letI := μ.property
  have h (x y : Table (K i)) : E μ i x ≤ E μ i y + dist x y := by
    have hpt (a : Report K) : cost i x a ≤ cost i y a + dist x y := by
      unfold cost
      split
      · rw [dist_comm x y]
        exact dist_triangle _ _ _
      · exact le_add_of_nonneg_right dist_nonneg
    have s := integral_mono (cost_int μ i x)
      ((cost_int μ i y).add (integrable_const (dist x y))) hpt
    simp only [Pi.add_apply] at s
    rw [integral_add (cost_int μ i y) (integrable_const (dist x y))] at s
    simpa [E] using s
  suffices LipschitzWith 1 (E μ i) from this.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_sub_le_iff]
  constructor <;> linarith [h x y,h y x,dist_comm x y]

abbrev Relation (Z : Type) (K : G → Type) := ∀ i, Set (Z × Table (K i))
def slice {Z : Type} (S : Relation Z K) (z : Z) : Family K := fun i => {x | (z,x) ∈ S i}
def tube {Z : Type} (S : Relation Z K) (t : ℝ) (μ : Randomized K) :=
  {z | ∀ i, ∀ x ∈ slice S z i, E μ i x < t}

variable {Z : Type} [TopologicalSpace Z] {S : Relation Z K}

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem slice_compact (hs : ∀ i, IsClosed (S i)) (z : Z) (i : G) :
    IsCompact (slice S z i) :=
  ((hs i).preimage (show Continuous (fun x : Table (K i) => (z,x)) by fun_prop)).isCompact

theorem tube_open (hs : ∀ i, IsClosed (S i)) (t : ℝ) (μ : Randomized K) :
    IsOpen (tube S t μ) := by
  let H := fun i => S i ∩ {p | t ≤ E μ i p.2}
  have hh (i : G) : IsClosed (H i) :=
    (hs i).inter (isClosed_le continuous_const ((E_continuous μ i).comp continuous_snd))
  have he : tube S t μ = ⋂ i, (Prod.fst '' H i)ᶜ := by
    ext z
    simp only [tube,mem_setOf,mem_iInter,mem_compl_iff,mem_image]
    constructor
    · rintro h i ⟨⟨w,x⟩,⟨hw,hx⟩,rfl⟩
      exact (h i x hw).not_ge hx
    · intro h i x hx
      exact lt_of_not_ge (fun he => h i ⟨(z,x),⟨hx,he⟩,rfl⟩)
  rw [he]
  exact isOpen_iInter_of_finite (fun i => (isClosedMap_fst_of_compactSpace _ (hh i)).isOpen_compl)

theorem score_open [Nonempty G] (hs : ∀ i, IsClosed (S i)) (t : ℝ) :
    IsOpen {z | score (slice S z) < t} := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  have hc := slice_compact hs z
  obtain ⟨μ,hμ⟩ := all_upper hc
  obtain ⟨u,hzu,hut⟩ := exists_between (show score (slice S z) < t from hz)
  refine ⟨tube S u μ,?_,tube_open hs u μ,fun i x hx => lt_of_le_of_lt (hμ i x hx) hzu⟩
  intro w hw
  by_cases hn : active (slice S w)
  · exact lt_of_le_of_lt (safe_lower (slice_compact hs w) hn (safe_E _ μ)
      (fun i x hx => (hw i x hx).le)) hut
  · change score (slice S w) < t
    rw [score, if_neg hn]
    exact (score_nn hc).trans_lt (hzu.trans hut)

theorem max_active [Nonempty G] [CompactSpace Z] (hs : ∀ i, IsClosed (S i))
    (ha : ∃ z, active (slice S z)) :
    ∃ w, active (slice S w) ∧ ∀ z, score (slice S z) ≤ score (slice S w) := by
  obtain ⟨u,hu⟩ := ha
  let f := fun z => score (slice S z)
  let A := {z | active (slice S z)}
  let U := fun z : A => {x | f x < f z}
  by_contra! h
  have hb (w : A) : ∃ z : A, f w < f z := by
    obtain ⟨z,hz⟩ := h w w.property
    by_cases ha' : active (slice S z)
    · exact ⟨⟨z,ha'⟩,hz⟩
    · rw [show score (slice S z) = 0 by simp [score,ha']] at hz
      exact ((score_nn (slice_compact hs w)).not_gt hz).elim
  have hcov : univ ⊆ ⋃ w : A, U w := by
    intro x _
    by_cases hx : active (slice S x)
    · obtain ⟨z,hz⟩ := hb ⟨x,hx⟩
      exact mem_iUnion.mpr ⟨z,hz⟩
    · obtain ⟨z,hz⟩ := hb ⟨u,hu⟩
      refine mem_iUnion.mpr ⟨z,?_⟩
      change score (slice S x) < f z
      rw [score,if_neg hx]
      exact (score_nn (slice_compact hs u)).trans_lt hz
  obtain ⟨s,hs'⟩ := isCompact_univ.elim_finite_subcover U
    (fun z => score_open hs (f z)) hcov
  obtain ⟨x,hx,_⟩ := mem_iUnion₂.mp (hs' (mem_univ u))
  obtain ⟨y,_,hy⟩ := s.exists_max_image (fun w : A => f w) ⟨x,hx⟩
  obtain ⟨z,hz,hzy⟩ := mem_iUnion₂.mp (hs' (mem_univ y.val))
  exact (hy z hz).not_gt hzy

#print axioms tube_open
#print axioms max_active

end
end MAIS.O2.Radius
