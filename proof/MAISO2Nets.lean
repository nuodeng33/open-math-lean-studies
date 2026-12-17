module

public import MAISO2MatrixUpper

@[expose] public section

/-! Finite representatives of feasible graphwise policy/CPT boxes and
finite meshes of valid reported CPTs. We use finite sup-metric covers;
every representative belongs to its own original set. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

variable {Q : Type}
variable {T I U : Type} {ζ : ℝ}

variable [Fintype U] {S : Law Q K} {Z : Law U K} {v b : ℝ}

def Mesh {E : Type} [MetricSpace E] (C : Set E) (v : ℝ) (s : Finset E) :=
  (∀ x ∈ s, x ∈ C) ∧ ∀ x ∈ C, ∃ y ∈ s, dist x y ≤ v

theorem mesh_exists {E : Type} [MetricSpace E] [CompactSpace E]
    (C : Set E) (hv : 0 < v) : ∃ s, Mesh C v s := by
  obtain ⟨D,hs,hf,hc⟩ := exists_finite_cover_balls_of_isCompact_closure
    (s:=C) isClosed_closure.isCompact hv
  refine ⟨hf.toFinset,fun x hx => hs (hf.mem_toFinset.mp hx),?_⟩
  intro x hx
  obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (hc hx)
  exact ⟨y,hf.mem_toFinset.mpr hy,(Metric.mem_ball.mp hd).le⟩

abbrev Columns (C : ∀ i, Finset (Policy U × Table (K i))) := Σ i, ↥(C i)
abbrev Terminals (D : ∀ i, Finset (Table (K i))) := G × (∀ i, ↥(D i))
def decoded (D : ∀ i, Finset (Table (K i))) (t : Terminals D) : Report K :=
  (t.1,fun i => (t.2 i).val)

variable {C : ∀ i, Finset (Policy U × Table (K i))} {D : ∀ i, Finset (Table (K i))}

def gridMean (ζ : ℝ) (C : ∀ i, Finset (Policy U × Table (K i)))
    (a : Columns C) := freqAt ζ a.2.val.1
def gridLoss (C : ∀ i, Finset (Policy U × Table (K i)))
    (D : ∀ i, Finset (Table (K i))) (t : Terminals D) (a : Columns C) :=
  cost a.1 a.2.val.2 (decoded D t)

omit [Fintype U] in
theorem freq_lip (hz : ζ ∈ Ico (0:ℝ) (1/2)) (π : Policy Q) (σ : Policy U) (q : Q) (u : U) :
    |freqAt ζ π q - freqAt ζ σ u| ≤ dist (π q) (σ u) := by
  change _ ≤ dist (π q).val (σ u).val
  unfold freqAt
  rw [add_sub_add_left_eq_sub,←mul_sub,abs_mul,Real.dist_eq,
    abs_of_nonneg (by linarith [hz.2] : 0 ≤ 1-2*ζ)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hz.1])

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype U] in
theorem mesh_report (hD : ∀ i, Mesh univ v (D i)) (hv : 0 ≤ v) (a : Report K) :
    ∃ t : Terminals D, ∀ j x, cost j x (decoded D t) ≤ cost j x a + v := by
  choose z hz hd using fun i => (hD i).2 (a.2 i) (mem_univ _)
  refine ⟨(a.1, fun i => ⟨z i,hz i⟩),?_⟩
  intro j x
  by_cases h : a.1=j
  · simp [cost,decoded,h]
    linarith [dist_triangle (z j) (a.2 j) x,dist_comm (z j) (a.2 j),hd j]
  · simp [cost,decoded,h,hv]

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem mesh_world (hC : ∀ i, Mesh (Z i) v (C i)) (hz : ζ ∈ Ico (0:ℝ) (1/2))
    (hv : 0 ≤ v) (D : ∀ i, Finset (Table (K i))) (embed : U → Q)
    (π : Policy Q) (j : G) (x : Table (K j)) (hx : (π ∘ embed,x) ∈ Z j) :
    ∃ a : Columns C, (∀ u, |freqAt ζ π (embed u)-gridMean ζ C a u| ≤ v) ∧
      (∀ t : Terminals D, cost j x (decoded D t) ≤ gridLoss C D t a + v) := by
  obtain ⟨⟨p,y⟩,hp,hd⟩ := (hC j).2 _ hx
  rw [Prod.dist_eq,max_le_iff] at hd
  refine ⟨⟨j,(p,y),hp⟩,?_,?_⟩
  · intro u
    exact (freq_lip hz π p (embed u) u).trans ((dist_le_pi_dist (π ∘ embed) p u).trans hd.1)
  · intro t
    change cost j x (decoded D t) ≤ cost j y (decoded D t) + v
    unfold cost
    split
    · exact (dist_triangle _ y x).trans (add_le_add le_rfl ((dist_comm y x).le.trans hd.2))
    · exact le_add_of_nonneg_right hv

#print axioms mesh_exists
#print axioms mesh_report
#print axioms mesh_world

end
end MAIS.O2.Radius
