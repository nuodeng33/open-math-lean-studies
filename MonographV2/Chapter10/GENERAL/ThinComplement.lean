import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic
namespace MF01.General
open Set MeasureTheory Filter
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Countably many differentiable parametrizations suffice; the parameters include earlier flags. -/
def ThinCover (f : ℕ → F → E) (s : ℕ → Set F) (Z : Set E) : Prop :=
  (∀ i, DifferentiableOn ℝ (f i) (s i)) ∧ Z ⊆ ⋃ i, f i '' s i

def raySet (p : E) (Z : Set E) : Set E :=
  {q | ∃ z ∈ Z, ∃ t : ℝ, q = p + t • (z-p)}

theorem dim_thin {f : ℕ → F → E} {s : ℕ → Set F} {Z : Set E}
    (h : ThinCover f s Z) : dimH Z ≤ Module.finrank ℝ F := by
  apply (dimH_mono h.2).trans
  rw [dimH_iUnion]
  refine iSup_le fun i => (h.1 i).dimH_image_le.trans ?_
  exact (dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank F)

omit [FiniteDimensional ℝ F] in
theorem ray_cover {f : ℕ → F → E} {s : ℕ → Set F} {Z : Set E}
    (h : ThinCover f s Z) (p : E) :
    ThinCover (fun i (x : F × ℝ) => p + x.2 • (f i x.1-p))
      (fun i => s i ×ˢ (univ : Set ℝ)) (raySet p Z) := by
  constructor
  · intro i
    have hmaps : MapsTo Prod.fst (s i ×ˢ (univ : Set ℝ)) (s i) := fun _ hx => hx.1
    exact (differentiableOn_const p : DifferentiableOn ℝ (fun _ : F × ℝ => p) _).add (differentiable_snd.differentiableOn.smul
      (((h.1 i).comp differentiable_fst.differentiableOn hmaps).sub (differentiableOn_const p)))
  · rintro q ⟨z,hz,t,rfl⟩
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp (h.2 hz)
    exact mem_iUnion.mpr ⟨i, ⟨(x,t), ⟨hx,mem_univ t⟩,rfl⟩⟩

theorem dim_rays {f : ℕ → F → E} {s : ℕ → Set F} {Z : Set E}
    (h : ThinCover f s Z) (p : E) : dimH (raySet p Z) ≤ (Module.finrank ℝ F + 1 : ℕ) := by
  simpa [Module.finrank_prod] using dim_thin (ray_cover h p)

theorem segment_avoids {U Z : Set E} (hc : Convex ℝ U) {p q : E}
    (hp : p ∈ U \ Z) (hq : q ∈ U) (havoid : q ∉ raySet p Z) :
    segment ℝ p q ⊆ U \ Z := by
  intro z hz
  refine ⟨hc.segment_subset hp.1 hq hz, ?_⟩
  intro hZ
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t,ht,he⟩ := hz
  have hne : t ≠ 0 := by
    intro ht0
    subst t
    simp at he
    exact hp.2 (he.symm ▸ hZ)
  apply havoid
  refine ⟨z,hZ,t⁻¹,?_⟩
  rw [← he, AffineMap.lineMap_apply]
  have hmul : t⁻¹ * t = 1 := inv_mul_cancel₀ hne
  simp only [vsub_eq_sub, vadd_eq_add]
  rw [smul_sub,smul_add,smul_smul,hmul,one_smul]
  abel

theorem dense_path_complement {f : ℕ → F → E} {s : ℕ → Set F} {Z U : Set E}
    (h : ThinCover f s Z) (hd : Module.finrank ℝ F + 1 < Module.finrank ℝ E)
    (ho : IsOpen U) (hu : U.Nonempty) (hc : Convex ℝ U) :
    U ⊆ closure (U \ Z) ∧ IsPathConnected (U \ Z) := by
  have hdim : dimH Z < Module.finrank ℝ E :=
    (dim_thin h).trans_lt (by exact_mod_cast (show Module.finrank ℝ F < Module.finrank ℝ E by omega))
  have hden := dense_compl_of_dimH_lt_finrank hdim
  have hcl : U ⊆ closure (U \ Z) := by
    intro p hp
    apply mem_closure_iff_nhds.mpr
    intro t ht
    obtain ⟨q,hq,hqZ⟩ := mem_closure_iff_nhds.mp (hden p) (t ∩ U) (inter_mem ht (ho.mem_nhds hp))
    exact ⟨q,hq.1, hq.2,hqZ⟩
  refine ⟨hcl, isPathConnected_iff.mpr ⟨?_,?_⟩⟩
  · obtain ⟨p,hp⟩ := hu
    obtain ⟨q,hq,hqZ⟩ := mem_closure_iff_nhds.mp (hden p) U (ho.mem_nhds hp)
    exact ⟨q,hq,hqZ⟩
  · intro p hp r hr
    have hdim' : dimH (raySet p Z ∪ raySet r Z) < Module.finrank ℝ E := by
      rw [dimH_union, max_lt_iff]
      exact ⟨(dim_rays h p).trans_lt (by exact_mod_cast hd),
        (dim_rays h r).trans_lt (by exact_mod_cast hd)⟩
    have hden' := dense_compl_of_dimH_lt_finrank hdim'
    obtain ⟨q,hq,hqbad⟩ := mem_closure_iff_nhds.mp (hden' p) U (ho.mem_nhds hp.1)
    exact (JoinedIn.of_segment_subset (segment_avoids hc hp hq (fun hq' => hqbad (Or.inl hq')))).trans
      (JoinedIn.of_segment_subset (segment_avoids hc hr hq (fun hq' => hqbad (Or.inr hq')))).symm
#print axioms dense_path_complement
end MF01.General
