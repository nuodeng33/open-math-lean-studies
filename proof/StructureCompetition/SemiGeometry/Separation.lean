module

public import StructureCompetition.SemiGeometry.PairInterior

/-! Local separation from any continuous reference value on a smaller open patch. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology Metric
open scoped Polynomial Classical
noncomputable section

def IsolatedOn {X : Type*} (S : Set (X × ℝ)) (f : X → ℝ) (U : Set X) (d : ℝ) :=
  ∀ z ∈ U, ∀ t, (z,t) ∈ S → dist t (f z) < d → t = f z

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {U : Set E} {S : Set (E × ℝ)} {f : E → ℝ}

lemma strip_isolate (h : Strip S) (hn : ¬(interior S).Nonempty) (ho : IsOpen U)
    (hu : U.Nonempty) (hf : ContinuousOn f U) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∃ d > 0, IsolatedOn S f V d := by
  obtain ⟨W,hw,hw',hne,hp⟩ := uniform_patch h.1.project_fst ho hu
  rcases hp with hpos|hneg
  case inr =>
    refine ⟨W,hw,hw',hne,1,one_pos,fun y hy t ht _ => ?_⟩
    exact (Set.disjoint_left.mp hneg hy ⟨(y,t),ht,rfl⟩).elim
  by_cases he : ∀ z ∈ W, ∀ t, (z,t) ∈ S → t = f z
  · exact ⟨W,hw,hw',hne,1,one_pos,fun y hy t ht _ => he y hy t ht⟩
  push Not at he
  obtain ⟨x,hx,a,ha,ha'⟩ := he
  let d := dist a (f x) / 3
  have hd : 0 < d := div_pos (dist_pos.mpr ha') (by norm_num)
  have hs := fiber_near h.2.1 hpos hw' hx ha (ball_mem_nhds a hd)
  have hc : ContinuousAt f x := hf.continuousAt (ho.mem_nhds (hw hx))
  have hh : ∀ᶠ z in 𝓝 x, ∀ t, (z,t) ∈ S → dist t (f z) < d → t = f z := by
    filter_upwards [hs,hw'.mem_nhds hx,hc.preimage_mem_nhds (ball_mem_nhds (f x) hd)]
      with z hz hz' hz''
    intro t ht hlt
    obtain ⟨s,hs,hs'⟩ := hz
    obtain rfl := fiber_unique h.2.1 h.2.2 hpos hw' hz' hn ht hs'
    have h1 := mem_ball.mp hs
    have h2 : dist (f z) (f x) < d := mem_ball.mp hz''
    rw [dist_comm] at h1
    exfalso
    dsimp only [d] at *
    linarith [dist_triangle a t (f x),dist_triangle t (f z) (f x)]
  obtain ⟨V,hv,hv',hx'⟩ := _root_.mem_nhds_iff.mp hh
  exact ⟨V ∩ W,inter_subset_right.trans hw,hv'.inter hw',⟨x,hx',hx⟩,d,hd,
    fun _ hz => hv hz.1⟩

lemma isolate (hs : Semi (fun z => z ∈ S)) (hn : ¬(interior S).Nonempty) (ho : IsOpen U)
    (hu : U.Nonempty) (hf : ContinuousOn f U) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∃ d > 0, IsolatedOn S f V d := by
  have h := strips hs
  clear hs
  induction h generalizing U with
  | empty => exact ⟨U,Subset.rfl,ho,hu,1,one_pos,fun _ _ _ h => (notMem_empty _ h).elim⟩
  | single h => exact strip_isolate h hn ho hu hf
  | union _ _ i j =>
    obtain ⟨V,hv,hv',hV,d,hd,hi⟩ :=
      i (fun h => hn (h.mono (interior_mono subset_union_left))) ho hu hf
    obtain ⟨W,hw,hw',hW,c,hc,hj⟩ :=
      j (fun h => hn (h.mono (interior_mono subset_union_right))) hv' hV (hf.mono hv)
    refine ⟨W,hw.trans hv,hw',hW,min d c,lt_min hd hc,?_⟩
    intro z hz t ht hlt
    rcases ht with ht|ht
    · exact hi _ (hw hz) _ ht (lt_min_iff.mp hlt).1
    exact hj _ hz _ ht (lt_min_iff.mp hlt).2

end

end StructureCompetition.SemiGeometry
