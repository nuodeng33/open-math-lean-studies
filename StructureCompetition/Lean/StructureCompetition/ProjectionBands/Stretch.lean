module

public import StructureCompetition.ProjectionBands.VerticalOrder
public import StructureCompetition.ProjectionBands.VerticalSemi

/-! Closed-band reparametrization by matching wall intervals, including
coalescing walls and the single-wall case. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Set RealProjection Triangulation
open scoped Classical
noncomputable section

namespace Vertical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {K : Set E} {u v : Fin (n+1) → E → ℝ}

lemma select_graph (hu : Walls K u) (hv : Walls K v)
    (he : ∀ x ∈ K, ∀ i j, u i x = u j x ↔ v i x = v j x) :
    ∃ s : E × ℝ → ℝ, ∀ z : (E × ℝ) × ℝ,
      z ∈ relation K u v ↔ z.1 ∈ region K u ∧ s z.1 = z.2 := by
  have lift (z : E × ℝ) (h : z ∈ region K u) :
      ∃ y, Match (fun i => u i z.1) (fun i => v i z.1) z.2 y :=
    match_exists _ h.2.1 h.2.2
  let s := fun z => if h : z ∈ region K u then (lift z h).choose else 0
  have ok (z : E × ℝ) (h : z ∈ region K u) :
      Match (fun i => u i z.1) (fun i => v i z.1) z.2 (s z) := by
    simpa [s,h] using (lift z h).choose_spec
  refine ⟨s,fun z => ?_⟩
  constructor
  · rintro ⟨hk,m⟩
    have hz : z.1 ∈ region K u := ⟨hk,m.bounds (hu.ordered _ hk)⟩
    exact ⟨hz,(ok _ hz).unique m (hu.ordered _ hk) (hv.ordered _ hk) (he _ hk)⟩
  rintro ⟨hz,eq⟩
  exact ⟨hz.1,eq ▸ ok _ hz⟩

end Vertical

open Vertical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} {K : Set E} {u v : Fin (n+1) → E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem stretch_exists (hc : IsCompact K) (hd : Semi (fun x => x ∈ K))
    (hu : Walls K u) (hv : Walls K v)
    (he : ∀ x ∈ K, ∀ i j, u i x = u j x ↔ v i x = v j x) :
    ∃ H : StretchSpec K u v, ∀ z ∈ region K u,
      Match (fun i => u i z.1) (fun i => v i z.1) z.2 (H.s z) := by
  obtain ⟨s,eq⟩ := select_graph hu hv he
  have ok (z : E × ℝ) (hz : z ∈ region K u) :
      Match (fun i => u i z.1) (fun i => v i z.1) z.2 (s z) :=
    ((eq (z,s z)).mpr ⟨hz,rfl⟩).2
  refine ⟨⟨s,continuous_of_graph (relation_compact hc hu hv) eq,
    (relation_semi hd hu hv).congr eq,?_,?_,?_,?_⟩,ok⟩
  · intro x t ht
    obtain ⟨r,hr⟩ := match_exists (a := fun i => v i x) (fun i => u i x) ht.2.1 ht.2.2
    exact ⟨r,(eq ((x,r),t)).mp ⟨ht.1,hr.flip⟩⟩
  · intro x t r ht hr same
    have a := (ok _ ht).flip
    rw [same] at a
    exact a.unique (ok _ hr).flip (hv.ordered _ ht.1) (hu.ordered _ ht.1)
      fun i j => (he _ ht.1 i j).symm
  · intro z hz i
    have wall := at_wall (fun j => u j z.1) (fun j => v j z.1) i
    exact ⟨(ok z hz).strict wall (hu.ordered _ hz.1) (hv.ordered _ hz.1) (he _ hz.1),
      (ok z hz).flip.strict wall.flip (hv.ordered _ hz.1) (hu.ordered _ hz.1)
        fun i j => (he _ hz.1 i j).symm⟩
  intro z hz i
  have wall := at_wall (fun j => u j z.1) (fun j => v j z.1) i
  exact ⟨wall.strict (ok z hz) (hu.ordered _ hz.1) (hv.ordered _ hz.1) (he _ hz.1),
    wall.flip.strict (ok z hz).flip (hv.ordered _ hz.1) (hu.ordered _ hz.1)
      fun i j => (he _ hz.1 i j).symm⟩

def stretch (hc : IsCompact K) (hd : Semi (fun x => x ∈ K)) (hu : Walls K u) (hv : Walls K v)
    (he : ∀ x ∈ K, ∀ i j, u i x = u j x ↔ v i x = v j x) : StretchSpec K u v :=
  (stretch_exists hc hd hu hv he).choose

omit [FiniteDimensional ℝ E] in
theorem stretch_interval (hc : IsCompact K) (hd : Semi (fun x => x ∈ K))
    (hu : Walls K u) (hv : Walls K v)
    (he : ∀ x ∈ K, ∀ i j, u i x = u j x ↔ v i x = v j x) {x : E} (hx : x ∈ K) :
    let s := fun t => (stretch hc hd hu hv he).s (x,t)
    StrictMonoOn s (Icc (u 0 x) (u (Fin.last n) x)) ∧
      BijOn s (Icc (u 0 x) (u (Fin.last n) x)) (Icc (v 0 x) (v (Fin.last n) x)) := by
  let H := stretch hc hd hu hv he
  have ok (t) (ht : t ∈ Icc (u 0 x) (u (Fin.last n) x)) :
      Match (fun i => u i x) (fun i => v i x) t (H.s (x,t)) :=
    (stretch_exists hc hd hu hv he).choose_spec (x,t) ⟨hx,ht⟩
  have strict : StrictMonoOn (fun t => H.s (x,t)) (Icc (u 0 x) (u (Fin.last n) x)) :=
    fun _ ht _ hr => (ok _ ht).strict (ok _ hr) (hu.ordered x hx) (hv.ordered x hx) (he x hx)
  refine ⟨strict,fun t ht => (ok t ht).flip.bounds (hv.ordered x hx),strict.injOn,?_⟩
  intro y hy
  obtain ⟨t,ht,eq⟩ := H.onto x y ⟨hx,hy⟩
  exact ⟨t,ht.2,eq⟩

end
end StructureCompetition.ProjectionBands
