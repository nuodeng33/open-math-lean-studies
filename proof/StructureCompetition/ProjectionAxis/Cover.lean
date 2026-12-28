module

public import StructureCompetition.ProjectionAxis.Gaps
public import StructureCompetition.ProjectionAxis.Main
public import StructureCompetition.ProjectionBands.Family

/-! Use the common axis on the sign polynomials from all input sets before taking the root cover. -/
@[expose] public section
namespace StructureCompetition.ProjectionAxis
open Polynomial RealProjection SemiGeometry ProjectionBands Triangulation Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [FiniteDimensional ℝ E] {I : Type} {n : ℕ}

theorem axis_cover (dim : Module.finrank ℝ E = n+1) (S : Finset (PolyRing E)) :
    ∃ (e : (Base n × ℝ) ≃L[ℝ] E) (R : Finset (Slice (Base n))),
      ∀ p ∈ S, p ≠ 0 → ∀ x t, point (e (x,t)) p = 0 → ∃ r ∈ R, r.val x = t := by
  obtain ⟨e,he⟩ := common_uniform dim S
  let T := S.erase 0
  let f (q : ↥T) := fun z => q.val.val (e z)
  have good (q : ↥T) : IsPoly (f q) ∧ Uniform (f q) := by
    obtain ⟨nz,mem⟩ := Finset.mem_erase.mp q.property
    rcases he _ mem with zero|ok
    · exact (nz (Subtype.ext (funext fun x => by
        have eq := zero (e.symm x)
        rw [e.apply_symm_apply] at eq
        exact eq))).elim
    exact ok
  obtain ⟨U,graphs,roots⟩ := root_cover f (fun q => (good q).1) (fun q => (good q).2)
  let lift := fun r : ↥U => Slice.ofGraph r.val (graphs r r.property).1 (graphs r r.property).2
  refine ⟨e,U.attach.image lift,?_⟩
  intro p hp nz x t zero
  have ht : p ∈ T := Finset.mem_erase.mpr ⟨nz,hp⟩
  obtain ⟨r,hr,eq⟩ := roots ⟨p,ht⟩ x t zero
  let u : ↥U := ⟨r,hr⟩
  exact ⟨lift u,Finset.mem_image_of_mem _ (Finset.mem_attach _ u),eq⟩

variable {m : ℕ}

theorem walls_gaps {S : Finset (PolyRing E)} {A : I → Set E}
    (e : (Base n × ℝ) ≃L[ℝ] E)
    (dec : ∀ i x y, Agrees S (point x) (point y) → (x ∈ A i ↔ y ∈ A i))
    {w : Fin (m+1) → Slice (Base n)}
    (mono : ∀ x, Monotone fun j => (w j).val x)
    (roots : ∀ p ∈ S, p ≠ 0 → ∀ x t, point (e (x,t)) p = 0 → ∃ j, (w j).val x = t) :
    OnGaps (fun i => e ⁻¹' A i) w := by
  intro x j t lo hi i
  apply dec
  intro p hp
  by_cases hz : p = 0
  · subst p
    simp only [map_zero]
    exact SameSign.refl _
  let f := fun u : ℝ => point (e (x,u)) p
  have c : Continuous f :=
    (poly_continuous (f:=p.val) p.property).comp
      (e.continuous.comp (continuous_const.prodMk continuous_id))
  have no (u : ℝ) (l : (w j.castSucc).val x < u) (h : u < (w j.succ).val x) : f u ≠ 0 := by
    intro zero
    obtain ⟨k,eq⟩ := roots p hp hz x u zero
    exact between_no_wall (mono x) l h k eq
  apply same_sign_inside c no lo hi
  · unfold Mid;linarith
  unfold Mid;linarith

omit [FiniteDimensional ℝ E] in
theorem sign_family [Fintype I] (A : I → Set E) (hs : ∀ i, Semi (fun x => x ∈ A i)) :
    ∃ S : Finset (PolyRing E),
      ∀ i x y, Agrees S (point x) (point y) → (x ∈ A i ↔ y ∈ A i) := by
  choose T hT using hs
  refine ⟨Finset.univ.biUnion T,?_⟩
  intro i x y h
  exact hT i x y (fun p hp => h p (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩))

end
end StructureCompetition.ProjectionAxis
