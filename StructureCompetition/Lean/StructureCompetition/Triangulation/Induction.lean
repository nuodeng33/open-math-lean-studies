module

public import StructureCompetition.Triangulation.SupportTests
public import StructureCompetition.ProjectionAxis.Bands

/-! Dimension induction for compatible semialgebraic triangulation. The family may be empty and its members need not be closed. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

open ProjectionAxis ProjectionBands

variable {E F I V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype V]
    {A : I → Set E}

def transport (e : F ≃L[ℝ] E) (q : Realization (fun i => e ⁻¹' A i) V) :
    Realization A V where
  K := q.K
  compact := q.compact
  definable := q.definable
  simplex := q.simplex
  faces := q.faces
  g := e ∘ q.g
  continuous := e.continuous.comp_continuousOn q.continuous
  graph := by
    have h : PMap (fun z : (V → ℝ) × E => (z.1,e.symm z.2)) :=
      PMap.fst.prod ((PMap.linear e.symm.toLinearEquiv.toLinearMap).comp PMap.snd)
    exact (q.graph.preimage h).congr fun z => and_congr Iff.rfl e.eq_symm_apply
  inj := fun _ hx _ hy he => q.inj hx hy (e.injective he)
  cover := by
    intro i y hy
    obtain ⟨x,hx,eq⟩ := q.cover i
      (show e.symm y ∈ e ⁻¹' A i from by rw [Set.mem_preimage,e.apply_symm_apply];exact hy)
    exact ⟨x,hx,by rw [Function.comp_apply,eq,e.apply_symm_apply]⟩
  same := fun x hx y hy h i => q.same x hx y hy h i

variable [FiniteDimensional ℝ E]

theorem vertical_step {D : I → Set (E × ℝ)} {n : ℕ} (b : Bands D n) (hc : CanMark E) :
    ∃ (W : Type) (_ : Fintype W), Nonempty (Realization D W) := by
  obtain ⟨U,fu,pu,⟨r⟩⟩ := base_flags b hc
  obtain ⟨T,ft,h,a⟩ := levels r
  let s := stretch r.compact r.definable (Prism.walls h r.definable r.simplex)
    (curved_walls r) (equal_walls a)
  exact ⟨U × T,inferInstance,⟨realization s⟩⟩

theorem canMark_dim (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = n) : CanMark E := by
  induction n generalizing E with
  | zero => exact canMark_zero dim
  | succ n ih =>
    intro I inst A hb hs
    obtain ⟨e,m,⟨b⟩⟩ := bands dim A hb hs
    have lower : CanMark (Fin n → ℝ) := ih (Fin n → ℝ) (by simp)
    obtain ⟨U,fu,⟨r⟩⟩ := vertical_step b lower
    exact ⟨Finset U,inferInstance,inferInstance,⟨flag (transport (A := A) e r)⟩⟩

theorem canMark (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CanMark E :=
  canMark_dim (Module.finrank ℝ E) E rfl

end
end StructureCompetition.Triangulation
