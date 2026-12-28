module

public import StructureCompetition.Triangulation.BaseWalls
public import StructureCompetition.ProjectionAxis.BaseFlags
public import StructureCompetition.ProjectionAxis.PrismCover

/-! A change of vertical scale carries the finite prism complex onto the actual closed band. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

open ProjectionAxis ProjectionBands Prism

variable {E I V T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype V] [PartialOrder V] [Fintype T] {n : ℕ}
    {D : I → Set (E × ℝ)} {b : Bands D n}
    {r : BaseFlags b V} {h : Level V T n}

omit [Fintype T] in
lemma equal_walls (a : agrees r h) (x : V → ℝ) (hx : x ∈ r.K) (i j : Fin (n+1)) :
    floorAt h i x = floorAt h j x ↔ curved r i x = curved r j x := by
  rw [floor_equal h (r.simplex _ hx),curved,curved,r.wall_eq hx i j]
  unfold agrees at a
  simp only [a]

def unfoldMap (r : BaseFlags b V) (h : Level V T n)
    (s : StretchSpec r.K (floorAt h) (curved r)) (z : V × T → ℝ) : E × ℝ :=
  (r.g (base z),s.s (base z,total h z))

variable (s : StretchSpec r.K (floorAt h) (curved r))

lemma unfold_inj : InjOn (unfoldMap r h s) (domain h r.K) := by
  intro z hz w hw e
  have h₁ : base z = base w := r.inj hz.2.1 hw.2.1 (congrArg Prod.fst e)
  have hs : s.s (base z,total h z) = s.s (base w,total h w) := congrArg Prod.snd e
  have hu := in_region hz
  rw [h₁] at hu hs
  exact Prism.unique hz hw h₁ (s.inj _ _ _ hu (in_region hw) hs)

lemma unfold_cover (i : I) : D i ⊆ unfoldMap r h s '' domain h r.K := by
  rintro ⟨x,t⟩ hx
  obtain ⟨baseX,a,c⟩ := b.cover i x t hx
  rw [← r.image] at baseX
  obtain ⟨v,hv,rfl⟩ := baseX
  obtain ⟨u,hu,e⟩ := s.onto v t ⟨hv,a,c⟩
  obtain ⟨z,hz,hb,ht⟩ := prism_cover h r.simplex v u hu
  exact ⟨z,hz,by rw [unfoldMap,hb,ht,e]⟩

lemma unfold_cont : ContinuousOn (unfoldMap r h s) (domain h r.K) := by
  have ht : Continuous (fun z : V × T → ℝ => (base z,total h z)) :=
    base_cont.prodMk (poly_continuous (total_poly h))
  have h₁ : MapsTo base (domain h r.K) r.K := fun _ hz => hz.2.1
  have h₂ : MapsTo (fun z => (base z,total h z)) (domain h r.K) (region r.K (floorAt h)) :=
    fun _ hz => in_region hz
  exact (r.continuous.comp base_cont.continuousOn h₁).prodMk
    (s.continuous.comp ht.continuousOn h₂)

end
end StructureCompetition.Triangulation
