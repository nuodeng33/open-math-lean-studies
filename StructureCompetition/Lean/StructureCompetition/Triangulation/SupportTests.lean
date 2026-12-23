module

public import StructureCompetition.Triangulation.Unfolding

/-! The membership of every marked set depends only on the support after the vertical lift. -/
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

variable (s : StretchSpec r.K (floorAt h) (curved r))

lemma unfold_graph : Semi (fun z : (V × T → ℝ) × (E × ℝ) =>
    z.1 ∈ domain h r.K ∧ unfoldMap r h s z.1 = z.2) := by
  have p : PMap (fun z : (V × T → ℝ) × (E × ℝ) => (base z.1,z.2.1)) :=
    (base_poly.comp PMap.fst).prod (PMap.fst.comp PMap.snd)
  have q : PMap (fun z : (V × T → ℝ) × (E × ℝ) =>
      ((base z.1,total h z.1),z.2.2)) :=
    ((base_poly.prod (total_poly h).as_map).comp PMap.fst).prod (PMap.snd.comp PMap.snd)
  have k : Semi (fun z : (V × T → ℝ) × (E × ℝ) => z.1 ∈ domain h r.K) :=
    (Prism.definable h r.faces).preimage PMap.fst
  refine (k.and ((r.graph.preimage p).and (s.graph.preimage q))).congr ?_
  rintro ⟨z,x,t⟩
  exact ⟨fun a => ⟨a.1,Prod.ext a.2.1.2 a.2.2.2⟩,
    fun a => ⟨a.1,⟨a.1.2.1,congrArg Prod.fst a.2⟩,in_region a.1,congrArg Prod.snd a.2⟩⟩

lemma curved_bounds {z : V × T → ℝ} (hz : z ∈ domain h r.K) :
    curved r 0 (base z) ≤ s.s (base z,total h z) ∧
    s.s (base z,total h z) ≤ curved r (Fin.last n) (base z) := by
  have hd := in_region hz
  exact ⟨not_lt.mp fun hlt => hd.2.1.not_gt ((s.below _ hd 0).mpr hlt),
    not_lt.mp fun hlt => hd.2.2.not_gt ((s.above _ hd (Fin.last n)).mpr hlt)⟩

lemma unfold_same {z w : V × T → ℝ} (hz : z ∈ domain h r.K) (hw : w ∈ domain h r.K)
    (e : support z = support w) (i : I) :
    unfoldMap r h s z ∈ D i ↔ unfoldMap r h s w ∈ D i := by
  have ag := flags_agree r hz.2.1 hw.2.1 (base_eq_support hz.1 hw.1 e)
  have p := curved_bounds s hz
  have q := curved_bounds s hw
  refine b.decide _ (r.mem_base hz.2.1) _ (r.mem_base hw.2.1) ag
    _ _ p.1 p.2 q.1 q.2 ?_ ?_ i
  · intro j
    exact (s.below _ (in_region hz) j).symm.trans
      ((show total h z < floorAt h j (base z) ↔ total h w < floorAt h j (base w) by
        rw [below_iff hz,below_iff hw,e]).trans (s.below _ (in_region hw) j))
  intro j
  exact (s.above _ (in_region hz) j).symm.trans
    ((show floorAt h j (base z) < total h z ↔ floorAt h j (base w) < total h w by
      rw [above_iff hz,above_iff hw,e]).trans (s.above _ (in_region hw) j))

def realization : Realization D (V × T) where
  K := domain h r.K
  compact := Prism.compact h r.faces
  definable := Prism.definable h r.faces
  simplex := fun _ hz => hz.1
  faces := Prism.faces h r.faces
  g := unfoldMap r h s
  continuous := unfold_cont s
  graph := unfold_graph s
  inj := unfold_inj s
  cover := unfold_cover s
  same := fun _ hz _ hw e => unfold_same s hz hw e

end
end StructureCompetition.Triangulation
