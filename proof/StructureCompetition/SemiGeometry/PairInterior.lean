module

public import StructureCompetition.SemiGeometry.Interior

/-! A strip with empty interior has singleton fibers above the interior of its base. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {X : Type*} [TopologicalSpace X] {S : Set (X × ℝ)} {U : Set X} {x : X}

lemma fiber_near (h : OpenFibers S) (hu : U ⊆ Prod.fst '' S) (ho : IsOpen U)
    (hx : x ∈ U) {a : ℝ} (ha : (x,a) ∈ S) {V : Set ℝ} (hv : V ∈ 𝓝 a) :
    ∀ᶠ y in 𝓝 x, ∃ b ∈ V, (y,b) ∈ S := by
  filter_upwards [ho.mem_nhds hx,h x a ha V hv] with y hy hh
  obtain ⟨⟨z,b⟩,hz,rfl⟩ := hu hy
  exact hh b hz

theorem interior_of_pair (h : OpenFibers S) (hc : ∀ y, OrdConnected (Above S y))
    (hu : U ⊆ Prod.fst '' S) (ho : IsOpen U) (hx : x ∈ U)
    {a b : ℝ} (ha : (x,a) ∈ S) (hb : (x,b) ∈ S) (hab : a < b) :
    (interior S).Nonempty := by
  obtain ⟨l,hl,hl'⟩ := exists_between hab
  obtain ⟨r,hr,hr'⟩ := exists_between hl'
  obtain ⟨t,ht,ht'⟩ := exists_between hr
  have hn : ∀ᶠ y in 𝓝 x, ∀ u ∈ Ioo l r, (y,u) ∈ S := by
    filter_upwards [fiber_near h hu ho hx ha (gt_mem_nhds hl),
      fiber_near h hu ho hx hb (lt_mem_nhds hr')] with y hy hy'
    obtain ⟨s,hs,hs'⟩ := hy
    obtain ⟨z,hz,hz'⟩ := hy'
    intro u hu
    exact (hc y).out (x := s) hs' (y := z) hz' ⟨(lt_trans hs hu.1).le,(hu.2.trans hz).le⟩
  refine ⟨(x,t),mem_interior_iff_mem_nhds.mpr (mem_nhds_prod_iff.mpr
    ⟨_,hn,Ioo l r,Ioo_mem_nhds ht ht',?_⟩)⟩
  exact fun z hz => hz.1 _ hz.2

theorem fiber_unique (h : OpenFibers S) (hc : ∀ y, OrdConnected (Above S y))
    (hu : U ⊆ Prod.fst '' S) (ho : IsOpen U) (hx : x ∈ U) (hn : ¬(interior S).Nonempty)
    {a b : ℝ} (ha : (x,a) ∈ S) (hb : (x,b) ∈ S) : a = b :=
  le_antisymm (le_of_not_gt fun hh => hn (interior_of_pair h hc hu ho hx hb ha hh))
    (le_of_not_gt fun hh => hn (interior_of_pair h hc hu ho hx ha hb hh))

end

end StructureCompetition.SemiGeometry
