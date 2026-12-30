import KSFullOuterLevel

namespace KSOuter.Atlas
open KSSeed Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

variable {I B : Type*} [Fintype B] [DecidableEq B] (S : Shape I B)

theorem criterion (x : levelSet S) (t : Ambient B) :
    ∀ᶠ y in 𝓝 x, y.val ∈ leaf S t ↔ x.val ∈ leaf S t := by
  have a := continuous_subtypeVal.continuousAt (x:=x)
  filter_upwards [a.eventually (nearby S x x.property),
    a.eventually ((chart x.val).open_source.eventually_mem (central _))] with y hy he
  have m := hy y.property
  have k : project (chart x y) ∈ leaf S t ↔ project (chart x x) ∈ leaf S t :=
    ⟨transferLeaf S t m,transferLeaf S t (sameSym S m)⟩
  rwa [returns he,returns (central x.val)] at k

theorem clopen (t : Ambient B) :
    IsClopen {x : levelSet S | x.val ∈ leaf S t} := by
  constructor
  · apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [criterion S x t] with y hy using mt hy.mp hx
  rw [isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [criterion S x t] with y hy using hy.mpr hx

theorem component (t : Ambient B) (h : levelAt S t) :
    leaf S t = connectedComponentIn (levelSet S) (project t) := by
  have p : project t ∈ leaf S t := onLeaf S t t (by
    intro j _
    rw [sub_self,map_zero]
    rfl)
  have k : project t ∈ levelSet S := (onLevel S t).mpr h
  apply Set.Subset.antisymm
  · have e : IsPreconnected (leaf S t) :=
      (isConnected_range (observedAnalytic S t).continuous).isPreconnected
    exact e.subset_connectedComponentIn p (contained S t h)
  rw [connectedComponentIn_eq_image k]
  rintro _ ⟨z,hz,rfl⟩
  exact (clopen S t).connectedComponent_subset (x:=⟨project t,k⟩) p hz

variable [Fintype I] [DecidableEq I]

theorem onEachComponent (t : Ambient B) (k : levelAt S t)
    (m : I → LatticeMap) (v : I → Pair) (b : I → Bool) (L : Multiplier B)
    (f : ∀ x, EndFibre (S.factors m v b) L x)
    (h : holomorphicOn (S.factors m v b) L S t f) :
    ∃ c : ℂ, ∀ x ∈ connectedComponentIn (levelSet S) (project t),
      ∀ z : (bundle (S.factors m v b) L).Fiber x, f x z = c • z := by
  rw [←component S t k]
  exact trueLeaf S t m v b L f h

end
end KSOuter.Atlas