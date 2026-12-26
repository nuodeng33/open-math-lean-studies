module

public import RankCompetition.TR05.CubicField

/-!
Assumed absorption of the cubic gives a curve of ordinary tangent
spaces contained in a fixed mixed span.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}


variable (C : Chart K Q)
variable {P Y : Type} [Fintype P] [Fintype Y] [DecidableEq P]
variable [Fintype K] [Fintype Q] {S : Finset P} {i : P} {z : Nodes P Y K}

omit [Fintype K] [Fintype Q] in
theorem insert_left (S : Finset P) (i : P) (z : Nodes P Y K) (u : Tang K) :
    tangent C (z.1 i).1 u ∈ (columns C S z).range := by
  have h := insert_block C (S:=S) i z (u,0)
  by_cases e : i ∈ S
  · simpa [block,e,doublet_apply] using h
  simpa [block,e,splitpair_apply] using h

omit [Fintype K] [Fintype Q] in
theorem insert_right (h : i ∉ S) (z : Nodes P Y K) (u : Tang K) :
    tangent C ((z.1 i).1+(z.1 i).2) u ∈ (columns C S z).range := by
  simpa [block,h,splitpair_apply] using (insert_block C (S:=S) i z (0,u))

def Stays (S : Finset P) (z : Nodes P Y K) (i : P) (γ : ℝ → Pt K) :=
  γ 0 = (z.1 i).1 ∧ HasDerivAt γ (z.1 i).2 0 ∧
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ u, tangent C (γ t) u ∈ (columns C S z).range

theorem local_curve (hi : i ∈ S)
    (hz : Growth.Maximal (columns C S) z)
    (hc : ∀ᶠ x in 𝓝 z, cubic C (x.1 i) ∈ (columns C S x).range) :
    ∃ γ, Stays C S z i γ := by
  obtain ⟨Q',π,L,hs⟩ := split_near (columns_poly C S) hz
  have hA := hs.and hc
  have hf : ∀ᶠ x in 𝓝 z, Flat (columns C S) x (orbit C i L x) := by
    filter_upwards [eventually_eventually_nhds.mpr hA] with x hx
    exact orbit_flat C hi x hx
  obtain ⟨γ,hz',hd,hm⟩ := frozen (columns_poly C S)
    (orbit_smooth C i L z hs.self_of_nhds.1) hs hf
  let p : Nodes P Y K →ₗ[ℝ] Pt K :=
    { toFun := fun x => (x.1 i).1, map_add' := by intros;rfl, map_smul' := by intros;rfl }
  refine ⟨p ∘ γ,congrArg p hz',?_,?_⟩
  · have ht := p.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd
    have he : p (orbit C i L z) = (z.1 i).2 := by simp [orbit,p,shift]
    rw [← he]
    exact ht
  exact hm.mono fun t h u => h (insert_left C S i (γ t) u)

end RankCompetition.TR05.Confluence
