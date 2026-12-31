import MovingRank

noncomputable section

namespace MovingSource

open Module Filter Topology

variable {V P J : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup P] [Module ℂ P] [Fintype J]

def score (D : J → Submodule ℂ V) (f : V →ₗ[ℂ] V) : ℕ :=
  ∑ j, finrank ℂ (f.domRestrict (D j)).range

theorem score_best (D : J → Submodule ℂ V) (F : P →ₗ[ℂ] V →ₗ[ℂ] V) (ok : P → Prop)
    {p : P} (hp : ok p) :
    ∃ g, ok g ∧
        ∀ h, ok h → score D (F h) ≤ score D (F g) := by
  let S := {k : ℕ | ∃ g, ok g ∧ score D (F g) = k}
  have sn : S.Nonempty := ⟨_,p,hp,rfl⟩
  have sb : BddAbove S := by
    refine ⟨Finset.univ.card (α:=J) • finrank ℂ V,?_⟩
    rintro _ ⟨g,_,rfl⟩
    exact Finset.sum_le_card_nsmul _ _ _ fun _ _ => Submodule.finrank_le _
  obtain ⟨g,hg,hs⟩ := Nat.sSup_mem sn sb
  exact ⟨g,hg,fun h hh => hs.symm ▸ le_csSup sb (show score D (F h) ∈ S from ⟨h,hh,rfl⟩)⟩

theorem score_jump (D : J → Submodule ℂ V) (f h : V →ₗ[ℂ] V)
    {j : J} {x : D j} (hx : f x=0)
    (hh : h x ∉ (f.domRestrict (D j)).range) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), score D f < score D (f+t • h) := by
  have all : ∀ᶠ t in 𝓝 (0:ℂ), ∀ i,
      finrank ℂ (f.domRestrict (D i)).range ≤
        finrank ℂ ((f+t • h).domRestrict (D i)).range :=
    eventually_all.mpr fun i => rank_line (f.domRestrict (D i)) (h.domRestrict (D i))
  have hit := rank_jump (f.domRestrict (D j)) (h.domRestrict (D j)) (x:=x) hx hh
  filter_upwards [all.filter_mono nhdsWithin_le_nhds,hit] with t ht hj
  exact Finset.sum_lt_sum (fun i _ => ht i) ⟨j,Finset.mem_univ j,hj⟩

end MovingSource
