import MovingCounter

noncomputable section

namespace MovingSource

open Module Filter Topology

open scoped Matrix Matrix.Norms.Elementwise

variable {I N : Type*} [Fintype I] [Fintype N]

def copyBlock : Square N →ₗ[ℂ] Blocks Unit N :=
  { toFun x _ := x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem one_count (U : Submodule ℂ (Square N)) (J : Finset Unit) (hj : J.Nonempty) :
    finrank ℂ U ≤ finrank ℂ ((U.map copyBlock).map (restrict J)) := by
  let L := (restrict J).comp (copyBlock.domRestrict U)
  have hi : Function.Injective L := by
    intro x y h
    obtain ⟨i,hi⟩ := hj
    exact Subtype.ext (congrFun h ⟨i,hi⟩)
  have hs : L.range ≤ (U.map copyBlock).map (restrict J) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,⟨x.val,x.property,rfl⟩,rfl⟩
  simpa only [LinearMap.finrank_range_of_inj hi] using Submodule.finrank_mono hs

theorem single_transverse [DecidableEq N] (U : Submodule ℂ (Square N))
    (h : (Fintype.card N-1)^2 ≤ finrank ℂ U) :
    ∃ g : Square N, star g*g=1 ∧ g*star g=1 ∧ ∀ x : Square N,
                    ∃ u∈U, ∃ s : Square N, sᵀ=s ∧ x=u+g*s := by
  have full (J : Finset Unit) :
      J.card*(Fintype.card N-1)^2 ≤ finrank ℂ ((U.map copyBlock).map (restrict J)) := by
    by_cases hj : J.Nonempty
    · have le : J.card ≤ 1 := by simpa using J.card_le_univ
      exact (Nat.mul_le_mul_right _ le).trans (by rw [one_mul]; exact h.trans (one_count U J hj))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hj]
  obtain ⟨g,hg,hh,hx⟩ := transverse _ full
  refine ⟨g (),congrFun hg (),congrFun hh (),?_⟩
  intro x
  obtain ⟨_,⟨u,hu,rfl⟩,s,hs,he⟩ := hx (copyBlock x)
  exact ⟨u,hu,s (),hs (),congrFun he ()⟩

end MovingSource
