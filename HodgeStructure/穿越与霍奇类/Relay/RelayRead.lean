import RelayProject

open Module LinearMap
noncomputable section
namespace Relay

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable {B : Form K V} {G : Form K W} {C : V →ₗ[K] W} {D : W →ₗ[K] V}


theorem recover [FiniteDimensional K V] (adj : dual B G C D) :
    ∃ u ∈ powers (D.comp C), ∀ x,
      let z := u (D (C x))
      C z = C x ∧ u (D (C z)) = z ∧ B.b x z = B.b z z ∧
      (C x ≠ 0 → z ≠ 0 ∧ B.b x z ≠ 0) := by
  obtain ⟨u,hu,h⟩ := preserve adj
  refine ⟨u,hu,?_⟩
  intro x
  let z := u (D (C x))
  have r : C z = C x := h x
  have le : z = D (C (u x)) := (swap _ _ hu x).symm
  have val : B.b x z = B.b z z := by
    calc
      B.b x z = G.b (C x) (C (u x)) := by rw [le,adj]
      _ = G.b (C z) (C (u x)) := by rw [r]
      _ = B.b z z := by rw [← adj, ← le]
  refine ⟨r,congrArg (fun t => u (D t)) r,val,?_⟩
  intro hne
  have s : z ≠ 0 := by
    intro a
    exact hne (by rw [← r,a,map_zero])
  exact ⟨s,fun e => s (B.sep _ (val ▸ e))⟩

end Relay
end
