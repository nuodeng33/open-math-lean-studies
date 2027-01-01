import SwRead

namespace ScaleWords

variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup H] [Module K H]
variable {b : H →ₗ[K] V} {t : V →ₗ[K] H}
variable {a x y u v : Module.End K V}
variable {A M N : Module.End K H}
variable {L : Submodule K (Module.End K H)}

theorem twice (s : ∀ h, b (M (M h)) = x (b (M h))) (v : Tail M A) (h : H) :
    b (M (A h)) = x (b (A h)) ∧ M (A h) = A (M h) := by
  induction v generalizing h with
  | zero => simp
  | sq => exact ⟨s (M h),rfl⟩
  | mul _ ih => exact ih (M h)
  | add _ _ ix iy =>
    obtain ⟨p,q⟩ := ix h
    obtain ⟨u,w⟩ := iy h
    constructor
    · simp only [LinearMap.add_apply,map_add,p,u]
    · simp only [LinearMap.add_apply,map_add,q,w]
  | scale c _ ih =>
    obtain ⟨p,q⟩ := ih h
    constructor
    · simp only [LinearMap.smul_apply,map_smul,p]
    · simp only [LinearMap.smul_apply,map_smul,q]

theorem read_tail (s : ∀ h, b (M (M h)) = x (b (M h))) (v : Tail M A) :
    down b t (A*M) = x * down b t A := by
  ext h
  obtain ⟨p,q⟩ := twice s v (t h)
  exact (congrArg b q.symm).trans p

theorem read_square (s : ∀ h, b (M (M h)) = x (b (M h))) :
    down b t (M*M) = x * down b t M := by
  ext h
  exact s (t h)

end ScaleWords
