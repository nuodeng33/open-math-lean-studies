import KSFullLocalProducts
import KSFullHomAction
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.StdBasis

namespace KSKoszul

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
   [Module R M] [Module R N]
variable {f g : R × R}

theorem ideal_linear (q : M →ₗ[R] N) {x : M} (h : ideal f x) : ideal f (q x) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨q a,q b,by rw [map_add,map_smul,map_smul]⟩

theorem coordinateIdeal {I : Type*} (x : I → M) :
    ideal f x ↔ ∀ i, ideal f (x i) := by
  constructor
  · rintro ⟨a,b,rfl⟩ i
    exact ⟨a i,b i,rfl⟩
  · intro h
    choose a b e using h
    exact ⟨a,b,funext e⟩

theorem sequencePi (h : Sequence f g M) (I : Type*) : Sequence f g (I → M) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro x e
    funext i
    exact h.start.first _ (congrFun e i)
  · intro x y e
    have k (i : I) := h.start.next (x i) (y i) (congrFun e i)
    choose a ea using k
    exact ⟨a,funext ea⟩
  · intro x e
    exact (coordinateIdeal x).mpr fun i =>
      h.third _ ((coordinateIdeal _).mp e i)
  · intro x y e
    have k (i : I) := h.fourth (x i) (y i) ((coordinateIdeal _).mp e i)
    choose a ea using k
    exact ⟨a,(coordinateIdeal _).mpr ea⟩

theorem sequenceBack (q : M ≃ₗ[R] N) (h : Sequence f g N) : Sequence f g M := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro x e
    apply q.injective
    rw [map_zero]
    exact h.start.first _ (by rw [←map_smul,e,map_zero])
  · intro x y e
    obtain ⟨z,hz⟩ := h.start.next (q x) (q y) (by rw [←map_smul,←map_smul,e])
    exact ⟨q.symm z,by rw [←map_smul,←hz,q.symm_apply_apply]⟩
  · intro x e
    have v := ideal_linear q.toLinearMap e
    rw [map_smul] at v
    have k := ideal_linear q.symm.toLinearMap (h.third _ v)
    simpa using k
  · intro x y e
    have v := ideal_linear q.toLinearMap e
    rw [map_sub,map_smul,map_smul] at v
    obtain ⟨z,hz⟩ := h.fourth _ _ v
    have k := ideal_linear q.symm.toLinearMap hz
    rw [map_sub,map_smul] at k
    exact ⟨q.symm z,by simpa using k⟩

theorem sequenceFree (h : Sequence f g R) (P : Type*) [AddCommGroup P]
    [Module R P] [Module.Free R P] [Module.Finite R P] : Sequence f g P :=
  sequenceBack (Module.Free.chooseBasis R P).equivFun (sequencePi h _)

end KSKoszul
