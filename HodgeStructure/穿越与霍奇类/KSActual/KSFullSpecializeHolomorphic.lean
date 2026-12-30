import KSFullSpecializeEvaluate

namespace KSSpecialize
open Filter Topology KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period displacement)
open KSRegular (FiniteAt)
variable {I J : Type}

variable {M : Type} [AddCommGroup M] [Module ℂ M]

def regular (x : V → J → M) :=
  ∀ᶠ z in 𝓝 0, ∀ j, FiniteAt z (fun t => x t j)

theorem criterion {x : V → J → ℂ} : regular x ↔ uniform x := by
  constructor
  · intro h
    filter_upwards [h] with z u j
    exact (KSRegular.scalarIff.mp (u j)).self_of_nhds
  intro h
  filter_upwards [eventually_eventually_nhds.mpr h] with z q j
  exact KSRegular.scalarIff.mpr (q.mono fun _ w => w j)

theorem tuple [Fintype I] {x : V → J → I → M} :
    regular x ↔ ∀ i, regular (fun z j => x z j i) := by
  constructor
  · intro h i
    filter_upwards [h] with z q j
    exact KSRegular.evaluate (q j) i
  intro h
  filter_upwards [eventually_all.mpr h] with z q j
  exact KSRegular.tuple (fun i => q i j)

def vector (x : Box (Family J)) (z : V) (j : J) : Box ℂ := fun i => read z j (x i)

def array (x : Both (Family J)) (z : V) (j : J) : Both ℂ := fun i l => read z j (x i l)

theorem vectorGood (x : Box (Family J)) : regular (vector x) :=
  tuple.mpr fun i => criterion.mpr (x i).property

theorem arrayGood (x : Both (Family J)) : regular (array x) :=
  tuple.mpr fun i => vectorGood (x i)

theorem asVector {x : V → J → Box ℂ} (h : regular x) : ∃ y, vector y=x := by
  exact ⟨fun i => ⟨_,criterion.mp (tuple.mp h i)⟩,rfl⟩

theorem asArray {x : V → J → Both ℂ} (h : regular x) : ∃ y, array y=x := by
  exact ⟨fun i l => ⟨_,criterion.mp (tuple.mp (tuple.mp h i) l)⟩,rfl⟩

end
end KSSpecialize