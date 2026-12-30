import KSFullPairsSequenced

namespace KSPairs
open KSLane KSRidge
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSBlock (defaultD)
variable {A A' B' C' : Type} [AddCommGroup A] [AddCommGroup A']
  [AddCommGroup B'] [AddCommGroup C']

open KSSpine (positive negative twoSided)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L)

theorem forward : witnessed 4 5 (positive X) := by
  obtain ⟨h,u,v,w⟩ := (twoSided X).1
  exact ⟨h,fun p => test (u p) (KSPorts.center _),
    fun i j => test (v i j) (origin _ _),fun p => test (w p) (origin _ _)⟩

theorem backward : witnessed 5 4 (negative X) := by
  obtain ⟨h,u,v,w⟩ := (twoSided X).2
  exact ⟨h,fun p => test (u p) (KSPorts.center _),
    fun i j => test (v j i) (origin _ _),fun p => test (w p) (origin _ _)⟩

theorem every : live 4 5 (positive X) ∧ live 5 4 (negative X) :=
  ⟨alive _ _ _ (forward X),alive _ _ _ (backward X)⟩

end
end KSPairs