import KSFullSeriesProduct

namespace KSSeries
open KSUnary KSBar KSCap Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (A : KSBar.Complex M) (B : KSBar.Complex N) (C : KSBar.Complex P)

open KSDg (neg)

def sumMap (k : ℕ) : Array M N →+ (KSBar.Group M →+ KSBar.Group N) :=
  ⟨⟨total A k,totalZero _ _⟩,totalAdd _ _⟩

theorem kernel (F : Array M N) (G : Array N P)
    (d : ℕ) (e : ∀ q, 3≤q → G q=0) :
    total A 5 (cup F G d) =
      ∑ p ∈ range 3, ∑ q ∈ range 3, op A (p+q) (multiply (d+p) p q (F p) (G q)) := by
  change sumMap A 5 (∑ p ∈ range 3, bucket F G d p) = _
  rw [map_sum]
  exact sum_congr rfl fun p h => contribution A F G _ _ (mem_range.mp h) e

theorem compose {F : Array M N} {G : Array N P} {d : ℕ}
    (a : valid A B d F) (b : ∀ q, order q (G q)) (e : ∀ q, 3≤q → G q=0) :
    total A 5 (cup F G d) = (total B 3 G).comp (total A 3 F) := by
  rw [kernel A F G d e]
  apply AddMonoidHom.ext
  intro x
  rw [AddMonoidHom.comp_apply,evaluated A,map_sum,AddMonoidHom.finsetSum_apply]
  apply sum_congr rfl
  intro p _
  rw [evaluated,AddMonoidHom.finsetSum_apply]
  apply sum_congr rfl
  intro q _
  exact DFunLike.congr_fun (composed A B (a.1 p) (b q) (a.2 p)).symm x

end
end KSSeries