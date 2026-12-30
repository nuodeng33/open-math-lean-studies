import KSFullRegularFamilies

namespace KSRegular
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V nice reg)
open KSGerm (goodAt)
variable {M N R : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup R] [Module ℂ R]
    {I J : Type} {p : V}

theorem tuple {f : V → (I → M)} [Fintype I] (h : ∀ i, FiniteAt p (fun z => f z i)) :
    FiniteAt p f := by
  classical
  have e : f = (fun z => ∑ i, Pi.single i (f z i)) := by
    funext z
    exact (Finset.univ_sum_single _).symm
  rw [e]
  exact sum Finset.univ (fun i z => Pi.single i (f z i))
    (fun i _ => (h i).linear (LinearMap.single ℂ (fun _ => M) i))

theorem evaluate {f : V → I → M} (h : FiniteAt p f) (i : I) :
    FiniteAt p (fun z => f z i) :=
  h.linear (LinearMap.proj i)

theorem applied {f : V → M} (h : FiniteAt p f)
    (L : M →+ N) (t : ∀ (a : ℂ) x, L (a • x) = a • L x) :
    FiniteAt p (fun z => L (f z)) :=
  (fixed L t).sends h

theorem bars {n : ℕ} {w : KSUnary.Word} {f : V → M} (h : FiniteAt p f) :
    FiniteAt p (fun z => KSBar.atom n w (f z)) :=
  h.linear (Finsupp.lsingle (KSBar.segment n w))

end
end KSRegular