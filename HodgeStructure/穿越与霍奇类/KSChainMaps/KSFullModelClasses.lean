import KSFullModelResolution

namespace KSModel
open KSUnary KSBar KSCap
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (A : KSBar.Complex M) (B : KSBar.Complex N) (C : KSBar.Complex P)

open KSDg (neg)
variable {X : Type} [AddCommGroup X] (U : KSBar.Complex X)

variable {A B U}

namespace Tensor
variable (V : Tensor A B U)

def realizes (k : ℕ) (F : ℕ → Word → X) := KSSeries.total A k (V.observe F)

theorem signed {F : ℕ → Word → X} (k : ℕ) (f : respects U 1 F)
    (e : F k=0) (r : boundary U F=0) (x : KSBar.Group M) :
    B.D (V.realizes k F x) + V.realizes k F (A.D x) = 0 := by
  refine KSSeries.closed A B k (V.converts f) ?_ ?_ x
  · funext w
    rw [observe,e,Pi.zero_apply,map_zero]
    rfl
  rw [←V.chain f,r]
  funext p w
  rw [observe,Pi.zero_apply,Pi.zero_apply,map_zero]
  rfl

theorem equal {F G H : ℕ → Word → X} (k : ℕ) (h : respects U 1 H)
    (e : H k=0) (r : boundary U H=F-G) (x : KSBar.Group M) :
    B.D (V.realizes k H x) + V.realizes k H (A.D x) =
      V.realizes (k+1) F x - V.realizes (k+1) G x := by
  refine KSSeries.homotopy A B k (V.converts h) ?_ ?_ x
  · funext w
    rw [observe,e,Pi.zero_apply,map_zero]
    rfl
  rw [←V.chain h,r]
  funext p w
  exact map_sub V.read _ _

theorem evaluate {F : ℕ → Word → X} (k : ℕ) (h : ∀ p, order p (F p)) (x : M) :
    augmentation (V.realizes (k+1) F (unit x)) = V.read (F 0 0) x := by
  have a (p : ℕ) : order p (V.observe F p) :=
    fun s t e => congrArg V.read (h p s t e)
  rw [realizes,KSSeries.evaluated,Finset.sum_range_succ']
  have t : (∑ i ∈ Finset.range k, cap A (i+1) (V.observe F (i+1)) (unit x)) = 0 :=
    Finset.sum_eq_zero fun i _ => invisible A (a _) _
  rw [t,zero_add,KSCap.top A (a 0)]
  rfl

end Tensor

end
end KSModel