import KSFullModelClasses

namespace KSModel
open KSUnary KSBar KSCap
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (A : KSBar.Complex M) (B : KSBar.Complex N) (C : KSBar.Complex P)

open KSDg (neg)
variable {X : Type} [AddCommGroup X] (U : KSBar.Complex X)

def null (L : KSBar.Group M →+ KSBar.Group N) :=
  ∃ H : KSBar.Group M →+ KSBar.Group N, ∀ x, L x = B.D (H x)+H (A.D x)

variable {A B U}
namespace Tensor
variable (V : Tensor A B U)

theorem obstruction {F : ℕ → Word → X} (k : ℕ) (h : ∀ p, order p (F p))
    {x : M} (c : A.d x = 0) (r : ¬∃ t, B.d t = V.read (F 0 0) x) :
    ¬null A B (V.realizes (k+1) F) := by
  rintro ⟨H,y⟩
  have z := congrArg augmentation (y (unit x))
  rw [A.sectionMap,c,map_zero,map_zero,add_zero,B.commute,V.evaluate _ h] at z
  exact r ⟨_,z.symm⟩

theorem detects {F : ℕ → Word → X} (k : ℕ) (h : ∀ p, order p (F p))
    (a : A.d = 0) (b : B.d = 0) (v : V.read (F 0 0) ≠ 0) :
    ¬null A B (V.realizes (k+1) F) := by
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp v
  refine V.obstruction k h (x:=x) (by rw [a];rfl) ?_
  rintro ⟨t,e⟩
  rw [b] at e
  exact hx e.symm

theorem homologous {F G H : ℕ → Word → X} (k : ℕ) (h : respects U 1 H)
    (e : H k=0) (r : boundary U H=F-G) :
    null A B (V.realizes (k+1) F - V.realizes (k+1) G) :=
  ⟨V.realizes k H,fun x => (V.equal k h e r x).symm⟩

end Tensor

end
end KSModel