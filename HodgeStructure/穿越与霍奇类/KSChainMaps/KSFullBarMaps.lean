import KSFullBarTerms

namespace KSBar
open KSUnary Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

def extend (u : ℕ → Word → M →+ N) : Group M →+ N :=
  Finsupp.liftAddHom (fun t => u t.1 (read t))

theorem applied (u : ℕ → Word → M →+ N)
    (h : ∀ n, order n (u n)) (n : ℕ) (w : Word) (x : M) :
    extend u (atom n w x) = u n w x := by
  change Finsupp.liftAddHom (fun t : Basis => u t.1 (read t))
    (Finsupp.single (segment n w) x) = _
  rw [Finsupp.liftAddHom_apply_single]
  exact DFunLike.congr_fun (h n _ _ (during n w)) x

theorem determine {a b : Group M →+ N}
    (h : ∀ n w x, a (atom n w x) = b (atom n w x)) : a=b := by
  apply Finsupp.addHom_ext
  intro t x
  have y := h t.1 (read t) x
  rwa [atom,reconstruct] at y

def dropFace (n i : ℕ) (w : Word) : M →+ Group M :=
  KSDg.neg i • atom n (omitAt i w)

def remove (n : ℕ) (w : Word) : M →+ Group M :=
  ∑ i ∈ range (n+2), dropFace n i w

def face (n : ℕ) (w : Word) : M →+ Group M := match n with
  | 0 => 0
  | n+1 => remove n w

theorem reads (n : ℕ) : order n (face (M:=M) n) := by
  intro w t h
  cases n with
  | zero => rfl
  | succ n =>
    simp only [face,remove,dropFace]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (KSDg.neg i • ·)
    apply respects
    intro j e
    rw [omitAt,omitAt]
    exact h (if j < i then j else j+1) (by split <;> omega)

end
end KSBar