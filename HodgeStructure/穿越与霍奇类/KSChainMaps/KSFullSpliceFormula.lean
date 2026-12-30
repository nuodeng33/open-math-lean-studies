import KSFullUnrollAll

namespace KSSplice
open KSUnary KSOperator KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

variable {A B C X Y Z : Type}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {T : KSBar.Complex A} {U : KSBar.Complex B} {V : KSBar.Complex C}

open KSSeries (bucket)
variable (f : Box X → A →ₗ[ℂ] B) (x : Word → Box X)
    (g : Box Y → B →ₗ[ℂ] C) (y : Word → Box Y)

def basic : KSSeries.Array A B :=
  fun p s => (f (sheet p (x s))).toAddMonoidHom

theorem one (n p : ℕ) (s : Word) (a : A) :
    bucket (basic f x) (basic g y) 1 p n s a =
      (if p ≤ n then
        KSDg.graded (p+1) p (n-p) (fun t => f (sheet p (x t)))
          (fun t => g (sheet (n-p) (y t))) s else 0) a := by
  unfold bucket
  split
  · rw [add_comm 1,KSDg.terms]
    rfl
  rfl

theorem formula (n : ℕ) (s : Word) :
    KSSeries.cup (basic f x) (basic g y) 1 n s =
      (KSDg.full f g x y n s).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro a
  simp only [KSSeries.cup,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    zero_add,Pi.add_apply,AddMonoidHom.add_apply,one,KSDg.full,Fin.sum_univ_three]
  rfl

end
end KSSplice