import KSFullSpliceFormula

namespace KSSplice
open KSUnary KSOperator KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

variable {A B C X Y Z : Type}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {T : KSBar.Complex A} {U : KSBar.Complex B} {V : KSBar.Complex C}

open KSShift (columns)
variable [Module ℂ X] [Module ℂ Y]
   {r t : ℂ × ℂ} {W : KSBar.Complex Z}

def leg (L : KSModel.Tensor T U (KSShift.one X r)) (x : Word → Box X) :=
  L.realizes 3 (columns x)

omit [Module ℂ A] [Module ℂ B] in
theorem closed (L : KSModel.Tensor T U (KSShift.one X r))
    {x : Word → Box X} (a : KSShift.source r x) (v : KSBar.Group A) :
    U.D (leg L x v) + leg L x (T.D v) = 0 :=
  L.signed 3 (KSShift.pure r x a) (KSShift.outside x 3 le_rfl) (KSShift.closed r x a) v

theorem binary (L : KSModel.Tensor T U (KSShift.one X r))
    (R : KSModel.Tensor U V (KSShift.one Y t))
    (D : KSModel.Tensor T V W) (f : Box X → A →ₗ[ℂ] B) (g : Box Y → B →ₗ[ℂ] C)
    (l : ∀ a, L.read a = (f a).toAddMonoidHom)
    (k : ∀ a, R.read a = (g a).toAddMonoidHom)
    (x : Word → Box X) (y : Word → Box Y) (H : ℕ → Word → Z)
    (a : KSShift.source r x) (b : KSShift.source t y)
    (j : ∀ n s, D.read (H n s) = (KSDg.full f g x y n s).toAddMonoidHom) :
    (leg R y).comp (leg L x) = D.realizes 5 H := by
  have e (q : ℕ) (t : 3 ≤ q) : R.observe (columns y) q = 0 := by
    funext w
    rw [KSModel.Tensor.observe,KSShift.outside y q t,Pi.zero_apply,map_zero]
    rfl
  have v := KSSeries.compose T U (L.converts (KSShift.pure _ _ a))
    (R.converts (KSShift.pure _ _ b)).1 e
  rw [leg,leg,KSModel.Tensor.realizes,KSModel.Tensor.realizes,←v]
  apply congrArg (KSSeries.total T 5)
  have h₁ : L.observe (columns x) = basic f x := funext fun _ => funext fun _ => l _
  have h₂ : R.observe (columns y) = basic g y := funext fun _ => funext fun _ => k _
  rw [h₁,h₂]
  exact funext fun n => funext fun s => (formula f x g y n s).trans (j n s).symm

end
end KSSplice