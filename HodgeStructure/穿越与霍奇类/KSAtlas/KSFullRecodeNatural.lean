import KSFullRecodeBasic

namespace KSRecode
open KSUnary KSBar Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N X : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup X]
variable (Q : Δ →+ Δ)

variable (A : KSBar.Complex M) {B : KSBar.Complex N} {C : KSBar.Complex X}

theorem commute (x : KSBar.Group M) : A.D (bar Q x) = bar Q (A.D x) := by
  rw [KSBar.Complex.D,AddMonoidHom.add_apply,AddMonoidHom.add_apply,map_add,
    AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,overBar,overBar,faceBar]

theorem moves (f : M →+ N) (a : Δ) :
    (bar Q).comp (KSAction.slide a f) = (KSAction.slide (Q a) f).comp (bar Q) := by
  apply determine
  intro n w v
  have e : Q ∘ addAll (-a) w = addAll (-(Q a)) (Q ∘ w) := by
    funext i
    simp [addAll]
  rw [AddMonoidHom.comp_apply,KSAction.onAtom,generator,e,AddMonoidHom.comp_apply,
    generator,KSAction.onAtom]

theorem intertwine {p : ℕ} (F : Word → M →+ N) (h : order p F) (x : KSBar.Group M) :
    bar Q (KSCap.cap A p (fun w => F (Q ∘ w)) x) = KSCap.cap A p F (bar Q x) := by
  have e : order p (fun w => F (Q ∘ w)) :=
    fun s t g => h _ _ (fun i u => congrArg Q (g i u))
  have r : (bar Q).comp (KSCap.cap A p (fun w => F (Q ∘ w))) =
      (KSCap.cap A p F).comp (bar Q) := by
    apply determine
    intro n w v
    rw [AddMonoidHom.comp_apply,KSCap.evaluate A e,AddMonoidHom.comp_apply,
      generator,KSCap.evaluate A h]
    split
    · rw [map_zsmul,generator]
      rfl
    exact map_zero _
  exact DFunLike.congr_fun r x

theorem realizes (K : KSModel.Tensor A B C)
    (F : ℕ → Word → X) (h : ∀ p, order p (F p)) (k : ℕ) :
    (bar Q).comp (K.realizes k (fun p w => F p (Q ∘ w))) =
      (K.realizes k F).comp (bar Q) := by
  apply AddMonoidHom.ext
  intro x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,KSModel.Tensor.realizes,
    KSModel.Tensor.realizes,KSSeries.evaluated,KSSeries.evaluated,map_sum]
  exact sum_congr rfl fun p _ => intertwine Q A (K.observe F p)
    (fun s t g => congrArg K.read (h p s t g)) x

end
end KSRecode