import KSFullActionSlide

namespace KSAction
open KSUnary KSBar KSCap Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (a : Δ) (f : M →+ N)

variable (A : KSBar.Complex M) (B : KSBar.Complex N)

def compatible :=
  (∀ x, f (A.P x) = B.P (f x)) ∧ (∀ x, f (A.d x) = B.d (f x))

theorem chain (h : compatible f A B) (x : KSBar.Group M) :
    slide a f (A.D x) = B.D (slide a f x) := by
  rw [KSBar.Complex.D,KSBar.Complex.D,AddMonoidHom.add_apply,AddMonoidHom.add_apply,map_add,
    AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,overSlide a f _ _ h.2,
    ←commute,overSlide a f _ _ h.1]

theorem grades (h : compatible f A B) (n : ℕ) (x : M) :
    f (grade A n x) = grade B n (f x) := by
  induction n with
  | zero => rfl
  | succ n t => rw [gradeSucc,gradeSucc,h.1,t]

variable {Q : Type} [AddCommGroup Q] (g : P →+ Q)

theorem capSlide {p : ℕ} {F : Word → M →+ P} {G : Word → N →+ Q}
    (h : compatible f A B) (u : order p F) (v : order p G)
    (t : ∀ s x, g (F (addAll a s) x) = G s (f x)) (x : KSBar.Group M) :
    slide a g (cap A p F x) = cap B p G (slide a f x) := by
  have k : (slide a g).comp (cap A p F) = (cap B p G).comp (slide a f) := by
    apply determine
    intro n w z
    have r := t (addAll (-a) w) (grade A p z)
    rw [show addAll a (addAll (-a) w)=w by funext i; simp [addAll],grades f A B h] at r
    rw [AddMonoidHom.comp_apply,KSCap.evaluate A u,
      AddMonoidHom.comp_apply,onAtom,KSCap.evaluate B v]
    split
    · rw [map_zsmul,onAtom,r]
      rfl
    exact map_zero _
  exact DFunLike.congr_fun k x

end
end KSAction