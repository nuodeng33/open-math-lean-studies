import KSFullCapGenerator

namespace KSCap
open KSUnary KSBar Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (A : KSBar.Complex M) (B : KSBar.Complex N) (C : KSBar.Complex P)

def homogeneous (u : ℕ) (F : Word → M →+ N) :=
  ∀ s x, B.P (F s x) = KSDg.neg u • F s (A.P x)

theorem commute {u : ℕ} {F : Word → M →+ N} (h : homogeneous A B u F)
    (q : ℕ) (s : Word) (x : M) :
    grade B q (F s x) = KSDg.neg (u*q) • F s (grade A q x) := by
  induction q generalizing x with
  | zero => simp [gradeZero,KSDg.neg]
  | succ q e =>
    rw [gradeSucc,e,map_zsmul,h,gradeSucc,mul_add,mul_one,KSDg.sum,mul_smul]

def multiply (u p q : ℕ) (F : Word → M →+ N) (G : Word → N →+ P) (s : Word) : M →+ P :=
  KSDg.neg ((u+p)*q) • (G (advance p s)).comp (F s)

theorem depends {p q : ℕ} (u : ℕ) {F : Word → M →+ N} {G : Word → N →+ P}
    (h : order p F) (k : order q G) : order (p+q) (multiply u p q F G) := by
  intro s t e
  rw [multiply,multiply,h s t (fun i v => e i (by omega)),
    k (advance p s) (advance p t) (fun j v => e (p+j) (by omega))]

theorem advanceAdvance (p q : ℕ) (s : Word) :
    advance q (advance p s) = advance (p+q) s := by
  funext k
  exact congrArg s (Nat.add_assoc _ _ _).symm

end
end KSCap