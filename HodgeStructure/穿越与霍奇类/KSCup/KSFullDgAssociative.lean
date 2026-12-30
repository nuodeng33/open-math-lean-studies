import KSFullDgVertical

namespace KSDg
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R A B C E : Type} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup E] [Module R E]

theorem assoc (F : Word → (A →ₗ[R] B)) (G : Word → (B →ₗ[R] C)) (H : Word → (C →ₗ[R] E))
    (u v p q r : ℕ) (s : Word) :
    graded (u+v) (p+q) r (graded u p q F G) H s =
      graded u p (q+r) F (graded v q r G H) s := by
  have h : advance q (advance p s) = advance (p+q) s := by
    funext k
    exact congrArg s (Nat.add_assoc _ _ _).symm
  apply LinearMap.ext
  intro x
  simp only [terms,LinearMap.smul_apply,LinearMap.comp_apply,map_zsmul,
    smul_smul,←sum,h]
  rw [show (u+v+(p+q))*r+(u+p)*q=(u+p)*(q+r)+(v+q)*r by ring]

theorem gradeSign {X : Type} [AddCommGroup X] (i : Fin 4) (x : Box X) :
    (fun j => neg ((wt i+1+horizontal i)*horizontal j) • x j) = parity x :=
  funext fun j => applied x i j

/-- The second arrow's sign in all entrywise compositions. -/
theorem action (i j : Fin 4) (F : Word → (A →ₗ[R] B))
    (G : Box (Word → (B →ₗ[R] C))) (s : Word) :
    graded (wt i+1) (horizontal i) (horizontal j) F (G j) s =
      (parity (fun k => G k (advance (horizontal i) s)) j).comp (F s) := by
  rw [terms,←LinearMap.smul_comp,applied (fun k => G k (advance (horizontal i) s)) i j]

end
end KSDg