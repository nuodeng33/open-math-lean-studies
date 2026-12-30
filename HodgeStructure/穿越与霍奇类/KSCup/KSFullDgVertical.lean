import KSFullDgHorizontal

namespace KSDg
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R A B C E : Type} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup E] [Module R E]

def homD (a : Module.End R A) (b : Module.End R B) (u : ℕ) (F : A →ₗ[R] B) :
    A →ₗ[R] B := b.comp F - neg u • (F.comp a)

theorem homDScale (a : Module.End R A) (b : Module.End R B) (u : ℕ)
    (k : ℤ) (F : A →ₗ[R] B) :
    homD a b u (k • F) = k • homD a b u F := by
  apply LinearMap.ext
  intro t
  simp [homD,smul_sub,smul_comm k]

theorem homDFactors (a : Module.End R A) (b : Module.End R B) (c : Module.End R C)
    (u v : ℕ) (F : A →ₗ[R] B) (G : B →ₗ[R] C) :
    homD a c (u+v) (G.comp F) = (homD b c v G).comp F + neg v • G.comp (homD a b u F) := by
  apply LinearMap.ext
  intro t
  simp [homD,sum,smul_sub,mul_smul,smul_comm (neg u) (neg v)]

theorem verticalD (a : Module.End R A) (b : Module.End R B) (c : Module.End R C)
    (F : Word → (A →ₗ[R] B)) (G : Word → (B →ₗ[R] C)) (u v p q : ℕ) (s : Word) :
    homD a c (u+v) (graded u p q F G s) =
      graded u p q F (fun t => homD b c v (G t)) s +
      neg (v+q) • graded (u+1) p q (fun t => homD a b u (F t)) G s := by
  simp only [terms,homDScale,
    homDFactors a b c,smul_add,smul_smul,←sum]
  rw [show (v+q)+((u+1+p)*q) = ((u+p)*q+v)+2*q by ring,offset]

end
end KSDg