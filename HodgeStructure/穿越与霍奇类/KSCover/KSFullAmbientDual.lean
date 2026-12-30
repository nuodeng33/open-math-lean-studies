import KSFullAmbientProjection

namespace KSAmbient
open KSGerm KSKoszul KSLive
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def result (A : Step R M N) :=
   (Step.extend S A).strong ∧
   (Step.append F (Step.extend S A)).strong ∧
   (Step.append G (Step.extend S A)).strong ∧
   (Step.append F (Step.append G (Step.extend S A))).strong

theorem expand (A : Step R M N) (u : A.chain) (s : A.cert) :
    result A := by
  have h := Step.tensor forget A u s
  have i := h.2 F (forgetExtra 2) (forgetExtra 3)
  have j := h.2 G (forgetExtra 0) (forgetExtra 1)
  exact ⟨h.1,i.1,j.1,j.2 F (forgetExtra 2) (forgetExtra 3)⟩

def turned (A : Step R M N) : Step R (Module.Dual R N) (Module.Dual R M) :=
  ⟨A.e.dualMap,A.d.dualMap,A.a.dualMap⟩

theorem turnSquare (d : Module.End R M) (h : ∀ x, d (d x) = 0)
    (φ : Module.Dual R M) : d.dualMap (d.dualMap φ) = 0 := by
  apply LinearMap.ext
  intro x
  change φ (d (d x)) = 0
  rw [h,map_zero]

theorem turnChain (A : Step R M N) (u : A.chain) :
    (turned A).chain := ⟨turnSquare _ u.2,turnSquare _ u.1⟩

theorem oneFromMany (d : Module.End R M) (e : Module.End R N) (a : M →ₗ[R] N)
    (p : ∀ n : ℕ, ¬nullOne R (many (Fin (n+1)) d) (many (Fin (n+1)) e)
      (many (Fin (n+1)) a)) : ¬nullOne R d e a := by
  rintro ⟨H,h⟩
  let W : (Fin (0+1) → M) →ₗ[R] (Fin (0+1) → N) :=
    LinearMap.pi fun i => H.comp (LinearMap.proj i)
  exact p 0 ⟨W,fun x => funext fun i => h (x i)⟩

def either (b : Bool) (A : Step R M N) :=
  if b then result (turned A) else result A

theorem concrete (b : Bool) (d : Module.End R M) (e : Module.End R N)
    (a : M →ₗ[R] N) (u : ∀ x, d (d x) = 0) (v : ∀ y, e (e y) = 0)
    (h : visible b d e a) : either b ⟨d,e,a⟩ := by
  cases b
  · exact expand _ ⟨u,v⟩ ⟨h.1,oneFromMany _ _ _ h.2⟩
  exact expand _ (turnChain _ ⟨u,v⟩) ⟨h.1,oneFromMany _ _ _ h.2⟩

end
end KSAmbient