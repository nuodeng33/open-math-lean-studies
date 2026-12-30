import KSFullAmbientBase

namespace KSAmbient
open KSLocal KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R S M N P Q : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module S P] [AddCommGroup Q] [Module S Q]
variable [Algebra R S] [Module R P] [Module R Q]
    [IsScalarTower R S P] [IsScalarTower R S Q]

namespace Step

def strong (B : Step S P Q) :=
  B.chain ∧ B.closed ∧
    ∀ n : ℕ, ¬nullOne S (KSLive.many (Fin (n+1)) B.d)
      (KSLive.many (Fin (n+1)) B.e) (KSLive.many (Fin (n+1)) B.a)

theorem duplicate (B : Step S P Q) (sq : B.chain) (h : B.cert) : B.strong :=
  ⟨sq,h.1,fun _ => KSLive.replicate _ _ _ h.2 _⟩

def levels (ρ : S →ₐ[R] R) (B : Step S P Q) :=
  B.strong ∧ ∀ f : S × S, ρ f.1 = 0 → ρ f.2 = 0 →
    (append f B).strong ∧ ∀ g : S × S, ρ g.1 = 0 → ρ g.2 = 0 →
      (append g (append f B)).strong

theorem survives {ρ : S →ₐ[R] R} {A : Step R M N} {B : Step S P Q}
    (h : A.live) (t : tests ρ A B) (sq : B.chain) (u : B.closed) :
    levels ρ B := by
  refine ⟨duplicate _ sq ⟨u,testLive h t⟩,fun f a b => ?_⟩
  have c := appendClosed B u f
  have d := appendChain B sq f
  have p := testNext t f a b
  have q := flipLive _ h
  refine ⟨duplicate _ d ⟨c,testLive q p⟩,fun g i j => ?_⟩
  exact duplicate _ (appendChain _ d _) ⟨appendClosed _ c _,
     testLive (flipLive _ q) (testNext p g i j)⟩

theorem tensor (ρ : S →ₐ[R] R) (A : Step R M N) (s : A.chain) (h : A.cert) :
    levels ρ (extend S A) :=
  survives h.2 (testBase ρ A) (extendChain S A s) (extendClosed S A h.1)

end Step

end
end KSAmbient