import KSFullConductorExact

namespace KSConductor
open CategoryTheory Opposite KSProjection KSDown KSSite KSValuation
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model)
open TopologicalSpace (Opens)
open KSTranslate (Transport intertwines)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {Ω Ψ : Domain} {O : Open}
    {X : V → M →+ M} {Y : V → N →+ N} {F : Transport M} {G : Transport N}
    {i j d : ℤ}

open KSStem (coefficient down)
open KSPin (piece R)
variable (k : Fin 6) (p : V) (a : Stage S A X F) (b : Stage T B Y G)

open CochainComplex.HomComplex
variable {Z : V → P →+ P} {H : Transport P}
    (c : Stage U C Z H) {f : V → M →+ N} {g : V → N →+ P}
    (m : KSSections.Map S T A B 1 f) (n : intertwines F G f)
    (e : ∀ z, KSLane.signed (X z) (Y z) (f z))
    (r : KSSections.Map T U B C 1 g) (t : intertwines G H g)
    (v : ∀ z, KSLane.signed (Y z) (Z z) (g z))

theorem globalV (i : ℤ) :
    ((pair k a b m n e c r t v : Cochain (object k a) (object k c) 2)).v i (i+2) rfl =
      graded k a b m n (show i+1=i+1 from rfl) ≫ graded k b c r t (show i+1+1=i+2 by omega) :=
  Cochain.comp_v (cochain k a b m n) (cochain k b c r t)
    (show (1:ℤ)+1=2 by decide) i (i+1) (i+2) rfl (by omega)

theorem localV (i : ℤ) :
    ((KSJet.composite a.space b.space c.space m e r v p : Cochain (KSJet.stalk a.space p) (KSJet.stalk c.space p) 2)).v i (i+2) rfl =
    ModuleCat.ofHom (KSPin.send m (show i+1=i+1 from rfl) p) ≫
      ModuleCat.ofHom (KSPin.send r (show i+1+1=i+2 by omega) p) :=
  Cochain.comp_v (KSJet.cochain a.space b.space m p) (KSJet.cochain b.space c.space r p)
    (show (1:ℤ)+1=2 by decide) i (i+1) (i+2) rfl (by omega)

theorem successive {D : Type*} [Category D] {A₁ A₂ A₃ B₁ B₂ B₃ : D}
    {m₁ : A₁ ⟶ A₂} {m₂ : A₂ ⟶ A₃} {n₁ : B₁ ⟶ B₂} {n₂ : B₂ ⟶ B₃}
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃}
    (s : f₁ ≫ n₁=m₁ ≫ f₂) (t : f₂ ≫ n₂=m₂ ≫ f₃) :
    f₁ ≫ n₁ ≫ n₂=(m₁ ≫ m₂) ≫ f₃ := by
  rw [←Category.assoc,s,Category.assoc,t,Category.assoc]

theorem intertwine (i : ℤ) :
    (identify k p a).hom.f i ≫ (atLift k p).map
        ((pair k a b m n e c r t v : Cochain (object k a) (object k c) 2).v i (i+2) rfl) =
      (KSJet.composite a.space b.space c.space m e r v p : Cochain (KSJet.stalk a.space p) (KSJet.stalk c.space p) 2).v i (i+2) rfl ≫
        (identify k p c).hom.f (i+2) := by
  change (equiv k p a i).hom ≫ (atLift k p).map _ = _ ≫ (equiv k p c (i+2)).hom
  rw [globalV,localV p a b c m e r v i,Functor.map_comp]
  exact successive
    (naturality k p a b m n (show i+1=i+1 from rfl))
    (naturality k p b c r t (show i+1+1=i+2 by omega))

end
end KSConductor