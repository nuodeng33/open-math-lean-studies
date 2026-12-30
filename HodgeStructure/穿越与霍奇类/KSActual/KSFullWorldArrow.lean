import KSFullConductorBridge

namespace KSWorld
open CategoryTheory KSProjection KSDown KSSite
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
variable (k : Fin 6) (a : Stage S A X F) (b : Stage T B Y G)

open CochainComplex.HomComplex DerivedCategory
variable {Z : V → P →+ P} {H : Transport P}
    (c : Stage U C Z H) {f : V → M →+ N} {g : V → N →+ P}
    (m : KSSections.Map S T A B 1 f) (n : intertwines F G f)
    (e : ∀ z, KSLane.signed (X z) (Y z) (f z))
    (r : KSSections.Map T U B C 1 g) (t : intertwines G H g)
    (v : ∀ z, KSLane.signed (Y z) (Z z) (g z))

def edge : ShiftedHom (Q.obj (object k a)) (Q.obj (object k b)) 1 :=
  KSJet.represented (cycle k a b m n e)

def path : ShiftedHom (Q.obj (object k a)) (Q.obj (object k c)) 2 :=
  ShiftedHom.comp (edge k a b m n e) (edge k b c r t v) (by decide)

theorem sequence : path k a b c m n e r t v=KSJet.represented (pair k a b m n e c r t v) :=
  KSJet.yoneda (cycle k a b m n e) (cycle k b c r t v)

theorem factors (w : path k a b c m n e r t v ≠ 0) :
    edge k a b m n e≠0 ∧ edge k b c r t v≠0 := by
  unfold path at w
  exact ⟨fun h => w (by rw [h,ShiftedHom.zero_comp]),
    fun h => w (by rw [h,ShiftedHom.comp_zero])⟩

theorem nonzero (p : V) [HasDerivedCategory.{1} (KSJet.Cat p)]
    (w : KSJet.two a.space b.space c.space m e r v p≠0) :
    path k a b c m n e r t v ≠ 0 := by
  rw [sequence]
  exact fun z => w (KSConductor.reduction k p a b c m n e r t v z)

end
end KSWorld