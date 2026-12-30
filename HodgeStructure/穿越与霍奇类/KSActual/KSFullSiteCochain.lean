import KSFullSiteComplex

namespace KSSite
open CategoryTheory Opposite KSProjection KSInvariant KSDown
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
    {k : Fin 6} {Ω Ψ : Domain} {O : Open}
    {X : V → M →+ M} {Y : V → N →+ N} {F : Transport M} {G : Transport N}
    {p : V} {i j d : ℤ}

open CochainComplex.HomComplex
variable (k : Fin 6) (a : Stage S A X F) (b : Stage T B Y G)
    {f : V → M →+ N} (m : KSSections.Map S T A B 1 f) (n : intertwines F G f)
    (e : ∀ z, KSLane.signed (X z) (Y z) (f z))

def cochain : Cochain (object k a) (object k b) 1 :=
  Cochain.mk fun _ _ h => graded k a b m n h

theorem delta (i : ℤ) :
    (δ 1 2 (cochain k a b m n)).v i (i+1+1) (by omega) =
      arrow k a b m n i ≫ diff k b (i+1) +
      diff k a i ≫ arrow k a b m n (i+1) := by
  rw [δ_v 1 2 (by decide) _ _ _ _ (i+1) (i+1) (by omega) rfl,
    show (2:ℤ).negOnePow=1 from Int.negOnePow_even 2 ⟨1,rfl⟩,one_smul,
    diffOf k b (show i+1+1=i+1+1 from rfl),diffOf k a (show i+1=i+1 from rfl)]
  rfl

include e in
theorem closed : δ 1 2 (cochain k a b m n)=0 := by
  apply Cochain.ext
  intro i j w
  have t : j=i+1+1 := by omega
  subst t
  rw [delta]
  apply mapOf k a b
  exact fun Ω => KSDown.odd a b m n k e Ω i

def cycle : Cocycle (object k a) (object k b) 1 :=
  Cocycle.mk (cochain k a b m n) 2 (by decide) (closed k a b m n e)

end
end KSSite