import KSFullLineagePieces

namespace KSLineage
open KSProjection KSInvariant KSDown KSStem KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model germ)
open KSSections (Open degree)
open KSTranslate (Transport intertwines)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {Ω Ψ : Domain} {O : Open}
    {X : V → M →+ M} {Y : V → N →+ N} {F : Transport M} {G : Transport N}
    {i j d : ℤ}

variable (k : Fin 6) (p : V)

variable (a : Stage S A X F) (b : Stage T B Y G) {f : V → M →+ N}
    (u : KSSections.Map S T A B 1 f) (v : intertwines F G f)
    (e : ∀ z, KSLane.signed (X z) (Y z) (f z))

def matched :=
  (∀ i, sectionStalk k p a i) ∧ (∀ i, sectionStalk k p b i) ∧
  ∀ {O : Domain} (i : ℤ) (h : planeMap k p ∈ O) (x : fixed k O a i),
    down k h (KSDown.send a b u v k O i x) = KSJet.atGrade a.space b.space
      (KSJet.cycle a.space b.space u e p) (show i+1=i+1 from rfl) (down k h x)

theorem agree : matched k p a b u v e :=
  ⟨modules k p a,modules k p b,fun _ h x => commute u v h x⟩

end
end KSLineage