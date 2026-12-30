import KSFullJetObjects

namespace KSJet
open CategoryTheory CochainComplex.HomComplex KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSRegular (Model simple each)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {p : V} {i j d : ℤ}

variable {X : V → M →+ M} {Y : V → N →+ N} {Z : V → P →+ P}
    {F : V → M →+ N} {G : V → N →+ P}
    (u : KSSections.Complex S A X) (v : KSSections.Complex T B Y)
    (w : KSSections.Complex U C Z)

def cochain (a : KSSections.Map S T A B d F) (p : V) :
    Cochain (stalk u p) (stalk v p) d :=
  Cochain.mk fun _ _ h => ModuleCat.ofHom (send a h p)

def atGrade (t : Cochain (stalk u p) (stalk v p) d) (e : i+d=j) :
    piece p S A i →ₗ[R p] piece p T B j := (t.v i j e).hom

theorem applied (a : KSSections.Map S T A B d F) (p : V) (e : i+d=j) :
    atGrade u v (cochain u v a p) e=send a e p := rfl

theorem injective {a b : Cochain (stalk u p) (stalk v p) d}
    (h : ∀ i j (e : i+d=j), atGrade u v a e=atGrade u v b e) : a=b := by
  apply Cochain.ext
  intro i j e
  exact ModuleCat.hom_ext (h i j e)

theorem delta (t : Cochain (stalk u p) (stalk v p) 1) (e : i+2=j) :
    atGrade u v (δ 1 2 t) e =
      (send (KSSections.moves v) (show i+1+1=j by omega) p).comp
        (atGrade u v t (show i+1=i+1 from rfl)) +
      (atGrade u v t (show i+1+1=j by omega)).comp (send (KSSections.moves u) rfl p) := by
  unfold atGrade
  rw [δ_v 1 2 (by decide) t i j e (i+1) (i+1) (by omega) rfl,
    show (2:ℤ).negOnePow=1 from Int.negOnePow_even 2 ⟨1,rfl⟩,one_smul,
    derivative v p (show i+1+1=j by omega),derivative u p (show i+1=i+1 from rfl)]
  rfl

theorem multiplied (t : Cochain (stalk u p) (stalk v p) 1)
    (r : Cochain (stalk v p) (stalk w p) 1) (e : i+2=j) :
    atGrade u w (t.comp r (show (1:ℤ)+1=2 by decide)) e=
      (atGrade v w r (show i+1+1=j by omega)).comp
        (atGrade u v t (show i+1=i+1 from rfl)) := by
  unfold atGrade
  rw [Cochain.comp_v t r _ i (i+1) j rfl (by omega)]
  rfl

end
end KSJet