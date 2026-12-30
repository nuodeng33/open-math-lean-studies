import KSFullDownPair

namespace KSPatching
open KSProjection KSInvariant KSRegular KSTranslate KSDown
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSSections (Open degree)
open KSLevel (Weight)
open KSPatch (D)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {k : Fin 6} {Ω Ψ Θ : Domain} {U : Open}
    {S : Model M} {T : Model N} {R : Model P} {i j d : ℤ}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {X : V → M →+ M} {Y : V → N →+ N} {Z : V → P →+ P}
    {F : Transport M} {G : Transport N} {H : Transport P}

variable (h : Sheet k Ω U) (u : Stage S A X F) (v : Stage T B Y G)

def read (i : ℤ) : fixed k Ω u i →ₛₗ[chartRing h] degree U S A i where
  toFun f := KSSections.restrict h.bound f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem readValue (x : fixed k Ω u i) (z : U) :
    (read h u i x).val z = x.val.val (h.up z) := rfl

def formula (x : degree U S A i) (y : above k Ω) : M :=
  F (h.coords y).1 (h.coords y).2.val (x.val (h.coords y).2)

theorem localFormula (x : degree U S A i) (a : Δ) {z : V} (p : z ∈ above k Ω)
    (q : shift (-a) z ∈ U) :
    formula (F:=F) h x ⟨z,p⟩=F a (shift (-a) z) (x.val ⟨shift (-a) z,q⟩) := by
  rw [formula,h.localFormula a p q]

include u in
theorem label (x : degree U S A i) (a : Δ) (y : above k Ω) :
    formula (F:=F) h x (deck a y)=F a y.val (formula (F:=F) h x y) := by
  have r : shift (h.coords y).1 (h.coords y).2.val = y.val :=
    congrArg Subtype.val (h.coordsEq y)
  rw [formula,formula,shifted]
  dsimp only
  rw [u.equiv.data.comp,r]

include u in
theorem atCenter (x : degree U S A i) (z : U) :
    formula (F:=F) h x (h.up z)=x.val z := by
  rw [formula,h.center]
  exact u.equiv.data.start _ _

end
end KSPatching