import KSFullPatchingFormula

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

include u in
theorem rightDegree (x : degree U S A i) (y : above k Ω) :
    formula (F:=F) h x y ∈ A i := by
  simpa only [formula,add_zero] using
    (u.equiv.grade (h.coords y).1 (h.coords y).2.val).degree i _ (x.property.1 (h.coords y).2)

include u in
theorem holomorphic (x : degree U S A i) (z : V) (p : z ∈ above k Ω) :
    S.ok z (KSSections.extend (above k Ω) (formula (F:=F) h x)) := by
  let y : above k Ω := ⟨z,p⟩
  let a := (h.coords y).1
  have t : shift (-a) z ∈ U := h.preimage y
  have g := (u.equiv.hol a).sends (x.property.2 (shift (-a) z) t)
  apply S.equal (u.slides (-a) z _ g)
  filter_upwards [(above k Ω).isOpen.mem_nhds p,
    (KSPlane.shiftAnalytic (-a)).continuous.continuousAt.preimage_mem_nhds
      (U.isOpen.mem_nhds t)] with w r d
  have c : shift (-a) w ∈ U := d
  rw [Function.comp_apply,KSSections.inside U _ c,KSSections.inside _ _ r,
    localFormula h x a r c]

def write (i : ℤ) (x : degree U S A i) : fixed k Ω u i :=
  ⟨⟨formula (F:=F) h x,rightDegree h u x,holomorphic h u x⟩,label h u x⟩

theorem rightInv (x : degree U S A i) : read h u i (write h u i x)=x :=
  Subtype.ext (funext (atCenter h u x))

theorem retract (x : fixed k Ω u i) : write h u i (read h u i x)=x := by
  apply KSDown.ext u
  intro y
  exact (x.property (h.coords y).1 (h.up (h.coords y).2)).symm.trans
    (congrArg x.val.val (h.coordsEq y))

end
end KSPatching