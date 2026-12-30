import KSFullDownRestriction

namespace KSDown
open KSProjection KSInvariant KSRegular KSTranslate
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

variable {u : Stage S A X F} {I : Type} (O : I → Domain)
    (inc : ∀ j, O j ≤ Ω) (s : ∀ j, fixed k (O j) u i)

def agrees := KSSections.compatible (above k ∘ O) (fun j => (s j).val)

theorem sheaf (e : ∀ y ∈ Ω, ∃ j, y ∈ O j) (m : agrees O s) :
    ∃! f : fixed k Ω u i, ∀ j, restrict (inc j) f = s j := by
  have c : ∀ z ∈ above k Ω, ∃ j, z ∈ (above k ∘ O) j := fun z h => e (planeMap k z) h
  obtain ⟨f,q,t⟩ := KSSections.sheaf (above k ∘ O) (fun j => upper k (inc j))
    (fun j => (s j).val) c m
  have b : f ∈ fixed k Ω u i := by
    intro a x
    obtain ⟨j,v⟩ := c x.val x.property
    let z : above k (O j) := ⟨x.val,v⟩
    have y := congrArg Subtype.val (q j)
    exact (congrFun y (deck a z)).trans (((s j).property a z).trans
      (congrArg (F a x.val) (congrFun y z).symm))
  exact ⟨⟨f,b⟩,fun j => Subtype.ext (q j),
    fun g l => Subtype.ext (t g.val (fun j => congrArg Subtype.val (l j)))⟩

end
end KSDown