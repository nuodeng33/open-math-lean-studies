import KSFullDownChain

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

variable {Q : Type} [AddCommGroup Q] [Module ℂ Q]
    {R' : Model Q} {C' : Weight Q} {Z' : V → Q →+ Q} {H' : Transport Q}
    (u : Stage S A X F) (v : Stage T B Y G) (w : Stage R C Z H) (w' : Stage R' C' Z' H')
    {f : V → M →+ P} {g : V → P →+ N} {f' : V → M →+ Q} {g' : V → Q →+ N}
    (p : KSSections.Map S R A C 1 f) (q : KSSections.Map R T C B 1 g)
    (p' : KSSections.Map S R' A C' 1 f') (q' : KSSections.Map R' T C' B 1 g')
    (a : intertwines F H f) (b : intertwines H G g)
    (a' : intertwines F H' f') (b' : intertwines H' G g')

def related (k : Fin 6) :=
  ∃ L, ∃ e : KSSections.Map S T A B 1 L, ∃ t : intertwines F G L,
    ∀ (Ω : Domain) (i : ℤ),
      (differential v k Ω (i+1)).comp (send u v e t k Ω i) +
        (send u v e t k Ω (i+1)).comp (differential u k Ω i) +
        (send w' v q' b' k Ω (i+1)).comp (send u w' p' a' k Ω i) =
      (send w v q b k Ω (i+1)).comp (send u w p a k Ω i)

theorem homotopy (k : Fin 6) (r : KSNetwork.pair S T A B X Y F G
    (fun z => (g z).comp (f z)) (fun z => (g' z).comp (f' z))) :
    related u v w w' p q p' q' a b a' b' k := by
  obtain ⟨L,e,t,h⟩ := r
  refine ⟨L,e,t,?_⟩
  intro Ω i
  apply LinearMap.ext
  intro x
  apply ext v
  exact fun y => eq_sub_iff_add_eq.mp (h y.val (x.val.val y))

end
end KSDown