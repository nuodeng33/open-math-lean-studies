import KSFullDownGluing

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

variable (u : Stage S A X F) (v : Stage T B Y G) {f : V → M →+ N}
    (p : KSSections.Map S T A B d f) (q : intertwines F G f)

def send (k : Fin 6) (Ω : Domain) (i : ℤ) :
    fixed k Ω u i →ₗ[functions Ω] fixed k Ω v (i+d) where
  toFun x := ⟨KSSections.send p (above k Ω) i x.val,by
    intro a y
    change f (shift a y.val) (x.val.val (deck a y))=G a y.val (f y.val (x.val.val y))
    rw [x.property a y,q]⟩
  map_add' x y := Subtype.ext (map_add (KSSections.send p _ _) _ _)
  map_smul' r x := Subtype.ext (map_smul (KSSections.send p _ _) (includeAt k Ω r) x.val)

theorem value (x : fixed k Ω u i) (y : above k Ω) :
    (send u v p q k Ω i x).val.val y = f y.val (x.val.val y) := rfl

theorem natural (h : Ω ≤ Ψ) (x : fixed k Ψ u i) :
    restrict h (send u v p q k Ψ i x) = send u v p q k Ω i (restrict h x) := rfl

def differential (k : Fin 6) (Ω : Domain) (i : ℤ) :=
  send u u (KSSections.moves u.space) u.equiv.chain k Ω i

theorem square (k : Fin 6) (Ω : Domain) (i : ℤ) :
    (differential u k Ω (i+1)).comp (differential u k Ω i)=0 := by
  apply LinearMap.ext
  intro x
  apply ext u
  exact fun y => (u.space.graded y.val).closed (x.val.val y)

theorem commutes (h : Ω ≤ Ψ) (x : fixed k Ψ u i) :
    restrict h (differential u k Ψ i x)=differential u k Ω i (restrict h x) :=
  natural _ _ _ _ _ _

end
end KSDown