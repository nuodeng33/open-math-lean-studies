import KSFullStemDescend

namespace KSStem
open Filter Topology KSProjection KSInvariant KSDown KSPin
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
    {k : Fin 6} {Ω Ψ : Domain} {O : Open}
    {X : V → M →+ M} {Y : V → N →+ N} {F : Transport M} {G : Transport N}
    {p : V} {i j d : ℤ}

variable {a : Stage S A X F} {b : Stage T B Y G}

theorem downAdd (h : planeMap k p ∈ Ω) (x y : fixed k Ω a i) :
    down k h (x+y) = down k h x + down k h y := by
  unfold down germOf
  rw [←added]
  apply KSPin.eq.mpr
  filter_upwards [(above k Ω).isOpen.mem_nhds (membership.mpr h)] with z t
  rw [Pi.add_apply,KSSections.inside _ _ t,KSSections.inside _ _ t,KSSections.inside _ _ t]
  rfl

theorem downSmul (h : planeMap k p ∈ Ω) (r : functions Ω) (x : fixed k Ω a i) :
    down k h (r • x) = coefficient k h r • down k h x := by
  have rep : coefficient k h r=scalarOf ((includeAt k Ω r).property p (membership.mpr h)) := rfl
  unfold down germOf
  rw [rep,←scaled]
  apply KSPin.eq.mpr
  filter_upwards [(above k Ω).isOpen.mem_nhds (membership.mpr h)] with z t
  change _ = KSSections.extend (above k Ω) (includeAt k Ω r).val z •
    KSSections.extend (above k Ω) x.val.val z
  rw [KSSections.inside _ _ t,KSSections.inside _ _ t,KSSections.inside _ _ t]
  rfl

def liftAt (k : Fin 6) (h : planeMap k p ∈ Ω) (a : Stage S A X F) (i : ℤ) :
    fixed k Ω a i →ₛₗ[coefficient k h] piece p S A i where
  toFun := down k h
  map_add' := downAdd h
  map_smul' := downSmul h

theorem commute {f : V → M →+ N} (r : KSSections.Map S T A B d f) (t : intertwines F G f)
    (h : planeMap k p ∈ Ω) (x : fixed k Ω a i) :
    down k h (KSDown.send a b r t k Ω i x)=KSPin.send r rfl p (down k h x) := by
  unfold down germOf
  rw [sent]
  apply KSPin.eq.mpr
  filter_upwards [(above k Ω).isOpen.mem_nhds (membership.mpr h)] with z w
  rw [KSSections.inside _ _ w,KSSections.inside _ _ w]
  rfl

theorem commuteDiff (h : planeMap k p ∈ Ω) (x : fixed k Ω a i) :
    down k h (differential a k Ω i x)=KSPin.send (KSSections.moves a.space) rfl p (down k h x) :=
  commute (KSSections.moves a.space) a.equiv.chain h x

end
end KSStem