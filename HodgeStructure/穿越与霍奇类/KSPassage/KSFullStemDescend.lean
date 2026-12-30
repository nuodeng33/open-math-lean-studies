import KSFullStemPull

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

def down (k : Fin 6) (h : planeMap k p ∈ Ω) (x : fixed k Ω a i) : piece p S A i :=
  germOf (membership.mpr h) x.val

theorem shrinks (k : Fin 6) (e : Ψ ≤ Ω) (h : planeMap k p ∈ Ψ) (x : fixed k Ω a i) :
    down k h (KSDown.restrict e x)=down k (e h) x :=
  smaller (upper k e) h x.val

theorem onBase (k : Fin 6) (a : Stage S A X F) (x : piece p S A i) :
    ∃ Ω : Domain, ∃ h : planeMap k p ∈ Ω, ∃ f : fixed k Ω a i, down k h f=x := by
  obtain ⟨O,e,f,rfl⟩ := near x
  obtain ⟨L,r,l,q⟩ := localSheet k e
  let g := KSSections.restrict l f
  let s := KSPatching.write q a i g
  refine ⟨image k L,⟨p,r,rfl⟩,s,?_⟩
  exact (smaller q.bound r s.val).symm.trans
    ((congrArg (germOf r) (KSPatching.rightInv q a g)).trans (smaller l r f))

theorem downEqual (t : planeMap k p ∈ Ω) (u : planeMap k p ∈ Ψ)
    (f : fixed k Ω a i) (g : fixed k Ψ a i) :
    down k t f = down k u g ↔ ∃ O : Domain, ∃ e : O ≤ Ω, ∃ m : O ≤ Ψ,
      planeMap k p ∈ O ∧ KSDown.restrict e f=KSDown.restrict m g := by
  constructor
  · intro q
    have d : KSSections.extend (above k Ω) f.val.val =ᶠ[𝓝 p]
        KSSections.extend (above k Ψ) g.val.val := (KSPin.eq (h:=allowed (membership.mpr t) f.val)
          (t:=allowed (membership.mpr u) g.val)).mp q
    have sa : ∀ᶠ z in 𝓝 p, z ∈ above k Ω := (above k Ω).isOpen.mem_nhds (membership.mpr t)
    have sb : ∀ᶠ z in 𝓝 p, z ∈ above k Ψ := (above k Ψ).isOpen.mem_nhds (membership.mpr u)
    obtain ⟨L,h,y⟩ := KSFibre.shrink (sa.and (sb.and d))
    obtain ⟨O,r,m,e⟩ := localSheet k h
    have c (x : O) := y x.val (m x.property)
    have n : image k O ≤ Ω := by
      rintro _ ⟨z,v,rfl⟩
      exact (c ⟨z,v⟩).1
    have v : image k O ≤ Ψ := by
      rintro _ ⟨z,w,rfl⟩
      exact (c ⟨z,w⟩).2.1
    refine ⟨image k O,n,v,⟨p,r,rfl⟩,?_⟩
    apply KSPatching.faithful e a i
    apply Subtype.ext
    funext x
    obtain ⟨w,j,d'⟩ := c x
    rw [KSSections.inside _ _ w,KSSections.inside _ _ j] at d'
    exact d'
  rintro ⟨O,e,m,q,z⟩
  exact (shrinks k e q f).symm.trans
    ((congrArg (down k q) z).trans (shrinks k m q g))

end
end KSStem