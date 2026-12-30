import KSFullStemColimit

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

theorem ringColimit (k : Fin 6) (p : V) {W : Type} [Ring W]
    (g : ∀ {O : Domain}, planeMap k p ∈ O → functions O →+* W)
    (compatible : ∀ {O L : Domain} (e : O ≤ L) (h : planeMap k p ∈ O) (x : functions L),
      g h (cut e x)=g (e h) x) :
    ∃! f : R p →+* W, ∀ {O : Domain} (h : planeMap k p ∈ O) (x : functions O),
      f (coefficient k h x)=g h x := by
  obtain ⟨f,m,t⟩ := collapse (I:=fun O => ↥(functions O)) (q:=planeMap k p)
    (fun e x => cut e x) (fun h x => coefficient k h x) (scalarExists k)
    (fun a b x y => (scalarEqual k a b x y).mp) (fun a x => g a x) compatible
  have a : planeMap k p ∈ (⊤ : Domain) := trivial
  let F : R p →+* W :=
    { toFun := f
      map_zero' := by simpa only [map_zero] using m a 0
      map_one' := by simpa only [map_one] using m a 1
      map_add' := by
        intro x y
        obtain ⟨L,b,u,v,rfl,rfl⟩ := both k x y
        rw [←map_add,m,m,m,map_add]
      map_mul' := by
        intro x y
        obtain ⟨L,b,u,v,rfl,rfl⟩ := both k x y
        rw [←map_mul,m,m,m,map_mul] }
  exact ⟨F,m,fun z u => RingHom.ext (congrFun (t z u))⟩

end
end KSStem