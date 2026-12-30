import KSFullStemTogether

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

theorem colimit (k : Fin 6) (p : V) (a : Stage S A X F) (i : ℤ)
    {W : Type} [AddCommGroup W] [Module (R p) W]
    (g : ∀ {O : Domain} (h : planeMap k p ∈ O), fixed k O a i →ₛₗ[coefficient k h] W)
    (compatible : ∀ {O L : Domain} (e : O ≤ L) (h : planeMap k p ∈ O) (x : fixed k L a i),
      g h (KSDown.restrict e x)=g (e h) x) :
    ∃! f : piece p S A i →ₗ[R p] W, ∀ {O : Domain} (h : planeMap k p ∈ O) (x : fixed k O a i),
      f (down k h x)=g h x := by
  obtain ⟨f,m,t⟩ := collapse (I:=fun O => ↥(fixed k O a i)) (q:=planeMap k p)
    KSDown.restrict (fun h x => down k h x) (onBase k a)
    (fun u v x y => (downEqual u v x y).mp) (fun u x => g u x) compatible
  let F : piece p S A i →ₗ[R p] W :=
    { toFun := f
      map_add' := by
        intro x y
        obtain ⟨L,b,u,v,rfl,rfl⟩ := two k a x y
        rw [←downAdd,m,m,m,map_add]
      map_smul' := by
        intro r x
        obtain ⟨L,b,u,v,rfl,rfl⟩ := mixed k a r x
        rw [←downSmul,m,m,map_smulₛₗ,RingHom.id_apply] }
  exact ⟨F,m,fun z u => LinearMap.ext (congrFun (t z u))⟩

end
end KSStem