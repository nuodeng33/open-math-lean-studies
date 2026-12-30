import KSFullStemLinear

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

/-- A universal property with all neighbourhoods of the base point
indexed on the torus. -/
theorem collapse {q : KSPatch.D} {I : Domain → Type} {E W : Type}
    (res : ∀ {O L : Domain}, O ≤ L → I L → I O)
    (stage : ∀ {O : Domain}, q ∈ O → I O → E)
    (all : ∀ x : E, ∃ O : Domain, ∃ h : q ∈ O, ∃ a : I O, stage h a=x)
    (common : ∀ {O L : Domain} (h : q ∈ O) (t : q ∈ L) (x : I O) (y : I L),
      stage h x=stage t y → ∃ J : Domain, ∃ e : J ≤ O, ∃ m : J ≤ L,
       q ∈ J ∧ res e x=res m y)
    (g : ∀ {O : Domain}, q ∈ O → I O → W)
    (compatible : ∀ {O L : Domain} (e : O ≤ L) (h : q ∈ O) (x : I L),
      g h (res e x)=g (e h) x) :
    ∃! f : E → W, ∀ {O : Domain} (h : q ∈ O) (x : I O), f (stage h x)=g h x := by
  choose T u y a using all
  let f := fun x => g (u x) (y x)
  refine ⟨f,?_,?_⟩
  · intro L h x
    obtain ⟨J,e,m,b,r⟩ := common (u (stage h x)) h _ x (a _)
    exact (compatible e b _).symm.trans ((congrArg (g b) r).trans (compatible m b x))
  intro w hw
  funext x
  exact (congrArg w (a x).symm).trans (hw _ (y x))

theorem both (k : Fin 6) (x y : R p) :
    ∃ O : Domain, ∃ h : planeMap k p ∈ O, ∃ r s : functions O,
      coefficient k h r=x ∧ coefficient k h s=y := by
  obtain ⟨L,a,u,rfl⟩ := scalarExists k x
  obtain ⟨Y,b,v,rfl⟩ := scalarExists k y
  exact ⟨L ⊓ Y,⟨a,b⟩,cut inf_le_left u,cut inf_le_right v,
    scalarRestrict k _ _ _,scalarRestrict k _ _ _⟩

end
end KSStem