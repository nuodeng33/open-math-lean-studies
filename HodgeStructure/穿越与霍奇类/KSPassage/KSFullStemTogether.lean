import KSFullStemRingLimit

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

theorem two (k : Fin 6) (a : Stage S A X F) (x y : piece p S A i) :
    ∃ O : Domain, ∃ h : planeMap k p ∈ O, ∃ r s : fixed k O a i,
      down k h r=x ∧ down k h s=y := by
  obtain ⟨L,u,r,rfl⟩ := onBase k a x
  obtain ⟨Y,v,s,rfl⟩ := onBase k a y
  exact ⟨L ⊓ Y,⟨u,v⟩,KSDown.restrict inf_le_left r,KSDown.restrict inf_le_right s,
    shrinks k _ _ _,shrinks k _ _ _⟩

theorem mixed (k : Fin 6) (a : Stage S A X F) (r : R p) (x : piece p S A i) :
    ∃ O : Domain, ∃ h : planeMap k p ∈ O, ∃ u : functions O, ∃ y : fixed k O a i,
      coefficient k h u=r ∧ down k h y=x := by
  obtain ⟨L,w,u,rfl⟩ := scalarExists k r
  obtain ⟨Y,t,y,rfl⟩ := onBase k a x
  exact ⟨L ⊓ Y,⟨w,t⟩,cut inf_le_left u,KSDown.restrict inf_le_right y,
    scalarRestrict k _ _ _,shrinks k _ _ _⟩

end
end KSStem