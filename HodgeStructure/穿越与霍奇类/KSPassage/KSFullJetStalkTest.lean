import KSFullJetDifference

namespace KSJet
open CategoryTheory CochainComplex.HomComplex KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSRegular (Model simple each)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {p : V} {i j d : ℤ}

variable {X : V → M →+ M} {Y : V → N →+ N} {Z : V → P →+ P}
    {F : V → M →+ N} {G : V → N →+ P}
    (u : KSSections.Complex S A X) (v : KSSections.Complex T B Y)
    (w : KSSections.Complex U C Z)

variable (s : KSSections.Complex (simple M) A X)
    (a : KSSections.Map (simple M) T A B 1 F)
    (e : ∀ z, KSLane.signed (X z) (Y z) (F z))
    (b : KSSections.Map T U B C 1 G) (m : ∀ z, KSLane.signed (Y z) (Z z) (G z))

theorem noBoundary (t : KSHit.sees A (X p) (Z p) ((G p).comp (F p))) :
    composite s v w a e b m p ∉ coboundaries _ _ 2 := by
  rw [mem_coboundaries_iff _ 1 (by decide)]
  rintro ⟨β,q⟩
  obtain ⟨l,x,h,r,y⟩ := t
  let u := constant p (simple M) (⟨x,h⟩ : A l)
  have c : value u=x := valConst _
  have k : value (send (KSSections.moves s) (show l+1=l+1 from rfl) p u)=0 := by
    rw [valSend,c,r]
  have g := congrArg (fun α : Cochain (stalk s p) (stalk w p) 2 =>
    value (atGrade s w α (show l+2=l+2 from rfl) u)) q
  change value (atGrade s w (δ 1 2 β) (show l+2=l+2 from rfl) u) =
    value (atGrade s w (composite s v w a e b m p) (show l+2=l+2 from rfl) u) at g
  rw [evaluateComposite,c,delta,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      valAdd,valSend,KSBlade.erases _ _ k,add_zero] at g
  exact y ⟨_,g⟩

end
end KSJet