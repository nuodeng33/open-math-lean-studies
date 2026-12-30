import KSFullLeadingReverse

namespace KSPrecise
open CategoryTheory CochainComplex.HomComplex KSPin KSJet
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


theorem degreeZero (t : Cochain (stalk u p) (stalk v p) 0) (l : ℤ) :
    atGrade u v (δ 0 1 t) (show l+1=l+1 from rfl) =
      (send (KSSections.moves v) (show l+1=l+1 from rfl) p).comp
        (atGrade u v t (add_zero l)) +
      -((atGrade u v t (add_zero (l+1))).comp (send (KSSections.moves u) rfl p)) := by
  unfold atGrade
  rw [δ_v 0 1 (by decide) t l (l+1) rfl l (l+1) (by omega) rfl,
    Int.negOnePow_one,Units.neg_smul,one_smul,
    derivative v p (show l+1=l+1 from rfl),derivative u p (show l+1=l+1 from rfl)]
  rfl

theorem survives (t : KSHit.sees A (X p) (Y p) (F p)) :
    cycle s v a e p ∉ coboundaries _ _ 1 := by
  rw [mem_coboundaries_iff _ 0 (by decide)]
  rintro ⟨β,q⟩
  obtain ⟨l,x,h,r,y⟩ := t
  let u := constant p (simple M) (⟨x,h⟩ : A l)
  have c : value u=x := valConst _
  have k : value (send (KSSections.moves s) (show l+1=l+1 from rfl) p u)=0 := by
    rw [valSend,c,r]
  have g := congrArg (fun α : Cochain (stalk s p) (stalk v p) 1 =>
    value (atGrade s v α (show l+1=l+1 from rfl) u)) q
  change value (atGrade s v (δ 0 1 β) (show l+1=l+1 from rfl) u) =
    value (send a (show l+1=l+1 from rfl) p u) at g
  rw [degreeZero,LinearMap.add_apply,LinearMap.neg_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,valAdd,valSend,valNeg,KSBlade.erases _ _ k,neg_zero,add_zero,
    valSend,c] at g
  exact y ⟨_,g⟩

variable [HasDerivedCategory.{1} (Cat p)]

theorem nonzero {d : ℤ} (c : KSBlade.bounded A d)
    (h : KSHit.sees A (X p) (Y p) (F p)) : arrow s v a e p ≠ 0 := by
  let : (stalk s p).IsKProjective := qualified s c p
  exact fun z => survives v s a e h (zeroImplies _ z)

end
end KSPrecise