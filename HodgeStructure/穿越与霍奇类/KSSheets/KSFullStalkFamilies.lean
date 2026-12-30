import KSFullStalkSingle

namespace KSStalk
open Filter Topology KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Lift sector reset grid)
open KSDeck (V Γ Sec)
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  {U : KSDeck.System A} (T : Lift U)

open KSSheet (raw)
open KSUnary (Word Arrow addAll)
open KSSingle (system Lifted)
open KSPlane (shift)
open KSSeed (Period displacement)
variable (b : Bool) {F : V → A} (x : Lifted b T F) (k : Fin 6)

def family :=
  (∀ p, visible T b x p ↔ KSReframe.simple k b (KSDeck.planeMap k p)) ∧
  (∀ (i : Fin 4) (s : Word) (m : Period) a z,
    T.U a z ((raw T b x.val i (addAll a s) m).val z) =
      (raw T b x.val i s (m + KSSingle.mark b a)).val (shift a z)) ∧
  (∀ s m z, D (KSSingle.coords b z - displacement m) (KSSheet.column T b x.val s m z) =
      parity (KSSheet.changeTerm T b x.val s m z))

theorem onFamilies (h : ∀ z, F z ≠ 0) : family T b x k :=
  ⟨fun p => seen T b x p h k,KSSheet.descends T b x.val,KSSheet.valid T b x.val⟩

open KSPlane (admissible)
variable {L : KSSeed.LatticeMap} (Y : KSSingle.Twelve L)

def allFamilies :=
  (∀ i, family (KSPlane.incoming L (admissible 4) i) (!i) (Y.fromR i) 4) ∧
  (∀ p i, family (KSSingle.entering L 4 p i) i (Y.enter p i) 4) ∧
  (∀ p i, family (KSSingle.leaving L 5 p i) i (Y.leave p i) 5) ∧
  (∀ i, family (KSSingle.closing L i) (!i) (Y.toR i) 5)

theorem complete : allFamilies Y :=
  ⟨fun i => onFamilies _ _ _ _ (fun z => startNonzero L z i),
    fun p i => onFamilies _ _ _ _ (fun z => enterNonzero L z p i),
    fun p i => onFamilies _ _ _ _ (fun z => leaveNonzero L z p i),
    fun _ => onFamilies _ _ _ _ finishNonzero⟩

end
end KSStalk