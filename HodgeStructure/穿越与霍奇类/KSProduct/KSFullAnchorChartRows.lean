import KSFullAnchorChartPaths

namespace KSAnchorChart
open CategoryTheory KSAnchor
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ planeMap surface)
open KSSeed (Period)
open KSLevel (Weight)
open KSKoszul (Box Both bottom)
open KSLocus (topSingle closeSingle zeroSingle zeroPair closeDouble topPair)
open KSSingle (move)
open KSUniform (labels both)
variable {M J : Type} [AddCommGroup M] [Module ℂ M] {p : V} {i : ℤ}

open KSDetection (root endStage)
open KSNetwork (Nodes regular)
open KSCocycleRows (rows)

theorem center (M : Type) [AddCommGroup M] [Module ℂ M] [Nontrivial M] :
    fixed (KSChannel.mid M) (fun _ => KSBlock.defaultD M) p 0 := by
  apply contract (KSDeflate.full M)
  obtain ⟨x,n⟩ := exists_ne (0:M)
  exact ⟨x,fun h => (h rfl).elim,fun _ => rfl,by rintro ⟨_,e⟩;exact n e.symm⟩

variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] [Nontrivial X] [Nontrivial Y] [Nontrivial Z]
    {s t : Fin 6} {G : Nodes X Y Z} (τ : KSTurning.Twist) (h : regular s t G)

theorem five (p : V) :
    (planeMap s (τ.axis.f p) ∈ surface s → sees s p (rows τ h).root 2) ∧
    (∀ i, KSReframe.simple s i (planeMap s (τ.axis.f p)) → sees s p ((rows τ h).west i) 1) ∧
    (∀ r, sees s p ((rows τ h).center r) 0) ∧
    (∀ i, KSReframe.simple t i (planeMap s (τ.axis.f p)) → sees s p ((rows τ h).east i) 1) ∧
    (planeMap s (τ.axis.f p) ∈ surface t → sees s p (rows τ h).finish 2) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact fun e => moved τ (KSRealign.finite _) s (root h) (start s e)
  · exact fun i e => moved τ (KSRealign.finite _) s (KSDetection.west h i) (west s i X e)
  · exact fun i => moved τ (KSRealign.finite _) s (KSDetection.center h i) (center Y)
  · exact fun i e =>
      moved τ (KSRealign.product _ _) s (KSDetection.east h i) (east s t i Z e)
  exact fun e => moved τ (KSRealign.product _ _) s (endStage h) (finish s t e)

end
end KSAnchorChart