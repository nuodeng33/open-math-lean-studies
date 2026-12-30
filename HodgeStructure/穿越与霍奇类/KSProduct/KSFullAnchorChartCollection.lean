import KSFullAnchorStalk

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

variable {A : Weight M} {D : V → J → M →+ M}

theorem inSum (j : J) (t : ∀ x, D p j x = 0)
    {x : M} (m : x ∈ A i) (n : x≠0) (e : ∀ z, D z j x=0) :
    fixed (KSLevel.total (fun _ => A)) (fun z => KSLane.total (D z)) p i := by
  refine ⟨_,KSLevel.single _ j i m,?_,?_⟩
  · intro z
    rw [KSLane.totalAt,e,Finsupp.single_zero]
  rintro ⟨y,w⟩
  have r := DFunLike.congr_fun w j
  rw [KSCrop.atIndex,t,Finsupp.single_eq_same] at r
  exact n r.symm

theorem inProduct (j : J) (t : ∀ x, D p j x = 0)
    {x : M} (m : x ∈ A i) (n : x≠0) (e : ∀ z l, D z l x=0) :
    fixed (KSLevel.product (fun _ => A)) (fun z => KSLane.product (D z)) p i := by
  refine ⟨fun _ => x,fun _ => m,fun z => funext (e z),?_⟩
  rintro ⟨y,w⟩
  have r := congrFun w j
  exact n (r.symm.trans (t _))

end
end KSAnchorChart