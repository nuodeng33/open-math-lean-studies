import KSFullAnchorChartCollection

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

open KSChannel (input mid output beginAt endAt)
open KSRidge (left right last r)
variable (s t : Fin 6) (b : Bool)

theorem start (h : planeMap s p ∈ surface s) : fixed beginAt r p 2 := by
  apply contract KSDeflate.origin
  obtain ⟨j,m⟩ := (KSUniform.joint _ _).mpr h
  exact inSum j (zeroPair m) topPair
    (fun d => one_ne_zero (congrFun (congrFun d 3) 3)) (fun z => closeDouble z j)

theorem finish (h : planeMap s p ∈ surface t) : fixed endAt (last s t) p 2 := by
  apply contract (KSDeflate.endPoint s t)
  rw [←KSProjection.move s t] at h
  obtain ⟨j,m⟩ := (KSUniform.joint _ _).mpr h
  exact inProduct j (zeroPair m) topPair
    (fun d => one_ne_zero (congrFun (congrFun d 3) 3)) (fun z => closeDouble (move s t z))

variable (M : Type) [AddCommGroup M] [Module ℂ M] [Nontrivial M]

theorem west (h : KSReframe.simple s b (planeMap s p)) :
    fixed (input M) (left M b) p 1 := by
  apply contract (KSDeflate.upper b M)
  obtain ⟨j,m⟩ := (KSUniform.onto _ _ _).mpr h
  obtain ⟨x,n⟩ := exists_ne (0:M)
  exact inSum j (zeroSingle m) (topSingle x) (fun d => n (congrFun d 3))
    (fun z => closeSingle b z j x)

theorem east (h : KSReframe.simple t b (planeMap s p)) :
    fixed (output M) (right s t M b) p 1 := by
  apply contract (KSDeflate.lower s t b M)
  rw [←KSProjection.move s t] at h
  obtain ⟨j,m⟩ := (KSUniform.onto _ _ _).mpr h
  obtain ⟨x,n⟩ := exists_ne (0:M)
  exact inProduct j (zeroSingle m) (topSingle x) (fun d => n (congrFun d 3))
    (fun z l => closeSingle b (move s t z) l x)

end
end KSAnchorChart