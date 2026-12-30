import KSFullPeriodForm

namespace KSTorus
open KSClifford KSClifford.System KSFull Finset
open scoped Matrix Manifold ContDiff
noncomputable section

def CX : M ℝ →+* M ℂ := Complex.ofRealHom.mapMatrix

theorem cxEntry (H : M ℝ) (i j : C) : CX H i j = (H i j:ℂ) := rfl

theorem cxScale (r : ℝ) (A : M ℝ) : CX (r • A) = (r:ℂ) • CX A := by
  ext i j
  simp [cxEntry]

theorem cxBase (B : QMat) : CX (base ℝ B) = base ℂ B := by
  ext i j
  simp [cxEntry,change_apply]

def cxVec {I : Type*} (a : I → ℝ) := fun i => (a i:ℂ)

theorem cxDot (x y : VR) :
    (fibre ℂ).dot (cxVec x) (cxVec y) = ((fibre ℝ).dot x y:ℂ) := by
  simp [dotF,cxVec]

theorem cxNormal (x : VR) : CX ((fibre ℝ).vec x) = (fibre ℂ).vec (cxVec x) := by
  have h (i : Axis) : CX ((fibre ℝ).E i) = (fibre ℂ).E i := cxBase (actual.E i)
  simp only [vec,map_sum,cxScale,h,cxVec]

theorem cxRotation (x y : VR) :
    CX ((fibre ℝ).rotation x y) = (fibre ℂ).rotation (cxVec x) (cxVec y) := by
  rw [rotation,rotation,map_mul,cxNormal,cxNormal]

theorem typeII {x y : VR} (e : (fibre ℝ).orthonormal x y) :
    Pure₄ (CX ((fibre ℝ).rotation x y)) (zL ℂ) := by
  rw [cxRotation]
  exact (arbitraryPlane ℂ _ _ (by rw [cxDot,e.1,Complex.ofReal_one])
    (by rw [cxDot,e.2.1,Complex.ofReal_one]) (by rw [cxDot,e.2.2,Complex.ofReal_zero])).2.2.2.2

theorem castFour (u v w x : C → ℝ) :
    read₄ (zL ℂ) (cxVec u) (cxVec v) (cxVec w) (cxVec x) =
      Complex.ofReal (read₄ (zL ℝ) u v w x) := by
  simp only [read₄,zL,cxVec,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast]

namespace Mark
variable (P : M32)

theorem complexRead (x : T C) (z : Fin 4 → P.TV x) :
    read₄ (zL ℂ) (cxVec (P.realAt x (z 0))) (cxVec (P.realAt x (z 1)))
     (cxVec (P.realAt x (z 2))) (cxVec (P.realAt x (z 3))) = (P.formAt x z:ℂ) :=
  castFour _ _ _ _

theorem canonicalComplex (x : T C) (v : P.TV x) :
    P.realAt x (Complex.I • v) = P.Jᵀ *ᵥ P.realAt x v := by
  change P.home.symm (P.trivial x (Complex.I • v)) = P.Jᵀ *ᵥ P.home.symm (P.trivial x v)
  rw [map_smul,P.imaginary]

end Mark
end
end KSTorus
