import KSFullThetaIndex
import KSFullRiemann
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

namespace KSSeed
open KSTorus Complex Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

abbrev Four := Fin 4
abbrev Surface := T Four

def left : Matrix Four Four ℝ :=
  !![0,1,0,0;-1,0,0,0;0,0,0,1;0,0,-1,0]

theorem leftSquare : left*left = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [left,Matrix.mul_apply,Fin.sum_univ_four]

def P : Mark Four := ⟨left,leftSquare⟩

def coordinates : P.Space →ₗ[ℂ] Pair where
  toFun z := (z.val 0,z.val 2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pairXYZ (u : Four → ℝ) : Pair := (u 0+(u 1:ℂ)*I,u 2+(u 3:ℂ)*I)

theorem coordinatesHome (x : Four → ℝ) : coordinates (P.home x) = pairXYZ x := by
  change (P.embed x 0,P.embed x 2) = _
  apply Prod.ext <;>
    apply Complex.ext <;>
    simp [Mark.embed,Mark.tangent,P,left,Matrix.mulVec,dotProduct,Fin.sum_univ_four,pairXYZ]

def realXYZ (z : Pair) : Four → ℝ := ![z.1.re,z.1.im,z.2.re,z.2.im]

theorem coordinatesRight (z : Pair) : coordinates (P.home (realXYZ z)) = z := by
  rw [coordinatesHome,pairXYZ,realXYZ]
  simp

theorem coordinatesLeft (z : P.Space) : P.home (realXYZ (coordinates z)) = z := by
  obtain ⟨x,rfl⟩ := P.home.surjective z
  rw [coordinatesHome]
  congr 1
  funext i
  fin_cases i <;> simp [realXYZ,pairXYZ]

def cover : P.Space ≃L[ℂ] Pair :=
  LinearEquiv.toContinuousLinearEquiv {
    toLinearMap := coordinates
    invFun z := P.home (realXYZ z)
    left_inv := coordinatesLeft
    right_inv := coordinatesRight }

def integerReal (n : Period) : Four → ℤ := ![n.1.1,n.1.2,n.2.1,n.2.2]

theorem integerCoords (n : Period) :
    cover (P.home (lattice (integerReal n))) = displacement n := by
  change coordinates _ = _
  rw [coordinatesHome]
  simp [pairXYZ,lattice,integerReal,displacement]

theorem integerRecover (n : Four → ℤ) :
    integerReal ((n 0,n 1),(n 2,n 3)) = n := by
  funext i
  fin_cases i <;> rfl

def quotient : Pair →+ Surface := P.exp.comp cover.symm.toLinearEquiv.toLinearMap.toAddMonoidHom

theorem quotientKernel (z : Pair) : quotient z = 0 ↔ ∃ n, displacement n = z := by
  change proj (P.home.symm (cover.symm z)) = 0 ↔ _
  rw [kernelProj]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨((n 0,n 1),(n 2,n 3)),?_⟩
    rw [←integerCoords,integerRecover,hn,P.home.apply_symm_apply,cover.apply_symm_apply]
  rintro ⟨n,rfl⟩
  exact ⟨integerReal n,by rw [←integerCoords,cover.symm_apply_apply,P.home.symm_apply_apply]⟩

theorem displacementInjective : Function.Injective displacement := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨u,v⟩,⟨w,z⟩⟩ h
  have t := congrArg Prod.fst h
  have r := congrArg Prod.snd h
  have a1 := congrArg Complex.re t
  have a2 := congrArg Complex.im t
  have a3 := congrArg Complex.re r
  have a4 := congrArg Complex.im r
  simp [displacement] at a1 a2 a3 a4
  exact Prod.ext (Prod.ext a1 a2) (Prod.ext a3 a4)

end
end KSSeed
