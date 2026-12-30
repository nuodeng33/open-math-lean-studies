import KSFullExtension
import KSFullSplit

namespace KSFull
open KSClifford Finset
noncomputable section
variable (L : Type*) [Field L] [CharZero L]

def normal (d : ℚ) : Axis → L :=
   ![((d:L)+1)/2,0,0,((d:L)-1)/2,0,0,0,0,0]

def includeV (d : ℚ) (v : Fin 8 → L) : Axis → L :=
   ![(((d:L)-1)/2)*v 0,v 1,v 2,(((d:L)+1)/2)*v 0,v 3,v 4,v 5,v 6,v 7]

def vDot (d : ℚ) (u v : Fin 8 → L) :=
   -(d:L)*u 0*v 0 + u 1*v 1 + u 2*v 2 - u 3*v 3 - u 4*v 4 - u 5*v 5 - u 6*v 6 - u 7*v 7

def periodV (d : ℚ) (x y : Fin 8 → L) :=
   (fibre L).rotation (includeV L d x) (includeV L d y)

theorem signs : eps = ![1,1,1,-1,-1,-1,-1,-1,-1] := by
  funext i
  fin_cases i <;> decide +kernel

theorem dotF (X Y : Axis → L) :
    (fibre L).dot X Y =
       X 0*Y 0 + X 1*Y 1 + X 2*Y 2 - X 3*Y 3 - X 4*Y 4 - X 5*Y 5 -
       X 6*Y 6 - X 7*Y 7 - X 8*Y 8 := by
  have h (i : Axis) : (fibre L).ν i = (eps i:L) := by
    rw [fibreNu]
    change Rat.castHom L (eps i:ℚ) = _
    rw [map_intCast]
  simp [KSClifford.System.dot,h,signs,Fin.sum_univ_succ]
  ring

theorem normalSquare (d : ℚ) :
    (fibre L).dot (normal L d) (normal L d) = (d:L) := by
  rw [dotF]
  simp [normal]
  ring

theorem perpNormal (d : ℚ) (x : Fin 8 → L) :
    (fibre L).dot (includeV L d x) (normal L d) = 0 := by
  rw [dotF]
  simp [normal,includeV]
  ring

theorem isometryV (d : ℚ) (x y : Fin 8 → L) :
    (fibre L).dot (includeV L d x) (includeV L d y) = vDot L d x y := by
  rw [dotF]
  simp [vDot,includeV]
  ring

theorem normalMatrix (d : ℚ) :
    (fibre L).vec (normal L d) = base L (pos d) := by
  have h (i : Axis) : (fibre L).E i = base L (eqAxis i) := rfl
  simp [KSClifford.System.vec,normal,Fin.sum_univ_succ,h,pos,map_add,change_smul]

theorem expandV (d : ℚ) (x : Fin 8 → L) :
    (fibre L).vec (includeV L d x) = ∑ i, x i • base L (eV d i) := by
  have h (i : Axis) : (fibre L).E i = base L (eqAxis i) := rfl
  simp [KSClifford.System.vec,includeV,h,Fin.sum_univ_succ,eV,keep,companion,change_smul]
  module

theorem normalPlane (d : ℚ) :
    (fibre L).plane (normal L d) = base L (pos d * actual.χ) := by
  rw [KSClifford.System.plane,normalMatrix,map_mul]
  rfl

/-- Eigenweight vanishing in every orthonormal two-plane, with no
genericity condition. The equation remains valid over ℂ. -/
theorem allFrames (d : ℚ) (x y : Fin 8 → L) (hx : vDot L d x x = 1)
    (hy : vDot L d y y = 1) (h : vDot L d x y = 0) :
    periodV L d x y * periodV L d x y = -1 ∧
    Pure₂ (periodV L d x y) (base L actual.χ) ∧
    Pure₂ (periodV L d x y) (base L (pos d * actual.χ)) ∧
    Pure₄ (periodV L d x y) (fibre L).omega ∧
    Pure₄ (periodV L d x y) (zL L) := by
  rw [←isometryV] at hx hy h
  obtain ⟨j,hχ,hp,hω,hz⟩ := arbitraryPlane L _ _ hx hy h
  have p := hp _ (perpNormal _ d x) (perpNormal _ d y)
  rw [normalPlane] at p
  exact ⟨j,hχ,p,hω,hz⟩

end
end KSFull
