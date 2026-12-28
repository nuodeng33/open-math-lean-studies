import SevenCubicTarget

/-! The lower interpolation identities are polynomial modulo the pair of
reciprocal residuals. We keep the error term to take the true contact jet. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenActual
open Marks45 Set
open Radial (arm)
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 2500000

def c0 (v Y : ℝ) :=
  ((155/258)+v*((407/258)-(155/258)))-(-1/3)*(Y+v)-(-671/516)-2*(-1-Y)
def c1 (v Y z : ℝ) :=
  let x := -1-Y
  let D := 1-4*v*x
  let J := (1+4*x*Y-z*D)/2
  ((-889/258)+v*((953/516)-(-889/258)))-(-671/516)*(Y+v)-J-(-1/3)*(1-2*v-J)
def d0 (v : ℝ) :=
  ((814281965/91592064)+v*((762497903/91592064)-(814281965/91592064)))-
    (-783751277/183184128)-(-1/3)*(2*(-671/516)*v+1)
def d1 (v Y : ℝ) :=
  ((-2195570761/91592064)+v*((51748235/20353792)-(-2195570761/91592064)))-
    (Y+v)*(-783751277/183184128)-(-1/3)*c0 v Y-v*(-671/516)^2-(-671/516)-(-1-Y)

def γ : ℝ := 2*(-671/516)/(-1/3-2*(-783751277/183184128))

def correction (k n : ℝ) (i : ℕ) (R : ℝ × ℝ) : ℝ :=
  if i = 13 then -k*(R.1-γ*R.2)
  else if i = 25 then -n*(R.1-γ*R.2)-k^2*R.2 else 0

private def h : ℝ := -1/3
private def j : ℝ := -671/516
private def m : ℝ := -783751277/183184128
private def M : ℝ := -1/3-2*m
def explicitRows (v Y z : ℝ) : ℝ × ℝ :=
 let x := -1-Y
 let D := 1-4*v*x
 let B := Y+v
 let J := (1+4*x*Y-z*D)/2
 let K := (2*Y+4*x*Y^2-2*z*Y*D+v*(1-z^2*D))/4
 let arm := Y+v*z
 let ph3 := ((1)+v*((-1)-(1)))-J
 let ph2 := ((0)+v*((0)-(0)))-K
 let c0 := ((155/258)+v*((407/258)-(155/258)))-h*B-j-2*x
 let c1 := ((-889/258)+v*((953/516)-(-889/258)))-j*B-J-h*ph3
 let c2 := ((2981/516)+v*((869/258)-(2981/516)))-j*ph3-ph2
 let d0 := ((814281965/91592064)+v*((762497903/91592064)-(814281965/91592064)))-m-h*(2*j*v+1)
 let d1 := ((-2195570761/91592064)+v*((51748235/20353792)-(-2195570761/91592064)))-B*m-h*c0-v*j^2-j-x
 let d2 := ((6596951591/183184128)+v*((387211765/91592064)-(6596951591/183184128)))-j*c0-c1-m*ph3
 let f := c2-(1-z)*c0/2-arm*c1
 let q := d2-(1-z)*d0/2-arm*d1
 (f+2*j/M*q,q)

theorem reciprocal_explicit (v Y z : ℝ) : reciprocalRows v Y z = explicitRows v Y z := rfl

theorem unpack_0 (k n e v Y z : ℝ) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 0 =
      qLayer k n 0 + v*(sLayer k n 0 - qLayer k n 0) + correction k n 0 (reciprocalRows v Y z) := by
  rw [Radial.arm_0]
  norm_num [armCore,physicalFrame,qLayer,sLayer,correction]
  ring

theorem unpack_1 (k n e v Y z : ℝ) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 1 =
      qLayer k n 1 + v*(sLayer k n 1 - qLayer k n 1) + correction k n 1 (reciprocalRows v Y z) := by
  rw [Radial.arm_1]
  norm_num [armCore,physicalFrame,qLayer,sLayer,correction]
  ring

theorem unpack_2 (k n e v Y z : ℝ) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 2 =
      qLayer k n 2 + v*(sLayer k n 2 - qLayer k n 2) + correction k n 2 (reciprocalRows v Y z) := by
  rw [Radial.arm_2]
  norm_num [armCore,physicalFrame,qLayer,sLayer,correction]
  ring

theorem unpack_3 (k n e v Y z : ℝ) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 3 =
      qLayer k n 3 + v*(sLayer k n 3 - qLayer k n 3) + correction k n 3 (reciprocalRows v Y z) := by
  rw [Radial.arm_3]
  norm_num [armCore,physicalFrame,qLayer,sLayer,correction]
  ring

theorem unpack_4 (k n e v Y z : ℝ) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 4 =
      qLayer k n 4 + v*(sLayer k n 4 - qLayer k n 4) + correction k n 4 (reciprocalRows v Y z) := by
  rw [Radial.arm_4]
  norm_num [armCore,physicalFrame,qLayer,sLayer,correction]
  ring

theorem unpack_5 (k n e v Y z : ℝ) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 5 =
      qLayer k n 5 + v*(sLayer k n 5 - qLayer k n 5) + correction k n 5 (reciprocalRows v Y z) := by
  rw [Radial.arm_5]
  norm_num [armCore,physicalFrame,qLayer,sLayer,correction]

theorem unpack_6 (k n e v Y z : ℝ) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 6 =
      qLayer k n 6 + v*(sLayer k n 6 - qLayer k n 6) + correction k n 6 (reciprocalRows v Y z) := by
  rw [Radial.arm_6]
  norm_num [armCore,physicalFrame,qLayer,sLayer,correction]

theorem unpack_12 (k n e v Y z : ℝ) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 12 =
      qLayer k n 12 + v*(sLayer k n 12 - qLayer k n 12) + correction k n 12 (reciprocalRows v Y z) := by
  rw [Radial.arm_12]
  norm_num [armCore,physicalFrame,qLayer,sLayer,correction]
  ring

theorem unpack_13 (k n e v Y z : ℝ) (hd : 1-4*v*(-1-Y) ≠ 0) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 13 =
      qLayer k n 13 + v*(sLayer k n 13 - qLayer k n 13) + correction k n 13 (reciprocalRows v Y z) := by
  rw [Radial.arm_13]
  obtain ⟨A,B⟩ := linear_arm v (-1-Y) (c0 v Y) (c1 v Y z) hd
  rw [reciprocal_explicit]
  dsimp [explicitRows,h,j,m,M]
  norm_num [armCore,physicalFrame,qLayer,sLayer,correction,γ]
  norm_num [c1,d1,d0,c0] at A B
  linear_combination k*((Y+v*z)*B+(1-z)/2*A)

theorem unpack_14 (k n e v Y z : ℝ) (hd : 1-4*v*(-1-Y) ≠ 0) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 14 =
      qLayer k n 14 + v*(sLayer k n 14 - qLayer k n 14) + correction k n 14 (reciprocalRows v Y z) := by
  rw [Radial.arm_14]
  obtain ⟨A,B⟩ := linear_arm v (-1-Y) (c0 v Y) (c1 v Y z) hd
  norm_num [armCore,physicalFrame,qLayer,sLayer,correction]
  norm_num [c1,d1,d0,c0] at A B
  linear_combination k*B

theorem unpack_15 (k n e v Y z : ℝ) (hd : 1-4*v*(-1-Y) ≠ 0) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 15 =
      qLayer k n 15 + v*(sLayer k n 15 - qLayer k n 15) + correction k n 15 (reciprocalRows v Y z) := by
  rw [Radial.arm_15]
  obtain ⟨A,B⟩ := linear_arm v (-1-Y) (c0 v Y) (c1 v Y z) hd
  norm_num [armCore,physicalFrame,qLayer,sLayer,correction]
  norm_num [c1,d1,d0,c0] at A B
  linear_combination k*A

theorem unpack_16 (k n e v Y z : ℝ) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 16 =
      qLayer k n 16 + v*(sLayer k n 16 - qLayer k n 16) + correction k n 16 (reciprocalRows v Y z) := by
  rw [Radial.arm_16]
  norm_num [armCore,physicalFrame,qLayer,sLayer,correction]
  ring

theorem unpack_17 (k n e v Y z : ℝ) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 17 =
      qLayer k n 17 + v*(sLayer k n 17 - qLayer k n 17) + correction k n 17 (reciprocalRows v Y z) := by
  rw [Radial.arm_17]
  norm_num [armCore,physicalFrame,qLayer,sLayer,correction]
  ring

theorem unpack_24 (k n e v Y z : ℝ) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 24 =
      qLayer k n 24 + v*(sLayer k n 24 - qLayer k n 24) + correction k n 24 (reciprocalRows v Y z) := by
  rw [Radial.arm_24]
  norm_num [armCore,physicalFrame,qLayer,sLayer,correction]
  ring

theorem unpack_25 (k n e v Y z : ℝ) (hd : 1-4*v*(-1-Y) ≠ 0) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 25 =
      qLayer k n 25 + v*(sLayer k n 25 - qLayer k n 25) + correction k n 25 (reciprocalRows v Y z) := by
  rw [Radial.arm_25]
  obtain ⟨A,B⟩ := linear_arm v (-1-Y) (c0 v Y) (c1 v Y z) hd
  obtain ⟨C,D⟩ := linear_arm v (-1-Y) (d0 v) (d1 v Y) hd
  rw [reciprocal_explicit]
  dsimp [explicitRows,h,j,m,M]
  norm_num [armCore,physicalFrame,qLayer,sLayer,correction,γ]
  norm_num [c1,d1,d0,c0] at A B C D
  linear_combination n*((Y+v*z)*B+(1-z)/2*A)+k^2*(B + (-671/516)*A+(Y+v*z)*D+(1-z)/2*C)

theorem unpack_26 (k n e v Y z : ℝ) (hd : 1-4*v*(-1-Y) ≠ 0) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 26 =
      qLayer k n 26 + v*(sLayer k n 26 - qLayer k n 26) + correction k n 26 (reciprocalRows v Y z) := by
  rw [Radial.arm_26]
  obtain ⟨A,B⟩ := linear_arm v (-1-Y) (c0 v Y) (c1 v Y z) hd
  obtain ⟨C,D⟩ := linear_arm v (-1-Y) (d0 v) (d1 v Y) hd
  norm_num [armCore,physicalFrame,qLayer,sLayer,correction]
  norm_num [c1,d1,d0,c0] at A B C D
  linear_combination n*B + k^2*(D+(-1/3)*A)

theorem unpack_27 (k n e v Y z : ℝ) (hd : 1-4*v*(-1-Y) ≠ 0) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 27 =
      qLayer k n 27 + v*(sLayer k n 27 - qLayer k n 27) + correction k n 27 (reciprocalRows v Y z) := by
  rw [Radial.arm_27]
  obtain ⟨A,B⟩ := linear_arm v (-1-Y) (c0 v Y) (c1 v Y z) hd
  obtain ⟨C,D⟩ := linear_arm v (-1-Y) (d0 v) (d1 v Y) hd
  norm_num [armCore,physicalFrame,qLayer,sLayer,correction]
  norm_num [c1,d1,d0,c0] at A B C D
  linear_combination n*A + k^2*C

theorem unpack_28 (k n e v Y z : ℝ) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 28 =
      qLayer k n 28 + v*(sLayer k n 28 - qLayer k n 28) + correction k n 28 (reciprocalRows v Y z) := by
  rw [Radial.arm_28]
  norm_num [armCore,physicalFrame,qLayer,sLayer,correction]
  ring

theorem unpack_29 (k n e v Y z : ℝ) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 29 =
      qLayer k n 29 + v*(sLayer k n 29 - qLayer k n 29) + correction k n 29 (reciprocalRows v Y z) := by
  rw [Radial.arm_29]
  norm_num [armCore,physicalFrame,qLayer,sLayer,correction]
  ring

#print axioms unpack_13
#print axioms unpack_25
end
end StructureCompetition.Physical45.CompensationRoots.SevenActual
