module
public import PencilJac.Physical
public import StagesB.Top

/-! Direct upper-slot identity in the twice-specialized ordered map.
The cleared identity works even in the quadratic coefficient algebra. -/
@[expose] public section
namespace MultiplicationBudget.PencilTwist
open StagesB
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 160000
deriving instance DecidableEq for PencilJac.Atom
variable {R : Type} [CommRing R]

def high28 (x : AffineB.Labels R) : R :=
  x 1 + 2*x 4 + x 5

theorem high28_eq (x : AffineB.Labels R) : H x 28 = high28 x := by
  have h : PencilJac.initialH 28 = [⟨28,1,[4]⟩, ⟨28,1,[5]⟩, ⟨28,1,[1]⟩, ⟨28,1,[4]⟩] := by decide +kernel
  rw [PencilJac.valueH]
  change PencilJac.value x (PencilJac.initialH 28) = high28 x
  rw [h]
  norm_num [PencilJac.value,PencilJac.word,high28]
  ring

def high24 (x : AffineB.Labels R) : R :=
  x 0 + 2*x 1*x 4 + 2*x 1*x 5 + 2*x 3 + x 4*x 4 +
  x 4*x 5 + x 7

theorem high24_eq (x : AffineB.Labels R) : H x 24 = high24 x := by
  have h : PencilJac.initialH 24 = [⟨24,1,[3]⟩, ⟨24,1,[5,1]⟩, ⟨24,1,[7]⟩, ⟨24,1,[1,4]⟩, ⟨24,1,[1,5]⟩, ⟨24,1,[0]⟩, ⟨24,1,[4,4]⟩, ⟨24,1,[4,5]⟩, ⟨24,1,[4,1]⟩, ⟨24,1,[3]⟩] := by decide +kernel
  rw [PencilJac.valueH]
  change PencilJac.value x (PencilJac.initialH 24) = high24 x
  rw [h]
  norm_num [PencilJac.value,PencilJac.word,high24]
  ring

def high25 (x : AffineB.Labels R) : R :=
  2*x 1*x 15 + 2*x 4*x 13 + 2*x 4*x 15 + 2*x 5*x 13 + x 5*x 15 +
  x 14 + 2*x 16

theorem high25_eq (x : AffineB.Labels R) : H x 25 = high25 x := by
  have h : PencilJac.initialH 25 = [⟨25,1,[16]⟩, ⟨25,1,[5,13]⟩, ⟨25,1,[13,4]⟩, ⟨25,1,[13,5]⟩, ⟨25,1,[14]⟩, ⟨25,1,[1,15]⟩, ⟨25,1,[15,4]⟩, ⟨25,1,[15,5]⟩, ⟨25,1,[15,1]⟩, ⟨25,1,[4,15]⟩, ⟨25,1,[4,13]⟩, ⟨25,1,[16]⟩] := by decide +kernel
  rw [PencilJac.valueH]
  change PencilJac.value x (PencilJac.initialH 25) = high25 x
  rw [h]
  norm_num [PencilJac.value,PencilJac.word,high25]
  ring

def high21 (x : AffineB.Labels R) : R :=
  2*x 0*x 15 + 2*x 1*x 4*x 15 + 2*x 1*x 5*x 13 + 2*x 1*x 5*x 15 + 2*x 1*x 16 +
  2*x 3*x 13 + 2*x 3*x 15 + x 4*x 4*x 13 + 2*x 4*x 5*x 13 + 2*x 4*x 14 +
  2*x 4*x 16 + 2*x 5*x 14 + x 5*x 16 + x 7*x 13 + x 7*x 15 +
  2*x 17 + x 18

theorem high21_eq (x : AffineB.Labels R) : H x 21 = high21 x := by
  have h : PencilJac.initialH 21 = [⟨21,1,[17]⟩, ⟨21,1,[5,14]⟩, ⟨21,1,[18]⟩, ⟨21,1,[13,3]⟩, ⟨21,1,[13,5,1]⟩, ⟨21,1,[13,7]⟩, ⟨21,1,[14,4]⟩, ⟨21,1,[14,5]⟩, ⟨21,1,[1,16]⟩, ⟨21,1,[1,5,13]⟩, ⟨21,1,[0,15]⟩, ⟨21,1,[15,3]⟩, ⟨21,1,[15,5,1]⟩, ⟨21,1,[15,7]⟩, ⟨21,1,[15,1,4]⟩, ⟨21,1,[15,1,5]⟩, ⟨21,1,[15,0]⟩, ⟨21,1,[4,16]⟩, ⟨21,1,[4,5,13]⟩, ⟨21,1,[4,13,4]⟩, ⟨21,1,[4,13,5]⟩, ⟨21,1,[4,14]⟩, ⟨21,1,[4,1,15]⟩, ⟨21,1,[16,4]⟩, ⟨21,1,[16,5]⟩, ⟨21,1,[16,1]⟩, ⟨21,1,[17]⟩, ⟨21,1,[3,15]⟩, ⟨21,1,[3,13]⟩] := by decide +kernel
  rw [PencilJac.valueH]
  change PencilJac.value x (PencilJac.initialH 21) = high21 x
  rw [h]
  norm_num [PencilJac.value,PencilJac.word,high21]
  ring

def high26 (x : AffineB.Labels R) : R :=
  2*x 1*x 23 + 2*x 4*x 21 + 2*x 4*x 23 + 2*x 5*x 21 + x 5*x 23 +
  x 22 + 2*x 24

theorem high26_eq (x : AffineB.Labels R) : H x 26 = high26 x := by
  have h : PencilJac.initialH 26 = [⟨26,1,[24]⟩, ⟨26,1,[5,21]⟩, ⟨26,1,[21,4]⟩, ⟨26,1,[21,5]⟩, ⟨26,1,[22]⟩, ⟨26,1,[1,23]⟩, ⟨26,1,[23,4]⟩, ⟨26,1,[23,5]⟩, ⟨26,1,[23,1]⟩, ⟨26,1,[4,23]⟩, ⟨26,1,[4,21]⟩, ⟨26,1,[24]⟩] := by decide +kernel
  rw [PencilJac.valueH]
  change PencilJac.value x (PencilJac.initialH 26) = high26 x
  rw [h]
  norm_num [PencilJac.value,PencilJac.word,high26]
  ring

def high22 (x : AffineB.Labels R) : R :=
  2*x 0*x 23 + 2*x 1*x 4*x 23 + 2*x 1*x 5*x 21 + 2*x 1*x 5*x 23 + 2*x 1*x 24 +
  2*x 3*x 21 + 2*x 3*x 23 + x 4*x 4*x 21 + 2*x 4*x 5*x 21 + 2*x 4*x 22 +
  2*x 4*x 24 + 2*x 5*x 22 + x 5*x 24 + x 7*x 21 + x 7*x 23 +
  2*x 25 + x 26

theorem high22_eq (x : AffineB.Labels R) : H x 22 = high22 x := by
  have h : PencilJac.initialH 22 = [⟨22,1,[25]⟩, ⟨22,1,[5,22]⟩, ⟨22,1,[26]⟩, ⟨22,1,[21,3]⟩, ⟨22,1,[21,5,1]⟩, ⟨22,1,[21,7]⟩, ⟨22,1,[22,4]⟩, ⟨22,1,[22,5]⟩, ⟨22,1,[1,24]⟩, ⟨22,1,[1,5,21]⟩, ⟨22,1,[0,23]⟩, ⟨22,1,[23,3]⟩, ⟨22,1,[23,5,1]⟩, ⟨22,1,[23,7]⟩, ⟨22,1,[23,1,4]⟩, ⟨22,1,[23,1,5]⟩, ⟨22,1,[23,0]⟩, ⟨22,1,[4,24]⟩, ⟨22,1,[4,5,21]⟩, ⟨22,1,[4,21,4]⟩, ⟨22,1,[4,21,5]⟩, ⟨22,1,[4,22]⟩, ⟨22,1,[4,1,23]⟩, ⟨22,1,[24,4]⟩, ⟨22,1,[24,5]⟩, ⟨22,1,[24,1]⟩, ⟨22,1,[25]⟩, ⟨22,1,[3,23]⟩, ⟨22,1,[3,21]⟩] := by decide +kernel
  rw [PencilJac.valueH]
  change PencilJac.value x (PencilJac.initialH 22) = high22 x
  rw [h]
  norm_num [PencilJac.value,PencilJac.word,high22]
  ring

def high27 (x : AffineB.Labels R) : R :=
  -4*x 13*x 21 + 4*x 13*x 23 + 4*x 15*x 21 + 2*x 15*x 23 + 3*x 29

theorem high27_eq (x : AffineB.Labels R) : H x 27 = high27 x := by
  have h : PencilJac.initialH 27 = [⟨27,1,[29]⟩, ⟨27,1,[21,15]⟩, ⟨27,1,[13,23]⟩, ⟨27,-2,[21,13]⟩, ⟨27,1,[21,15]⟩, ⟨27,1,[13,23]⟩, ⟨27,1,[29]⟩, ⟨27,1,[23,15]⟩, ⟨27,1,[23,13]⟩, ⟨27,1,[15,23]⟩, ⟨27,1,[15,21]⟩, ⟨27,1,[29]⟩, ⟨27,1,[21,15]⟩, ⟨27,1,[13,23]⟩, ⟨27,-2,[21,13]⟩] := by decide +kernel
  rw [PencilJac.valueH]
  change PencilJac.value x (PencilJac.initialH 27) = high27 x
  rw [h]
  norm_num [PencilJac.value,PencilJac.word,high27]
  ring

def high23 (x : AffineB.Labels R) : R :=
  -4*x 1*x 13*x 21 + 2*x 1*x 13*x 23 + 2*x 1*x 15*x 21 + 2*x 1*x 15*x 23 + 2*x 1*x 29 +
  -4*x 4*x 13*x 21 + 4*x 4*x 13*x 23 + 4*x 4*x 15*x 21 + 4*x 4*x 29 + 3*x 5*x 13*x 23 +
  3*x 5*x 15*x 21 + 3*x 5*x 29 + 2*x 13*x 24 + 2*x 14*x 23 + 2*x 15*x 22 +
  2*x 15*x 24 + 2*x 16*x 21 + 2*x 16*x 23 + 2*x 30

theorem high23_eq (x : AffineB.Labels R) : H x 23 = high23 x := by
  have h : PencilJac.initialH 23 = [⟨23,1,[30]⟩, ⟨23,1,[5,29]⟩, ⟨23,1,[21,16]⟩, ⟨23,1,[21,5,13]⟩, ⟨23,1,[13,24]⟩, ⟨23,1,[13,5,21]⟩, ⟨23,1,[29,4]⟩, ⟨23,1,[29,5]⟩, ⟨23,1,[14,23]⟩, ⟨23,1,[22,15]⟩, ⟨23,1,[1,29]⟩, ⟨23,1,[1,21,15]⟩, ⟨23,1,[1,13,23]⟩, ⟨23,-2,[1,21,13]⟩, ⟨23,1,[23,16]⟩, ⟨23,1,[23,5,13]⟩, ⟨23,1,[23,13,4]⟩, ⟨23,1,[23,13,5]⟩, ⟨23,1,[23,14]⟩, ⟨23,1,[23,1,15]⟩, ⟨23,1,[15,24]⟩, ⟨23,1,[15,5,21]⟩, ⟨23,1,[15,21,4]⟩, ⟨23,1,[15,21,5]⟩, ⟨23,1,[15,22]⟩, ⟨23,1,[15,1,23]⟩, ⟨23,1,[4,29]⟩, ⟨23,1,[4,21,15]⟩, ⟨23,1,[4,13,23]⟩, ⟨23,-2,[4,21,13]⟩, ⟨23,1,[4,21,15]⟩, ⟨23,1,[4,13,23]⟩, ⟨23,1,[4,29]⟩, ⟨23,1,[29,4]⟩, ⟨23,1,[29,5]⟩, ⟨23,1,[29,1]⟩, ⟨23,1,[21,15,4]⟩, ⟨23,1,[21,15,5]⟩, ⟨23,1,[21,15,1]⟩, ⟨23,1,[13,23,4]⟩, ⟨23,1,[13,23,5]⟩, ⟨23,1,[13,23,1]⟩, ⟨23,-2,[21,13,4]⟩, ⟨23,-2,[21,13,5]⟩, ⟨23,-2,[21,13,1]⟩, ⟨23,1,[24,15]⟩, ⟨23,1,[24,13]⟩, ⟨23,1,[16,23]⟩, ⟨23,1,[16,21]⟩, ⟨23,1,[30]⟩] := by decide +kernel
  rw [PencilJac.valueH]
  change PencilJac.value x (PencilJac.initialH 23) = high23 x
  rw [h]
  norm_num [PencilJac.value,PencilJac.word,high23]
  ring

def high19 (x : AffineB.Labels R) : R :=
  -4*x 0*x 13*x 21 + 2*x 0*x 13*x 23 + 2*x 0*x 15*x 21 + 2*x 0*x 15*x 23 + 2*x 0*x 29 +
  -4*x 1*x 4*x 13*x 21 + 2*x 1*x 4*x 13*x 23 + 2*x 1*x 4*x 15*x 21 + 2*x 1*x 4*x 29 + -4*x 1*x 5*x 13*x 21 +
  4*x 1*x 5*x 13*x 23 + 4*x 1*x 5*x 15*x 21 + 4*x 1*x 5*x 29 + 2*x 1*x 15*x 24 + 2*x 1*x 16*x 23 +
  2*x 1*x 30 + -4*x 3*x 13*x 21 + 4*x 3*x 13*x 23 + 4*x 3*x 15*x 21 + 4*x 3*x 29 +
  x 4*x 4*x 29 + 2*x 4*x 5*x 13*x 21 + 2*x 4*x 5*x 29 + 2*x 4*x 13*x 24 + 2*x 4*x 14*x 23 +
  2*x 4*x 15*x 22 + 2*x 4*x 16*x 21 + 2*x 4*x 30 + 2*x 5*x 13*x 22 + 2*x 5*x 13*x 24 +
  2*x 5*x 14*x 21 + 2*x 5*x 14*x 23 + 2*x 5*x 15*x 22 + 2*x 5*x 16*x 21 + x 5*x 30 +
  -2*x 7*x 13*x 21 + 2*x 7*x 13*x 23 + 2*x 7*x 15*x 21 + 2*x 7*x 29 + 2*x 13*x 25 +
  x 13*x 26 + 2*x 14*x 24 + 2*x 15*x 25 + x 15*x 26 + 2*x 16*x 22 +
  2*x 16*x 24 + 2*x 17*x 21 + 2*x 17*x 23 + x 18*x 21 + x 18*x 23

theorem high19_eq (x : AffineB.Labels R) : H x 19 = high19 x := by
  have h : PencilJac.initialH 19 = [⟨19,1,[21,17]⟩, ⟨19,1,[21,5,14]⟩, ⟨19,1,[21,18]⟩, ⟨19,1,[13,25]⟩, ⟨19,1,[13,5,22]⟩, ⟨19,1,[13,26]⟩, ⟨19,1,[29,3]⟩, ⟨19,1,[29,5,1]⟩, ⟨19,1,[29,7]⟩, ⟨19,1,[14,24]⟩, ⟨19,1,[14,5,21]⟩, ⟨19,1,[22,16]⟩, ⟨19,1,[22,5,13]⟩, ⟨19,1,[1,30]⟩, ⟨19,1,[1,5,29]⟩, ⟨19,1,[0,29]⟩, ⟨19,1,[0,21,15]⟩, ⟨19,1,[0,13,23]⟩, ⟨19,-2,[0,21,13]⟩, ⟨19,1,[23,17]⟩, ⟨19,1,[23,5,14]⟩, ⟨19,1,[23,18]⟩, ⟨19,1,[23,13,3]⟩, ⟨19,1,[23,13,5,1]⟩, ⟨19,1,[23,13,7]⟩, ⟨19,1,[23,14,4]⟩, ⟨19,1,[23,14,5]⟩, ⟨19,1,[23,1,16]⟩, ⟨19,1,[23,1,5,13]⟩, ⟨19,1,[23,0,15]⟩, ⟨19,1,[15,25]⟩, ⟨19,1,[15,5,22]⟩, ⟨19,1,[15,26]⟩, ⟨19,1,[15,21,3]⟩, ⟨19,1,[15,21,5,1]⟩, ⟨19,1,[15,21,7]⟩, ⟨19,1,[15,22,4]⟩, ⟨19,1,[15,22,5]⟩, ⟨19,1,[15,1,24]⟩, ⟨19,1,[15,1,5,21]⟩, ⟨19,1,[15,0,23]⟩, ⟨19,1,[4,30]⟩, ⟨19,1,[4,5,29]⟩, ⟨19,1,[4,21,16]⟩, ⟨19,1,[4,21,5,13]⟩, ⟨19,1,[4,13,24]⟩, ⟨19,1,[4,13,5,21]⟩, ⟨19,1,[4,29,4]⟩, ⟨19,1,[4,29,5]⟩, ⟨19,1,[4,14,23]⟩, ⟨19,1,[4,22,15]⟩, ⟨19,1,[4,1,29]⟩, ⟨19,1,[4,1,21,15]⟩, ⟨19,1,[4,1,13,23]⟩, ⟨19,-2,[4,1,21,13]⟩, ⟨19,1,[29,3]⟩, ⟨19,1,[29,5,1]⟩, ⟨19,1,[29,7]⟩, ⟨19,1,[29,1,4]⟩, ⟨19,1,[29,1,5]⟩, ⟨19,1,[29,0]⟩, ⟨19,1,[21,15,3]⟩, ⟨19,1,[21,15,5,1]⟩, ⟨19,1,[21,15,7]⟩, ⟨19,1,[21,15,1,4]⟩, ⟨19,1,[21,15,1,5]⟩, ⟨19,1,[21,15,0]⟩, ⟨19,1,[13,23,3]⟩, ⟨19,1,[13,23,5,1]⟩, ⟨19,1,[13,23,7]⟩, ⟨19,1,[13,23,1,4]⟩, ⟨19,1,[13,23,1,5]⟩, ⟨19,1,[13,23,0]⟩, ⟨19,-2,[21,13,3]⟩, ⟨19,-2,[21,13,5,1]⟩, ⟨19,-2,[21,13,7]⟩, ⟨19,-2,[21,13,1,4]⟩, ⟨19,-2,[21,13,1,5]⟩, ⟨19,-2,[21,13,0]⟩, ⟨19,1,[24,16]⟩, ⟨19,1,[24,5,13]⟩, ⟨19,1,[24,13,4]⟩, ⟨19,1,[24,13,5]⟩, ⟨19,1,[24,14]⟩, ⟨19,1,[24,1,15]⟩, ⟨19,1,[16,24]⟩, ⟨19,1,[16,5,21]⟩, ⟨19,1,[16,21,4]⟩, ⟨19,1,[16,21,5]⟩, ⟨19,1,[16,22]⟩, ⟨19,1,[16,1,23]⟩, ⟨19,1,[30,4]⟩, ⟨19,1,[30,5]⟩, ⟨19,1,[30,1]⟩, ⟨19,1,[17,23]⟩, ⟨19,1,[17,21]⟩, ⟨19,1,[25,15]⟩, ⟨19,1,[25,13]⟩, ⟨19,1,[3,29]⟩, ⟨19,1,[3,21,15]⟩, ⟨19,1,[3,13,23]⟩, ⟨19,-2,[3,21,13]⟩, ⟨19,1,[3,21,15]⟩, ⟨19,1,[3,13,23]⟩, ⟨19,1,[3,29]⟩] := by decide +kernel
  rw [PencilJac.valueH]
  change PencilJac.value x (PencilJac.initialH 19) = high19 x
  rw [h]
  norm_num [PencilJac.value,PencilJac.word,high19]
  ring

/-- The identity uses all four columns, including the mixed slot at index 19.
The two factors containing 3 are three times the two shifted coordinates. -/
theorem actual_mixed_quartic (x : AffineB.Labels R) (h₁ : H x 29 = 0) (h₂ : H x 30 = 0) :
    let y := H x
    let a := y 28
    let c := x 1
    let p := x 4
    let l := x 15
    let j := x 23
    let N := 3*(x 16-(a-2*p)*l)-y 25
    let M := 3*(x 24-(a-2*p)*j)-y 26
    6*y 19 =
      (y 27+120*l*j)*(c^2-2*c*p-2*p^2) - 4*N*M +
      (30*a*c+240*a*p-54*a^2+12*y 24)*l*j +
      6*(a-c)*(l*y 26+j*y 25) - 6*(l*y 22+j*y 21) +
      y 27*(-2*c*a+2*p*a-3*a^2+4*y 24) + 3*y 23*(c+a) + 4*y 25*y 26 := by
  rw [(direction_rows x).1] at h₁
  rw [(direction_rows x).2] at h₂
  have e₁ : x 13 = -(2*x 15) := eq_neg_of_add_eq_zero_left h₁
  have e₂ : x 21 = -(2*x 23) := eq_neg_of_add_eq_zero_left h₂
  dsimp only
  simp only [high28_eq, high24_eq, high25_eq, high21_eq, high26_eq, high22_eq, high27_eq, high23_eq, high19_eq,
    high28, high24, high25, high21, high26, high22, high27, high23, high19,e₁,e₂]
  ring

#print axioms actual_mixed_quartic
end
end MultiplicationBudget.PencilTwist
