module

public import TensorFrontiers.TR10.Cubic.Upper.Scalar

/-! Multilinearity of the three-slot residual. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

theorem defect_add₁ (x x' y z : Jet) :
    defect (x + x') y z = defect x y z + defect x' y z := by
  funext i
  fin_cases i <;>
    simp [defect, rotate, prod3, turn, convolution, pack, centre, stable, direct] <;> ring

theorem defect_add₂ (x y y' z : Jet) :
    defect x (y + y') z = defect x y z + defect x y' z := by
  funext i
  fin_cases i <;>
    simp [defect, rotate, prod3, turn, convolution, pack, centre, stable, direct] <;> ring

theorem defect_add₃ (x y z z' : Jet) :
    defect x y (z + z') = defect x y z + defect x y z' := by
  funext i
  fin_cases i <;>
    simp [defect, rotate, prod3, turn, convolution, pack, centre, stable, direct] <;> ring

theorem defect_smul (a b c : ℂ) (x y z : Jet) :
    defect (a • x) (b • y) (c • z) = (a*b*c) • defect x y z := by
  funext i
  fin_cases i <;>
    simp [defect, rotate, prod3, turn, convolution, pack, centre, stable, direct] <;> ring

@[simp] theorem zero_defect₁ (y z : Jet) : defect 0 y z = 0 := by
  simpa using (defect_smul 0 1 1 0 y z)

@[simp] theorem zero_defect₂ (x z : Jet) : defect x 0 z = 0 := by
  simpa using (defect_smul 1 0 1 x 0 z)

@[simp] theorem zero_defect₃ (x y : Jet) : defect x y 0 = 0 := by
  simpa using (defect_smul 1 1 0 x y 0)

variable {ι : Type} [Fintype ι]

theorem defect_sum (X Y Z : ι → Jet) :
    defect (∑ i, X i) (∑ j, Y j) (∑ k, Z k) =
    ∑ i, ∑ j, ∑ k, defect (X i) (Y j) (Z k) := by
  let a : Jet →+ Jet := {
    toFun := fun x => defect x (∑ j, Y j) (∑ k, Z k)
    map_zero' := zero_defect₁ ..
    map_add' := fun x x' => defect_add₁ x x' _ _ }
  change a (∑ i, X i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let b : Jet →+ Jet := {
    toFun := fun y => defect (X i) y (∑ k, Z k)
    map_zero' := zero_defect₂ ..
    map_add' := fun y y' => defect_add₂ _ y y' _ }
  change b (∑ j, Y j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  let d : Jet →+ Jet := {
    toFun := fun z => defect (X i) (Y j) z
    map_zero' := zero_defect₃ ..
    map_add' := fun z z' => defect_add₃ _ _ z z' }
  exact map_sum d Z Finset.univ

def Null (x : Jet) : Prop := ∀ i : Fin 4, i ≠ 3 → x i = 0

def Same (x y : Jet) : Prop := ∀ i : Fin 4, i ≠ 3 → x i = y i

def Matches (x y z x' y' z' : Jet) : Prop :=
  (x 0 = 0 ∧ y 0 = 0 ∧ z 0 = 0 ∧ x' 0 = 0 ∧ y' 0 = 0 ∧ z' 0 = 0) ∨
  (Same x x' ∧ Same y y' ∧ Same z z') ∨ (Null x ∧ Null x') ∨
  (Null y ∧ Null y') ∨ (Null z ∧ Null z')

theorem Matches.defect_eq {x y z x' y' z' : Jet} (h : Matches x y z x' y' z') :
    defect x y z = defect x' y' z' := by
  rcases h with ⟨hx,hy,hz,hx',hy',hz'⟩ | ⟨hx,hy,hz⟩ | ⟨hx,hx'⟩ | ⟨hy,hy'⟩ | ⟨hz,hz'⟩
  · rw [defect_vanish hx hy hz, defect_vanish hx' hy' hz']
  · exact defect_agree hx hy hz
  · rw [defect_agree (x' := 0) (y' := y) (z' := z) hx (by intros; rfl) (by intros; rfl),
      defect_agree (x := x') (x' := 0) (y' := y') (z' := z') hx' (by intros; rfl) (by intros; rfl)]
    simp
  · rw [defect_agree (x' := x) (y' := 0) (z' := z) (by intros; rfl) hy (by intros; rfl),
      defect_agree (y := y') (x' := x') (y' := 0) (z' := z') (by intros; rfl) hy' (by intros; rfl)]
    simp
  · rw [defect_agree (x' := x) (y' := y) (z' := 0) (by intros; rfl) (by intros; rfl) hz,
      defect_agree (z := z') (x' := x') (y' := y') (z' := 0) (by intros; rfl) (by intros; rfl) hz']
    simp

end TensorFrontiers.TR10.Cubic.Upper
