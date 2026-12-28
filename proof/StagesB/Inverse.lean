module

public import StagesB.Output

/-! There is no divisibility restriction on the two translations.
The inverse on arbitrary targets translates both axes with the opposite signs. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open AffineB
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 48000

variable {R : Type} [CommRing R] (y : Labels R) (s t : R)

lemma fixed_value (n : ℕ) :
    value (moveY y s t) (4*n+0) = value y (4*n+0) := by
  rw [value,value]
  split
  · next h =>
      let j : Fin 31 := ⟨4*n+0,h⟩
      have he : j.val%4 = 0 := by dsimp [j];omega
      change moveY y s t j = y j
      simp only [moveY,he]
  rfl

lemma linear_value₁ {n : ℕ} (h : 4*n+1 < 31) :
    value (moveY y s t) (4*n+1) = value y (4*n+1) +
      s * (value y (4*(n+1)+0)*(↑(n+1) : R)) := by
  let j : Fin 31 := ⟨4*n+1,h⟩
  have he : j.val%4 = 1 := by dsimp [j];omega
  have hd : j.val/4 = n := by dsimp [j];omega
  rw [value,value,dite_eq_left h,dite_eq_left h]
  change moveY y s t j = y j + _
  simp only [moveY,he,hd]

lemma linear_value₂ {n : ℕ} (h : 4*n+2 < 31) :
    value (moveY y s t) (4*n+2) = value y (4*n+2) +
      t * (value y (4*(n+1)+0)*(↑(n+1) : R)) := by
  let j : Fin 31 := ⟨4*n+2,h⟩
  have he : j.val%4 = 2 := by dsimp [j];omega
  have hd : j.val/4 = n := by dsimp [j];omega
  rw [value,value,dite_eq_left h,dite_eq_left h]
  change moveY y s t j = y j + _
  simp only [moveY,he,hd]

lemma target_back : moveY (moveY y s t) (-s) (-t) = y := by
  funext j
  have hm : j.val%4 = 0 ∨ j.val%4 = 1 ∨ j.val%4 = 2 ∨ j.val%4 = 3 := by omega
  rcases hm with e|e|e|e
  · simp only [moveY,e]
  · simp only [moveY,e,fixed_value];ring
  · simp only [moveY,e,fixed_value];ring
  have b := linear_value₁ y s t (n := j.val/4+1) (by omega)
  have c := linear_value₂ y s t (n := j.val/4+1) (by omega)
  simp only [moveY,e,fixed_value,b,c]
  ring

def transfer : Points H y ≃ Points H (moveY y s t) where
  toFun x := ⟨move x.val s t,by rw [translation,x.property]⟩
  invFun x := ⟨move x.val (-s) (-t),by rw [translation,x.property,target_back]⟩
  left_inv x := Subtype.ext (move_back x.val s t)
  right_inv x := Subtype.ext (by simpa using move_back x.val (-s) (-t))

lemma translation_head :
    moveY y s t 29 = y 29+8*s ∧ moveY y s t 30 = y 30+8*t := by
  constructor <;> norm_num [moveY,value] <;> ring

end
end MultiplicationBudget.StagesB
