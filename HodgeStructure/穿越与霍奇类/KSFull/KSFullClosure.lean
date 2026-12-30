import KSFullColumns
namespace KSFull
open NineTable

theorem afterAssoc (g h k : Signed) : applyAfter (applyAfter g h) k =
    applyAfter g (applyAfter h k) := by
  funext x
  simp only [applyAfter, mul_assoc]

theorem matAfter (g h : Signed) (x y : C) :
    mat (applyAfter g h) x y = mat g x (h y).1 * (h y).2 := by
  simp [mat,applyAfter,ite_mul]
  rfl

theorem right (g h : Signed) (x y : C) :
    (h y).2 * mat g x (h y).1 = mat (applyAfter g h) x y := by
  rw [matAfter,mul_comm]

theorem left (i : V) (g : Signed) (x y : C) :
    (act i x).2 * mat g (act i x).1 y = mat (applyAfter (gamma i) g) x y := by
  rw [matAfter, ← actTranspose i]
  simp only [mat, mul_ite, ite_mul, mul_zero, zero_mul]
  by_cases h : (g y).1 = (act i x).1
  · simp [h]
  · simp [h,Ne.symm h]

theorem signedTwo (i : V) (g : Signed) (x y : C) :
    deriv2 (act i) (mat g) x y =
      mat (applyAfter (gamma i) g) x y + mat (applyAfter g (act i)) x y := by
  rw [deriv2,left,right]

theorem Jmove : ∀ i y, applyAfter complexUnit (act i) y =
    applyAfter (gamma i) complexUnit y := by decide +kernel

theorem Xmove : ∀ i y,
    (applyAfter chiS (act i) y).1 = (applyAfter (gamma i) chiS y).1 ∧
    (applyAfter chiS (act i) y).2 = -(applyAfter (gamma i) chiS y).2 := by
  decide +kernel

theorem headEq : head = mat complexUnit := funext fun x => funext (headMat x)

theorem legEq (i : V) : leg i = mat (applyAfter (gamma i) complexUnit) :=
  (fastEq i).trans (funext fun x => funext (legMat i x))

theorem lastEq : last = mat chiS := (quickLift h3).trans
  (funext fun x => funext (chiMat x))

theorem headMove (i : V) (x y : C) :
    deriv2 (act i) head x y = 2 * leg i x y := by
  rw [headEq,legEq,signedTwo,funext (Jmove i)]
  ring

theorem lastMove (i : V) (x y : C) :
    deriv2 (act i) last x y = 0 := by
  rw [lastEq,signedTwo]
  obtain ⟨ha,hb⟩ := Xmove i y
  simp only [mat,ha,hb]
  split <;> ring

theorem spinMove (i j : V) (x y : C) :
    mat (applyAfter (gamma i) (gamma j)) x y +
    mat (applyAfter (gamma j) (gamma i)) x y =
       if i = j then (-2 * metric i) * mat (diag 1) x y else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    simp only [mat,cliffSq,diag,metric]
    by_cases z : x = y <;> by_cases f : i < 2 <;> simp [z,f]
  · rw [ite_eq_right h]
    have t := cliffAnti i j y h
    simp only [mat,t.1,t.2]
    split <;> ring

theorem legMove (i j : V) (x y : C) :
    deriv2 (act i) (leg j) x y =
       if i = j then (-2 * metric i) * head x y else 0 := by
  rw [legEq,headEq,signedTwo,afterAssoc,funext (Jmove i),← afterAssoc,← afterAssoc,
    matAfter,matAfter _ complexUnit,← add_mul,spinMove]
  have hd : applyAfter (diag 1) complexUnit = complexUnit := by
    funext u
    simp [diag,applyAfter]
  rw [ite_mul,zero_mul,mul_assoc,← matAfter,hd]

end KSFull
