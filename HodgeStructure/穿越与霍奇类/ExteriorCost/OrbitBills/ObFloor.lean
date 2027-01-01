import ObSub

namespace FullRows
open Finset
variable {a : ℕ} {P : Tab a} {h : ℤ} (hp : Square P h)
include hp

theorem singleton (x : Word a) (hx : ∀ t, scores P x t = 0) :
    x = 0 := by
  have hs := hx none
  have hm (t : Slots a) : mask P x t = 0 := by
    have hr := hx t
    simp only [scores] at hr hs
    rw [mask] at hs
    omega
  have e := kernel P hp hm
  have hf := congrArg size e
  rw [size_exact P hp] at hf
  simp only [scores,mask] at hs
  have h0 : x.1 0 = 0 := by omega
  rw [e,h0]
  simp [solution,column,front,mass,Pi.zero_def]
  funext; simp [column]

theorem bounds (ha : 0<a) (hh : 1≤h) :
    Bounds (scores P) price (rate a h) := by
  refine ⟨?_,?_,price_pos,size_gap ha hh,singleton hp,?_⟩
  · intro t
    rcases t with _|i|i
    · simp [scores,size,mask]
    · simp [scores,size,mask,front]
    · induction i using Fin.cases with
      | zero => simp [scores,size,mask,back,step]
      | succ i => simp [scores,size,mask,back,step]
  · simp [price]
  intro x y ne hd
  have hm (t : Slots a) : mask P (x-y) t = 0 := by
    have e := hd t none
    simp only [scores,show mask P x none = 0 from rfl,show mask P y none = 0 from rfl] at e
    rw [mask_sub]
    omega
  have e := kernel P hp hm
  have hc : (x-y).1 0 ≠ 0 := by
    intro h0
    apply sub_ne_zero.mpr ne
    rw [e,h0]
    simp [solution,column,front,mass,Pi.zero_def]
    funext; simp [column]
  have q := price_sub x y
  rw [e,price_split,price_base P (by omega) hp] at q
  have r := size_gap ha hh
  have h0 : (0:ℤ) ≤ rate a h := by
    simp [Slots,Dim] at r
    omega
  exact (le_mul_of_one_le_right h0 (Int.one_le_abs hc)).trans q

end FullRows
