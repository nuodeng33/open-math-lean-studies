import ObFloor

namespace FullRows
open Finset
variable {a : ℕ}

def cap (a : ℕ) : Word a := (0,0,1)

theorem size_sub (x y : Word a) : size (x-y) = size x - size y := by
  simp only [size,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,sum_sub_distrib]
  ring

theorem score_sub (P : Tab a) (x y : Word a) (t : Slots a) :
    scores P (x-y) t = scores P x t - scores P y t := by
  simp only [scores,size_sub,mask_sub]
  ring

theorem cap_sum (P : Tab a) : ∑ t, scores P (0-cap a) t = -1 := by
  have hn : scores P (0-cap a) none = -1 := by simp [scores,size,mask,cap]
  have hi (i : Dim a) : scores P (0-cap a) (some (.inl i)) = -1 := by
    simp [scores,size,mask,cap,front]
  have hj (i : Dim a) : scores P (0-cap a) (some (.inr i)) = 1 := by
    induction i using Fin.cases with
    | zero => simp [scores,size,mask,cap,back,step]
    | succ i => simp [scores,size,mask,cap,back,step]
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  simp only [hn,hi,hj,sum_const,card_univ,nsmul_eq_mul]
  ring

variable {P : Tab a} {h : ℤ} (hp : Square P h)
include hp

theorem cap_cost (ha : 0<a) (hh : 1≤h) :
    price (solution P h 1 - cap a) = rate a h - 1 := by
  have ht := mul_le_mul hh (mass_pos (h:=h) (by omega) ha) (by decide) (by omega)
  rw [← price_base P (by omega) hp]
  simp [price,solution,cap,-abs_mul]
  rw [abs_of_nonneg (show 0 ≤ h*mass (column a h 1) - 1 by omega),
    abs_of_nonneg (show 0 ≤ h*mass (column a h 1) by omega)]
  omega

theorem realize (ha : 0<a) (hh : 1≤h) :
    ∃ z : Slots a → Word a,
      clear (fun i t => scores P (z i) t) ∧
      (∃ i j, z i ≠ z j) ∧
      ∑ i, price (z i) = rate a h + Fintype.card (Slots a) - 2 := by
  have e (t : Slots a) : scores P (solution P h 1 - cap a) t =
      1 + scores P (0 - cap a) t := by
    rw [score_sub, score_sub, (bounds hp ha hh).read_zero]
    rw [scores,size_exact P hp,exact_mask P hp]
    ring
  obtain ⟨u,v,w⟩ := marked none e (cap_sum P) (cap_cost hp ha hh)
    (by simp [price,cap])
  exact ⟨_,u,⟨none,some (.inl 0),v _ (by simp)⟩,w⟩

end FullRows
