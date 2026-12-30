module

public import LogRank.RelayGridMean

/-! Tensorization of even-grid moments, and the Walsh expansion for
the equality of two full bit words. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RelayGrid

open Finset Grid Signal FourTree LogRank.Positive

variable {X Y : Type} {T s : ℕ}

def addr (f : X → Y → Bool) (x : Fin s → X) (y : Fin s → Y) : Fin s → Bool :=
  fun i => f (x i) (y i)

def letter (d b : Bool) : ℝ := if d then sign b else 1

def charWord (d z : Fin s → Bool) : ℝ := ∏ i, letter (d i) (z i)

def factor (d : Bool) : ℝ := if d then 3/4 else 1

theorem factor_nonneg (d : Bool) : 0 ≤ factor d := by
  cases d <;> norm_num [factor]

theorem abs_charWord (d z : Fin s → Bool) : |charWord d z| = 1 := by
  have h (a b : Bool) : |letter a b| = 1 := by
    cases a <;> cases b <;> norm_num [letter,sign]
  simp only [charWord,abs_prod,h,prod_const_one]

theorem word_eq (z w : Fin s → Bool) :
    (if z = w then (1:ℝ) else 0) = avg (fun d => charWord d z * charWord d w) := by
  have h (u v : Bool) :
      avg (fun d => letter d u * letter d v) = if u = v then (1:ℝ) else 0 := by
    cases u <;> cases v <;>
      norm_num [avg,Fintype.sum_bool,Fintype.card_bool,letter,sign]
  unfold charWord
  simp only [← prod_mul_distrib]
  rw [avg_pi (fun i d => letter d (z i) * letter d (w i))]
  simp only [h]
  split
  next he => simp [he]
  next hn =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

theorem factor_avg (s : ℕ) :
    avg (fun d : Fin s → Bool => ∏ i, factor (d i)) = (7/8:ℝ)^s := by
  rw [ParityGrid.powers]
  congr 1
  norm_num [avg,Fintype.sum_bool,Fintype.card_bool,factor]

variable [Fintype X] [Fintype Y]

theorem panel_tensor (F : Fin s → X → Y → ℝ) (T : ℕ) :
    panel (fun (x : Fin s → X) (y : Fin s → Y) => ∏ i, F i (x i) (y i)) T =
      ∏ i, panel (F i) T := by
  let G (i : Fin s) (c : Fin T → Y) := (avg fun x => ∏ j, F i x (c j))^T
  change _ = ∏ i, avg (G i)
  rw [← avg_pi G]
  apply avg_equiv (Equiv.piComm (fun (_ : Fin T) (_ : Fin s) => Y))
  intro c
  have h (x : Fin s → X) :
      (∏ j, ∏ i, F i (x i) (c j i)) = ∏ i, ∏ j, F i (x i) (c j i) := prod_comm
  simp only [h]
  rw [avg_pi (fun i x => ∏ j, F i x (c j i)),← prod_pow]
  rfl

theorem one_bit [Nonempty X] [Nonempty Y] {f : X → Y → Bool}
    (hT : 4 ≤ T) (hM : (2:ℝ)^(T*T) * ParityGrid.moment f T ≤ 2^T) (d : Bool) :
    panel (fun x y => letter d (f x y)) T ≤ factor d ^ (T*T) := by
  cases d
  · simp [panel,letter,factor,avg_const]
  change ParityGrid.moment f T ≤ (3/4:ℝ)^(T*T)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(T*T))
  apply hM.trans
  rw [← mul_pow,pow_mul]
  exact pow_le_pow_left₀ (by norm_num)
    (le_trans (by norm_num : (2:ℝ) ≤ (2*(3/4:ℝ))^4)
      (pow_le_pow_right₀ (by norm_num) hT)) T

theorem word_panel [Nonempty X] [Nonempty Y] {f : X → Y → Bool}
    (hT : 4 ≤ T) (he : Even T)
    (hM : (2:ℝ)^(T*T) * ParityGrid.moment f T ≤ 2^T) (d : Fin s → Bool) :
    panel (fun x y => charWord d (addr f x y)) T ≤ (∏ i, factor (d i))^(T*T) := by
  unfold charWord addr
  rw [panel_tensor (fun i x y => letter (d i) (f x y)),← prod_pow]
  exact prod_le_prod₀ (fun _ _ => mean_nonneg fun _ => he.pow_nonneg _)
    (fun i _ => one_bit hT hM (d i))

end LogRank.RelayGrid
