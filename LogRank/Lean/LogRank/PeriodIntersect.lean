module

public import LogRank.PeriodDense

/-! A short walk from a dense set meets every one of its translates by the selected subgroup. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open Module
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {h c m L d b s e r : ℕ} {f : X → G → Bool} {A : Finset X} {B S : Finset G}
variable {H : AddSubgroup G} {x : G}
variable {U : Finset G}

theorem small_factor (hd : Fintype.card G ≤ 2^b * S.card) :
    (Fintype.card G : ℝ) * (2 * ((1:ℝ)/2)^(2*(b+1))) < S.card := by
  have hu : 0 < S.card := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hd)
  have hh : (Fintype.card G : ℝ) ≤ (2:ℝ)^b * S.card := by exact_mod_cast hd
  rw [one_div,inv_pow,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
  calc
    _ ≤ 2^b * (S.card:ℝ) * 2 := mul_le_mul_of_nonneg_right hh (by norm_num)
    _ = (S.card:ℝ) * 2^(b+1) := by rw [pow_succ];ring
    _ < _ := mul_lt_mul_of_pos_left
      (pow_lt_pow_right₀ (by norm_num) (by omega)) (by positivity)

theorem overlap [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (hu : U.Nonempty) (hbal : Balanced χ H U) (hd : Fintype.card G ≤ 2^b * S.card)
    (hx : x ∈ H) :
    ∃ y, spreadMass U (b+1) S y ≠ 0 ∧ spreadMass U (b+1) S (y+x) ≠ 0 := by
  let F (y) := Matrix.of (fun _ _ : Unit => if y ∈ S then (1:ℝ) else 0)
  let P := walk U (b+1) F
  let p := spreadMass U (b+1) S
  let q := fun y => smooth (points H) P y () ()
  by_contra! hn
  have hb := disjoint_squares x p q (fixed_average hG hx P) hn
  have he : (∑ y, (p y-q y)^2) ≤ ((1:ℝ)/2)^(2*(b+1))*S.card := by
    have hl := entry_bill hG hχ hbal F (b+1) () ()
    have hs : ∑ y, (F y () ())^2 = (S.card:ℝ) := by simp [F,ite_pow]
    rw [hs] at hl
    exact hl
  have hv := Angle.cs (fun _ : G => (1:ℝ)) p
  simp only [dotProduct,one_mul,sum_const,card_univ,nsmul_eq_mul,← sq] at hv
  rw [show ∑ x, p x = (S.card:ℝ) from total_mass hu S _] at hv
  have hs := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hd)
  have ht := mul_lt_mul_of_pos_right (small_factor hd) (by positivity : (0:ℝ) < S.card)
  have h := mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_left he (by norm_num))) (Nat.cast_nonneg (α := ℝ) (Fintype.card G))
  nlinarith only [ht,h,hv]

end LogRank.Periods
