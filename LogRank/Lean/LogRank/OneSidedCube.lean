module

public import LogRank.MaskedProtocol
public import LogRank.RowPacking

/-! One-sided prediction on a shattered set forces a large feature
space. Only the positive bit needs a certificate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {h n m d : ℕ} {c : ℝ}

def signedBit (b : Bool) : ℝ := if b then 1 else -1

theorem bit_sq (b : Bool) : (signedBit b)^2 = 1 := by cases b <;> norm_num [signedBit]

theorem signed_inj (b b' : Bool) : signedBit b = signedBit b' ↔ b = b' := by
  cases b <;> cases b' <;> norm_num [signedBit]

def readBit (i : Fin h) (x : Fin h → Bool) := signedBit (x i)

def bitPrice (c : ℝ) (i : Fin h) (x : Fin h → Bool) := if x i then c else 0

theorem cube_dist (x y : Fin h → Bool) :
    (defects readBit x y).card = Corners.distN x y := by
  simp only [defects,Corners.distN,readBit,ne_eq,signed_inj]
  rw [← Nat.cast_id (filter _ _).card,← sum_boole]
  simp only [ite_not]

theorem cube_side (i : Fin h) (hn : 32 ≤ (1+4*c)^n) :
    (∑ x, if readBit i x = -1 then (0:ℝ) else fair _ x / (1+4*bitPrice c i x)^n)
      ≤ 1/32 := by
  have hp := fair_law (Fin h → Bool)
  conv => rhs; rw [← hp.2,Finset.sum_div]
  apply sum_le_sum
  intro x _
  cases hx : x i
  · simp only [readBit,hx,signedBit,Bool.false_eq_true,ite_false,ite_true]
    exact div_nonneg (hp.1 x) (by norm_num)
  simp only [readBit,hx,signedBit,bitPrice,ite_true,show (1:ℝ) ≠ -1 by norm_num,ite_false]
  exact div_le_div_of_nonneg_left (hp.1 x) (by norm_num) hn

theorem cube_average (hn : 32 ≤ (1+4*c)^n) (m : ℕ) :
    within (readBit (h := 8*m)) (bitPrice c) n (m-1) := by
  refine Or.inr ⟨fun _ => -1,fun _ => by norm_num,?_⟩
  rw [sideLoss]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun i _ => cube_side
    (h := 8*m) i hn)) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  have hh : (m:ℝ) ≤ ↑(m-1:ℕ)+1 := by exact_mod_cast (by omega : m ≤ m-1+1)
  push_cast
  linarith only [hh]

def dimension (a d : ℕ) := 8*(d*height (a+1)+3)

theorem cap_cube {w : (Fin (8*m) → Bool) → Z → ℝ}
    (hm : 0 < m) (ht : 0 ≤ t) (hd : affordable w (n*t) d)
    (hn : 32 ≤ (1+4*c)^n)
    (hc : ∀ (i : Fin (8*m)) (x : Fin (8*m) → Bool),
      x i = true → Separates (kernel t w) x (readBit i) c) :
    2*m ≤ d*height (Fintype.card Z+1)+3 := by
  have he (i : Fin (8*m)) (x : Fin (8*m) → Bool) :
      Separates (kernel t w) x (readBit i) (bitPrice c i x) := by
    rw [bitPrice]
    split
    · exact hc i x ‹_›
    exact Separates.baseline (kernel_pos ht w) (g_diag _ _) _
  obtain ⟨x,hx⟩ := cluster ht hd (fun i x => bit_sq (x i)) he (cube_average hn m)
  have hs : (close readBit (m-1) x).card ≤ 2^(6*m) := by
    apply le_trans _ (Corners.ball_size x)
    apply card_le_card
    intro y hy
    have ha := (mem_filter.mp hy).2
    rw [cube_dist] at ha
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hu := hx.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (lt_two_height (Fintype.card Z+1)).le d)) hs)
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,show 8=2^3 by decide,
    ← pow_mul,← pow_add,← pow_add] at hu
  have hj := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hu
  rw [Nat.mul_comm d]
  omega

end LogRank.Angle
