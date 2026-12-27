module

public import LogRank.DictionaryExchange

/-! A whole column is tested with the same label at every row.
After the exchange, the independent variables split by row.
No independence assumption on the earlier answers is used. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u : ℕ}

theorem avg_mul_left {Z : Type} [Fintype Z] (w : ℝ) (f : Z → ℝ) :
    avg (fun z => w*f z) = w*avg f := by rw [avg,avg,← mul_sum,mul_div_assoc]

theorem avg_mul_right {Z : Type} [Fintype Z] (w : ℝ) (f : Z → ℝ) :
    avg (fun z => f z*w) = avg f*w := by rw [avg,avg,← sum_mul,div_mul_eq_mul_div]

theorem product_price (ht : t = 3^n*u) (k : ℕ) :
    ((1+(3^n:ℝ)⁻¹)^k / 2)^t ≤ ((4:ℝ)^u)^k / 2^t := by
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← pow_mul,Nat.mul_comm k,pow_mul,ht,pow_mul]
  have he : (1+(3^n:ℝ)⁻¹)^(3^n) ≤ 4 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using whole_power
      (by positivity : 0 < 3^n)
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) he _) _

theorem refresh_price (a : Rows t n q) (d : Dictionary t n q) (c : Rows m n q)
    (y : Label n q) (ht : t = 3^n*u) :
    avg (fun r => success a (change (spent a c y) y d r) y) ≤
      ((4:ℝ)^u)^(spent a c y).card / 2^t := by
  simp only [success_change]
  rw [avg_pi (fun i => accepts (reply a d c y i))]
  have hn (i : Fin t) : 0 ≤ avg (accepts (reply a d c y i)) :=
    div_nonneg (sum_nonneg (fun z _ => by unfold accepts; split <;> norm_num)) (by positivity)
  have hb (i : Fin t) := batch (reply a d c y i) (spent a c y) (fun j hj => by
    funext b
    unfold reply
    exact ite_eq_right hj)
  apply (prod_le_prod₀ (fun i _ => hn i) (fun i _ => hb i)).trans
  rw [prod_const,card_univ,Fintype.card_fin]
  exact product_price ht _

theorem extend_column (a : Rows t n q) (c : Rows m n q) (y : Label n q) (ht : t = 3^n*u) :
    avg (fun d => panel a d c * success a d y) ≤
      avg (fun d => panel a d c) * (((4:ℝ)^u)^(spent a c y).card / 2^t) := by
  let g (p : Dictionary t n q × Refresh t n) := panel a p.1 c * success a p.1 y
  let e := (trade_twice (t := t) (spent a c y) y).toPerm
  have he : avg g = avg (fun p => g (e p)) :=
    (avg_equiv e (fun p => g (e p)) g (fun _ => rfl)).symm
  rw [avg_prod,avg_prod] at he
  change avg (fun d => avg (fun _ : Refresh t n => panel a d c * success a d y)) =
    avg (fun d => avg (fun r => panel a (change (spent a c y) y d r) c *
      success a (change (spent a c y) y d r) y)) at he
  simp only [avg_const,panel_change] at he
  rw [he,← avg_mul_right]
  apply avg_le
  intro d
  rw [avg_mul_left]
  exact mul_le_mul_of_nonneg_left (refresh_price a d c y ht) (panel_nn _ _ _)

end LogRank.FourTree
