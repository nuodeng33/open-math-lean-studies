import SlotBatch

noncomputable section
open Finset
namespace SlotCharge

theorem pairPay {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : a + 1 ≤ x) (hy : b + 1 ≤ y) :
    a+b+1 ≤ x*y := by
  have hh := mul_le_mul hx hy (by linarith) (by linarith)
  nlinarith [mul_nonneg ha hb]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def energy (z : ι → ι → ℝ) : ℝ := (∑ i, ∑ j, if i = j then 0 else z i j)/2

theorem smallBound (x : ι → ℝ) (z : ι → ι → ℝ)
    (hm : 4 ≤ Fintype.card ι) (hx : ∀ i, 0 ≤ x i)
    (hz : ∀ i j, i ≠ j → x i + x j ≤ z i j) :
    3 * (∑ i, x i) ≤ energy z := by
  have h (i j : ι) : (x i + x j) - (if i = j then 2*x i else 0) ≤
      (if i = j then 0 else z i j) := by
    by_cases e : i = j
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl]
      linarith
    · simp [e,hz i j e]
  have g := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => h i j))
  have h1 : 0 ≤ ∑ i, x i := sum_nonneg (fun i _ => hx i)
  have h2 : (4:ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
  simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,
    card_univ,nsmul_eq_mul, ← Finset.mul_sum] at g
  unfold energy
  linarith [mul_le_mul_of_nonneg_right h2 h1]

theorem smallTransfer {X P : Type} [Fintype X] [Fintype P]
    (cost : X → ℝ) (need : X → ι → ℝ) (offer : P → ι → ℝ)
    (z : P → ι → ι → ℝ) (hm : 4 ≤ Fintype.card ι)
    (hn : ∀ x, cost x ≤ 3 * ∑ i, need x i)
    (hh : ∀ i, ∑ x, need x i ≤ ∑ p, offer p i)
    (hp : ∀ p i, 0 ≤ offer p i)
    (hz : ∀ p i j, i ≠ j → offer p i + offer p j ≤ z p i j) :
    ∑ x, cost x ≤ ∑ p, energy (z p) := by
  calc
    _ ≤ ∑ x, 3 * ∑ i, need x i := sum_le_sum (fun x _ => hn x)
    _ = 3 * ∑ i, ∑ x, need x i := by rw [← Finset.mul_sum,sum_comm]
    _ ≤ 3 * ∑ i, ∑ p, offer p i := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hh i)) (by norm_num)
    _ = ∑ p, 3 * ∑ i, offer p i := by rw [sum_comm,Finset.mul_sum]
    _ ≤ _ := sum_le_sum (fun p _ => smallBound _ _ hm (hp p) (hz p))

end SlotCharge
