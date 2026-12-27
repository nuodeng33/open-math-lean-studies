module

public import LogRank.AgreementGraph

/-! Force either value of the directed answer separately in each
row. Up to 3^n u rows may be tested with one new label. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p d a : ℕ}

set_option synthInstance.maxSize 2048

def eqBit (a b : Bool) : ℝ := if a=b then 1 else 0

theorem eqBit_nn (a b : Bool) : 0 ≤ eqBit a b := by unfold eqBit; split <;> norm_num

def test (x : Leaf n → Bool → Bool) (b : Bool) (z : Leaf n → Bool) :=
  eqBit (tree n fun k => x k (z k)) b

theorem test_price (u : Leaf n → Bool → Bool) (B : Finset (Leaf n))
    (h : ∀ i ∉ B, u i = id) (b : Bool) :
    avg (test u b) ≤ (1+(3^n:ℝ)⁻¹)^B.card / 2 := by
  cases b with
  | true => exact batch u B h
  | false =>
    have he (z : Leaf n → Bool) : test u false z = -1 * accepts u z + 1 := by
      unfold test eqBit accepts
      cases tree n (fun k => u k (z k)) <;> norm_num
    rw [funext he,avg_affine]
    have hv (i : Leaf n) : |avg (fun b => sign (u i b))| ≤ if i ∈ B then (1:ℝ) else 0 := by
      by_cases he : i ∈ B
      · rw [ite_eq_left he,avg,Fintype.sum_bool,Fintype.card_bool]
        cases h₁ : u i true <;> cases h₂ : u i false <;> norm_num [sign]
      rw [ite_eq_right he,h i he]
      norm_num [avg,Fintype.sum_bool,sign]
    have hm := (influence u).trans (sum_le_sum (s := univ) (fun i _ => hv i))
    rw [sum_boole,filter_mem_eq_inter,univ_inter] at hm
    have hs : -bias u ≤ B.card * (3^n:ℝ)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
      exact (mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)).trans hm
    have ht := one_add_mul_le_pow
      (le_trans (by norm_num : (-2:ℝ) ≤ 0) (show 0 ≤ (3^n:ℝ)⁻¹ by positivity)) B.card
    linarith only [hs,ht,acceptance u]

def request (a : Rows t n q) (d : Dictionary t n q) (y : Label n q) (b : Fin t → Bool) :=
  ∏ i, eqBit (answer (a i) (d i) y) (b i)

theorem variable_price (ht : t ≤ 3^n*u) (k : ℕ) :
    ((1+(3^n:ℝ)⁻¹)^k / 2)^t ≤ ((4:ℝ)^u)^k / 2^t := by
  have he := product_price (t := 3^n*u) (n := n) rfl k
  rw [div_pow,div_le_div_iff_of_pos_right (by positivity)] at he
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (pow_le_pow_right₀ (one_le_pow₀ (by simp : 1 ≤ 1+(3^n:ℝ)⁻¹)) ht).trans he

theorem request_bound (a : Rows t n q) (d : Dictionary t n q)
    (y : Label n q) (b : Fin t → Bool) (ht : t ≤ 3^n*u) :
    avg (fun r => request a (change (spent a a y) y d r) y b) ≤
      ((4:ℝ)^u)^(spent a a y).card / 2^t := by
  have hd (r : Refresh t n) (i : Fin t) (j : Leaf n) :
      (decide (a i j = y j) || change (spent a a y) y d r i j (y j)) =
        reply a d a y i j (r i j) := by
    by_cases h : j ∈ spent a a y
    · unfold change reply
      rw [ite_eq_right (fun z => z.1 h),ite_eq_left h]
    have hu : a i j ≠ y j := fun he => h (from_row a a y j i he)
    unfold change reply
    rw [ite_eq_left ⟨h,rfl⟩,ite_eq_right h]
    simp [hu]
  simp only [request,answer,hd]
  change avg (fun r : Refresh t n => ∏ i, test (reply a d a y i) (b i) (r i)) ≤ _
  rw [avg_pi (fun i => test (reply a d a y i) (b i))]
  have hn (i : Fin t) : 0 ≤ avg (test (reply a d a y i) (b i)) :=
    div_nonneg (sum_nonneg fun _ _ => eqBit_nn _ _) (by positivity)
  have hb (i : Fin t) := test_price (reply a d a y i) (spent a a y) (fun j hj => by
    funext b
    unfold reply
    exact ite_eq_right hj) (b i)
  apply (prod_le_prod₀ (fun i _ => hn i) (fun i _ => hb i)).trans
  rw [prod_const,card_univ,Fintype.card_fin]
  exact variable_price ht _

end LogRank.FourTree
