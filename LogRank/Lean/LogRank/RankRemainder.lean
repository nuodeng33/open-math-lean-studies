module

public import LogRank.ChargeTransfer

/-! A two-part approximation on one table. Only the product of
residual rank and weighted squared error is bounded. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a : I → ℝ} {c : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

def remainder (W : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :=
  ((Matrix.of W).rank:ℝ) * expectation (W*W) p q

def Fits (f : X → Y → Bool) (L : ℕ) : Prop :=
  ∀ (b : Bool) (p : X → ℝ) (q : Y → ℝ),
    Law p → Law q → (∀ x, 0 < p x) → (∀ y, 0 < q y) →
      ∃ A, Pays p q A L ∧ remainder (yes f b - A) p q ≤ (L:ℝ)^2

omit [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J] in
theorem Lifted.remainder_le (tx : Lifted l a p) (ty : Lifted r c q)
    (W : X → Y → ℝ) :
    remainder (fun i j => W (l i) (r j)) a c ≤ 4 * remainder W p q := by
  let Z := fun i j => W (l i) (r j)
  have hm : (Matrix.of Z).rank ≤ (Matrix.of W).rank :=
    Matrix.rank_submatrix_le (Matrix.of W) l r
  have he : expectation (Z*Z) a c ≤ 4 * expectation (W*W) p q :=
    tx.expect ty _ fun i j => mul_self_nonneg (W i j)
  have hp : 0 ≤ expectation (Z*Z) a c := by
    rw [total_second tx.small ty.small]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  unfold remainder
  rw [mul_left_comm (4:ℝ)]
  exact mul_le_mul (Nat.cast_le.mpr hm) he hp (by positivity)

omit [Nonempty X] [Nonempty Y] in
theorem Fits.transfer (h : Fits f L) (l : I → X) (r : J → Y) :
    Fits (fun i j => f (l i) (r j)) (4*L) := by
  let _ := Nonempty.map l (inferInstance : Nonempty I)
  let _ := Nonempty.map r (inferInstance : Nonempty J)
  intro b a c ha hc hs ht
  obtain ⟨p,tx⟩ := lift_law l ha hs
  obtain ⟨q,ty⟩ := lift_law r hc ht
  obtain ⟨A,hA,he⟩ := h b p q tx.full ty.full tx.target ty.target
  refine ⟨fun i j => A (l i) (r j),?_,?_⟩
  · push_cast
    exact hA.transfer tx ty
  have hh := tx.remainder_le ty (yes f b-A)
  apply hh.trans
  push_cast
  nlinarith only [he,sq_nonneg (L:ℝ)]

theorem fits_of_computes (e : Computes f L) : Fits f L := by
  intro b p q hp hq h k
  refine ⟨yes f b,(pays_of_computes e b hp hq h k).mono ?_,?_⟩
  · exact mul_le_of_le_one_right (by positivity)
      ((Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num))
  simp only [remainder,sub_self,expectation,mul_zero,mass,box,Pi.zero_apply,
    sum_const_zero,zero_div]
  exact sq_nonneg _

end LogRank.Signal
