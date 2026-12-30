module

public import LogRank.DoubleMarkBound

/-! Retain both falling factorials when estimating the marked cuts and
contracting the remaining two factors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.DoubleMark

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z I : Type} [Fintype Z] [Fintype I] {d s h k N : ℕ}

theorem cuts_energy (r : ℝ) (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ)
    (hk : s+h = k) (hn : k+k ≤ N) :
    (k.descFactorial h : ℝ)^2 * ((r^h)^4 * (∑ x : Tape I h, ∑ y : Tape I h, sqMean N (fun g =>
      poly (liftT r H (cuts H f h x) s) g * poly (liftT r H (cuts H f h y) s) g))) ≤
    energy r H f k N := by
  subst k
  have ht := mark_bound hn (headSlots s h) (liftT_inv r H f (s+h))
  apply le_trans _ ht
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans ?_ (some_sum_le (fun _ => sum_nonneg fun _ _ => sqMean_nn _))
  rw [mul_sum]
  refine sum_le_sum fun x _ => le_trans ?_ (some_sum_le fun _ => sqMean_nn _)
  rw [mul_sum]
  refine sum_le_sum fun y _ => le_of_eq ?_
  have hq (u : Tape I h) (g : Option I → ℂ) :
      poly (mark (headSlots s h) (liftT r H f (s+h)) (some ∘ u)) g =
        ((r^h:ℝ):ℂ) * poly (liftT r H (cuts H f h u) s) g := by
    rw [funext (liftT_mark r H f u),poly_smul]
  simp only [hq]
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,← sqMean_smul]
  congr 1
  funext g
  rw [Complex.ofReal_pow]
  ring

theorem doubled_bound (r : ℝ) (f : Coef Z d) {G H P : Op Z d} (he : G * P = H)
    (hp : Moment.Contractive P) (hk : s+h = k) (hn : k+k ≤ N) :
    (k.descFactorial h : ℝ)^2 * ((r^h)^4 * vsq N (doubled r G H f s h)) ≤
      energy r G f k N := by
  subst H
  apply le_trans _ (cuts_energy r G f hk hn)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [vsq,Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  unfold doubled ct jets
  simp only [lift_pre]
  exact (Form.mul (F := poly (liftT r G (cuts G f h x) s))
    (G := poly (liftT r G (cuts G f h y) s)) ⟨_,rfl⟩ ⟨_,rfl⟩).contract
      (by omega : s+s ≤ N) (block_short hp)

end LogRank.Square.Fast.DoubleMark
