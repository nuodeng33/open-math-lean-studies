module

public import LogRank.ArcMarkSeries
public import LogRank.ArcMarkJoint
public import LogRank.ArcMarkRates

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J] {d h k N : ℕ}

theorem poly_left (J : Type) [Fintype J] (T : Tape I k → ℝ) :
    Form k (fun g : I ⊕ J → ℂ => poly T (g ∘ Sum.inl)) := by
  induction k with
  | zero =>
    refine ⟨fun _ => T default,?_⟩
    funext g
    simp [poly,mono]
  | succ k ih =>
    let X : I ⊕ J → (I ⊕ J → ℂ) → ℂ :=
      Sum.elim (fun i g => poly (fun x => T (Match.cons i x)) (g ∘ Sum.inl)) (fun _ _ => 0)
    have hx (i) : Form k (X i) := by
      cases i with
      | inl i => exact ih _
      | inr j => exact Form.zero _
    have he : (fun g : I ⊕ J → ℂ => poly T (g ∘ Sum.inl)) = putVar X := by
      funext g
      rw [poly_cons,putVar,Fintype.sum_sum_type]
      simp [X]
    rw [he]
    exact put_form hx

def feed (r a b : ℝ) (H P Q : Op Z d) (f : Coef Z d) (k : ℕ)
    (g : Option (Key Z d) ⊕ Key Z d → ℂ) : ℂ :=
  poly (liftT r H f k) (applyC (doubleInput P Q a b) g ∘ Sum.inl)

theorem feed_bound (r a b : ℝ) (H P Q : Op Z d) (f : Coef Z d) (hk : k+k ≤ N)
    (hc : Moment.Contractive (doubleInput P Q a b)) :
    sqMean N (fun g => feed r a b H P Q f k g * feed r a b H P Q f k g) ≤
       energy r H f k N := by
  have hs := poly_left (Key Z d) (liftT r H f k)
  refine ((hs.mul hs).contract hk hc).trans_eq ?_
  exact sqMean_left (J := Key Z d) (fun g =>
    poly (liftT r H f k) g * poly (liftT r H f k) g)

theorem feed_series (r a b : ℝ) (H P Q : Op Z d) (f : Coef Z d) (k : ℕ)
    (g : Option (Key Z d) → ℂ) (y : Key Z d → ℂ) :
    feed r a b H P Q f k (Sum.elim g y) =
      ∑ j ∈ range (k+1), cpoly (coeff r a b (H*P) (H*Q) f k g j) y :=
  poly_split H P Q r a b f k g y _ (input_none P Q a b g y)
    (funext (input_linear P Q a b g y))

theorem coeff_weight (r a b : ℝ) (P Q : Op Z d) (f : Coef Z d) (k h : ℕ)
    (g : Option (Key Z d) → ℂ) :
    ((h.factorial:ℝ) * ∑ x, Complex.normSq (coeff r a b P Q f k g h x))^2 =
      markRate a b k h ^ 2 * ((k.descFactorial h:ℝ)^2 *
        ((r^h)^4 * ce (fun p => doubled r Q P f (k-h) h p g))) := by
  let v := fun x => jets r Q P f (k-h) h x g
  have he : ce (fun p => doubled r Q P f (k-h) h p g) = ce v * ce v := ce_ct v v
  rw [he,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  simp only [coeff,map_mul,Complex.normSq_ofReal,← mul_sum]
  unfold markRate
  rw [mul_pow,show (a^2)^(k-h) = (a^(k-h))^2 by rw [← pow_mul,Nat.mul_comm,pow_mul],
    show (b^2)^h = (b^h)^2 by rw [← pow_mul,Nat.mul_comm,pow_mul]]
  unfold ce v
  simp only [mul_pow]
  ring

theorem feed_lower (r a b : ℝ) (H P Q : Op Z d) (f : Coef Z d) (hh : h ≤ k) (hk : k ≤ N) :
    markRate a b k h ^ 2 * ((k.descFactorial h:ℝ)^2 *
      ((r^h)^4 * vsq N (doubled r (H*Q) (H*P) f (k-h) h))) ≤
    sqMean N (fun g => feed r a b H P Q f k g * feed r a b H P Q f k g) := by
  rw [sqMean_prod,vsq_ce]
  simp only [mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp only [feed_series]
  have hl := coefficient_fourth hh hk (coeff r a b (H*P) (H*Q) f k (coord x))
    (coeff_perm _ _ _ _ _ _ _ _)
  rw [coeff_weight] at hl
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hl (prob_nn x))

theorem marked (r a b : ℝ) (H P Q : Op Z d) (f : Coef Z d) (hh : h ≤ k) (hk : k+k ≤ N)
    (hc : Moment.Contractive (doubleInput P Q a b)) :
    markRate a b k h ^ 2 * ((k.descFactorial h:ℝ)^2 *
      ((r^h)^4 * vsq N (doubled r (H*Q) (H*P) f (k-h) h))) ≤
      energy r H f k N :=
  (feed_lower r a b H P Q f hh (by omega)).trans (feed_bound r a b H P Q f hk hc)

end LogRank.Square.Fast.Arc
