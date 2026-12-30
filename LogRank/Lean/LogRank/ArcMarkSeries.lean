module

public import LogRank.ArcMarkRead
public import LogRank.ArcMarkMoment

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d h : ℕ}

theorem rd_split (H P Q : Op Z d) (x y z : Key Z d → ℂ) (a b : ℂ)
    (he : z = fun i => a * applyC P x i + b * applyC Q y i)
    (f : Coef Z d) (n : ℕ) :
    rd H z f n = ∑ j ∈ range (n+1), (n.choose j:ℂ) *
      (b^j * a^(n-j) * splitRead (H*P) (H*Q) x y f j (n-j)) := by
  induction n generalizing f with
  | zero => simp [rd_zero,splitRead,mono,cuts]
  | succ n ih =>
    rw [rd_split_head H P Q x y z a b he,
      pascal n (fun j => b^j * a^(n+1-j) * splitRead (H*P) (H*Q) x y f j (n+1-j))]
    simp only [ih,mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      rw [show n+1-j = n-j+1 by have := mem_range.mp hj; omega,splitRead_first,pow_succ]
      simp only [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.add_sub_add_right,splitRead_second,pow_succ]
      simp only [mul_sum]
      exact sum_congr rfl fun _ _ => by ring

theorem series_split (P Q : Op Z d) (x y : Key Z d → ℂ) (r z a b : ℂ)
    (f : Coef Z d) (h n : ℕ) :
    series r (a*z) n (fun s => b^h * a^s * splitRead P Q x y f h s) =
      b^h * a^n * ∑ w, mono w y * series r z n (rd P x (cuts Q f h w)) := by
  simp only [series,splitRead,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s hs => sum_congr rfl fun w _ => ?_
  have hsp : a^(n-s) * a^s = a^n := by
    rw [← pow_add,Nat.sub_add_cancel (by have := mem_range.mp hs; omega)]
  unfold token
  rw [mul_pow,← hsp]
  ring

def coeff (r a b : ℝ) (P Q : Op Z d) (f : Coef Z d) (k : ℕ)
    (g : Option (Key Z d) → ℂ) (j : ℕ) (w : Tape (Key Z d) j) : ℂ :=
  ((k.choose j * a^(k-j) * (r*b)^j : ℝ) : ℂ) * jets r Q P f (k-j) j w g

theorem coeff_perm (r a b : ℝ) (P Q : Op Z d) (f : Coef Z d) (k : ℕ)
    (g : Option (Key Z d) → ℂ) (j : ℕ) (w : Tape (Key Z d) j) (σ : Perm (Fin j)) :
    coeff r a b P Q f k g j (w ∘ σ) = coeff r a b P Q f k g j w := by
  simp only [coeff,jets,cuts_perm]

theorem poly_split (H P Q : Op Z d) (r a b : ℝ) (f : Coef Z d) (k : ℕ)
    (g : Option (Key Z d) → ℂ) (y : Key Z d → ℂ) (u : Option (Key Z d) → ℂ)
    (h0 : u none = (a:ℂ) * g none)
    (he : (fun i => u (some i)) =
      fun i => (a:ℂ) * applyC P (light g) i + (b:ℂ) * applyC Q y i) :
    poly (liftT r H f k) u =
      ∑ j ∈ range (k+1), cpoly (coeff r a b (H*P) (H*Q) f k g j) y := by
  rw [lift_as_series,h0]
  simp only [funext (rd_split H P Q (light g) y (fun i => u (some i)) a b he f)]
  rw [series_binom _ _ k (fun j s =>
    (b:ℂ)^j * (a:ℂ)^s * splitRead (H*P) (H*Q) (light g) y f j s),mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [series_split]
  simp only [cpoly,coeff,jets,lift_as_series,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have hz : (k.choose j:ℂ) * j.factorial * (k-j).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial
      (show j ≤ k by have := mem_range.mp hj; omega)
  rw [← hz,mul_pow]
  have hm := fac_ne j
  unfold light
  field_simp

end LogRank.Square.Fast.Arc
