module

public import LogRank.FastInvPascal
public import LogRank.FastInvPowers

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {a b m n : ℕ}

theorem triangle (F : ℕ → ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ range (n+1), ∑ a ∈ range (j+1), F a (j-a)) =
      ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1), F a b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun a => ∑ b ∈ range (n+1-a+1), F a b),
      sum_range_succ (fun a => F a (n+1-a))]
    simp only [Nat.sub_self,zero_add,range_one,sum_singleton,← add_assoc]
    rw [← sum_add_distrib]
    refine congrArg (· + _) (sum_congr rfl fun a ha => ?_)
    rw [show n+1-a = n-a+1 by have := mem_range.mp ha; omega,sum_range_succ (fun b => F a b) (n-a+1)]

def token (r z : ℂ) (n a : ℕ) := r^a * z^(n-a) / a.factorial

def series (r z : ℂ) (n : ℕ) (F : ℕ → ℂ) := ∑ a ∈ range (n+1), token r z n a * F a

theorem fac_ne (n : ℕ) : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n

theorem token_choose (r z : ℂ) (ha : a ≤ b) (hb : b ≤ n) :
    token r z n b * (b.choose a:ℂ) =
      (r^a / a.factorial) * token r z (n-a) (b-a) := by
  have he : (b.choose a:ℂ) * a.factorial * (b-a).factorial = b.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha
  unfold token
  rw [show n-a-(b-a) = n-b by omega]
  have h₁ := fac_ne b
  have h₂ := fac_ne a
  have h₃ := fac_ne (b-a)
  field_simp
  rw [← he,show r^b = r^a*r^(b-a) by rw [← pow_add,Nat.add_sub_of_le ha]]
  ring

theorem series_binom (r z : ℂ) (n : ℕ) (F : ℕ → ℕ → ℂ) :
    series r z n (fun j => ∑ a ∈ range (j+1), (j.choose a:ℂ) * F a (j-a)) =
      ∑ a ∈ range (n+1), (r^a / a.factorial) * series r z (n-a) (F a) := by
  simp only [series,mul_sum]
  rw [← triangle (fun a b => (r^a / a.factorial) * (token r z (n-a) b * F a b))]
  refine sum_congr rfl fun j hj => sum_congr rfl fun a ha => ?_
  rw [← mul_assoc,token_choose r z (by have := mem_range.mp ha; omega)
    (by have := mem_range.mp hj; omega),mul_assoc]

theorem series_extend (r z : ℂ) (F : ℕ → ℂ) (hm : m ≤ n) (hf : ∀ i, m < i → F i = 0) :
    series r z n F = z^(n-m) * series r z m F := by
  rw [series,series,mul_sum]
  refine (sum_subset (range_mono (Nat.succ_le_succ hm)) ?_).symm.trans ?_
  · intro i _ hi
    rw [hf i (by rw [mem_range] at hi; omega),mul_zero]
  refine sum_congr rfl fun i hi => ?_
  unfold token
  rw [show n-i = n-m+(m-i) by have := mem_range.mp hi; omega,pow_add]
  ring

theorem series_pair (r z : ℂ) (F G : ℕ → ℂ) (hm : m+m ≤ n)
    (hf : ∀ i, m < i → F i = 0) (hg : ∀ i, m < i → G i = 0) :
    series r z n (fun j => ∑ a ∈ range (j+1), (j.choose a:ℂ) * (F a * G (j-a))) =
      z^(n-(m+m)) * (series r z m F * series r z m G) := by
  rw [series_binom r z n (fun a b => F a * G b)]
  conv_rhs => rw [series,sum_mul,mul_sum]
  refine (sum_subset (range_mono (Nat.succ_le_succ (by omega : m ≤ n))) ?_).symm.trans ?_
  · intro i _ hi
    simp [hf i (by rw [mem_range] at hi; omega),series]
  refine sum_congr rfl fun i hi => ?_
  have him : i ≤ m := by have := mem_range.mp hi; omega
  rw [show series r z (n-i) (fun b => F i * G b) = F i * series r z (n-i) G by
    simp only [series,mul_sum]; exact sum_congr rfl fun _ _ => by ring]
  rw [series_extend r z G (by omega) hg,show n-i-m = n-(m+m)+(m-i) by omega,pow_add]
  unfold token
  ring

variable {Z : Type} [Fintype Z] {d : ℕ}

theorem lift_as_series (r : ℝ) (H : Op Z d) (f : Coef Z d) (n : ℕ)
    (g : Option (Key Z d) → ℂ) :
    poly (liftT r H f n) g =
    (n.factorial:ℂ) * series r (g none) n (rd H (fun i => g (some i)) f) := by
  change poly (band (fun s => r^s * (n-s).factorial) H f n) g = _
  rw [band_poly,series,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have he : (n.choose s:ℂ) * s.factorial * (n-s).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by have := mem_range.mp hs; omega : s ≤ n)
  rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,token,rd,← he]
  have hh := fac_ne s
  field_simp

end LogRank.Square.Fast
