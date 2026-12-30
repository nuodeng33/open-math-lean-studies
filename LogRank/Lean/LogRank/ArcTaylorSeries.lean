module

public import LogRank.ArcTaylorShift
public import LogRank.ArcTaylorDegree

/-! Rearrange the finite Taylor series and eliminate impossible high orders. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Matrix Jet Compression
open scoped Classical
variable {Z : Type} [Fintype Z] {d s n : ℕ} {H U : Op Z d} {f : Coef Z d}

def theta (r : ℝ) (s n : ℕ) : ℝ :=
  (s.choose n : ℝ) * r^n * (s-n).descFactorial n

namespace Taylor

theorem scale (r : ℝ) (hn : 2*n ≤ s) :
    (s.factorial:ℂ) * ((r:ℂ)^n / n.factorial) =
      (theta r s n : ℂ) * (s-2*n).factorial := by
  have ha : (s.choose n:ℂ) * n.factorial * (s-n).factorial = s.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ s)
  have hb : ((s-2*n).factorial:ℂ) * (s-n).descFactorial n = (s-n).factorial := by
    rw [show s-2*n = s-n-n by omega]
    exact_mod_cast Nat.factorial_mul_descFactorial (by omega : n ≤ s-n)
  rw [theta,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
    Complex.ofReal_natCast,← ha,← hb]
  have hc := fac_ne n
  field_simp

theorem series_sum {A : Type} [Fintype A] (r z : ℂ) (s : ℕ)
    (c : A → ℂ) (F : A → ℕ → ℂ) :
    series r z s (fun i => ∑ a, c a * F a i) =
      ∑ a, c a * series r z s (F a) := by
  simp only [series,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem series_add (r z : ℂ) (H U : Op Z d) (x : Key Z d → ℂ) (f : Coef Z d) (s : ℕ) :
    series r z s (rd (H+U) x f) =
      ∑ n ∈ range (s+1), (r^n / n.factorial) *
        ∑ y : Tape (Key Z d) n, mono y x * series r z (s-n) (rd H x (cuts U f n y)) := by
  have he : rd (H+U) x f = fun i => ∑ n ∈ range (i+1), (i.choose n:ℂ) *
      ∑ y : Tape (Key Z d) n, mono y x * rd H x (cuts U f n y) (i-n) :=
    funext fun i => rd_add H U x i f
  rw [he,series_binom r z s (fun n m =>
    ∑ y : Tape (Key Z d) n, mono y x * rd H x (cuts U f n y) m)]
  refine sum_congr rfl fun n _ => ?_
  rw [series_sum _ _ _ (fun y => mono y x) (fun y => rd H x (cuts U f n y))]

theorem truncate (r z : ℂ) (H : Op Z d) (x : Key Z d → ℂ)
    (hu : ∀ i (w : Key Z d), w.val.length < 2 → U w i = 0) (hf : DegreeLE f s) :
    series r z s (rd (H+U) x f) =
      ∑ n ∈ range (s/2+1), (r^n / n.factorial) *
        ∑ y : Tape (Key Z d) n, mono y x * series r z (s-n) (rd H x (cuts U f n y)) := by
  rw [series_add]
  refine (sum_subset (range_mono (show s/2+1 ≤ s+1 by omega)) ?_).symm
  intro n _ hn
  have he (y : Tape (Key Z d) n) : cuts U f n y = 0 :=
    cuts_excess hu hf y (by rw [mem_range] at hn; omega)
  simp [he,series,rd_vanish]

end Taylor
end LogRank.Square.Fast.Arc
