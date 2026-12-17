module

public import MAISO2ThirtyOne
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Support

@[expose] public section

/-! Theorem 3 finite Bernoulli interpolation: exact derivatives via
forward differences. Work in the centered coordinate z = 2p−1. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}


variable {p b z : ℝ} {n : ℕ}

def fd (f : ℕ → ℝ) (j : ℕ) := f (j+1)-f j

theorem avg_add (p : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    avgCount p n (fun j => f j + g j) = avgCount p n f + avgCount p n g := by
  simp only [avg_polynomial,mul_add,Finset.sum_add_distrib]

theorem avg_sub (p : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    avgCount p n (fun j => f j - g j) = avgCount p n f - avgCount p n g := by
  simp only [avg_polynomial,mul_sub,Finset.sum_sub_distrib]

theorem avg_const (p : ℝ) (n : ℕ) (c : ℝ) : avgCount p n (fun _ => c) = c := by
  simpa using avg_linear p 0 c n (fun _ => 0)

theorem avg_mul (p : ℝ) (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avgCount p n (fun j => c*f j) = c*avgCount p n f := by
  simpa using avg_linear p c 0 n f

theorem avg_fd (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    avgCount p n (fd f) =
      avgCount p n (fun j => f (j+1)) - avgCount p n f :=
  avg_sub p n (fun j => f (j+1)) f

theorem avg_deriv (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    HasDerivAt (fun q => avgCount q (n+1) f) (((n:ℝ)+1)*avgCount p n (fd f)) p := by
  induction n generalizing f with
  | zero =>
    have h := (((hasDerivAt_id' p).const_sub 1).mul_const (f 0)).add
      ((hasDerivAt_id' p).mul_const (f 1))
    convert h using 1
    · funext q
      simp [avgCount]
    · simp [avgCount,fd]
      ring
  | succ n ih =>
    have h := (((hasDerivAt_id' p).const_sub 1).mul (ih f)).add
      ((hasDerivAt_id' p).mul (ih (fun j => f (j+1))))
    convert h using 1
    · funext q
      rw [avgCount]
      rfl
    · change ((↑(n+1:ℕ):ℝ)+1)*avgCount p (n+1) (fd f) = _
      rw [show (↑(n+1:ℕ):ℝ) = n+1 by push_cast;rfl,
        show (n+1+1:ℝ)*avgCount p (n+1) (fd f) =
          (n+1:ℝ)*((1-p)*avgCount p n (fd f)+p*avgCount p n (fun j => fd f (j+1))) +
          avgCount p (n+1) (fd f) by rw [avgCount];ring]
      rw [avg_fd p (n+1)]
      change _ = -1*avgCount p (n+1) f + (1-p)*(((n:ℝ)+1)*avgCount p n (fd f)) +
        (1*avgCount p (n+1) (fun j => f (j+1)) +
          p*(((n:ℝ)+1)*avgCount p n (fun j => fd f (j+1))))
      ring

def coinAt (b z : ℝ) := (1+b*z)/2

theorem coin_mem (hb : b ∈ Ioc (0:ℝ) 1) (hz : |z| ≤ 1) :
    coinAt b z ∈ Icc (0:ℝ) 1 := by
  have h : |b*z| ≤ 1 := by rw [abs_mul,abs_of_pos hb.1];exact (mul_le_of_le_one_right hb.1.le hz).trans hb.2
  unfold coinAt;constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

theorem read_deriv (b z : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    HasDerivAt (fun t => avgCount (coinAt b t) (n+1) f)
      ((((n:ℝ)+1)*b/2)*avgCount (coinAt b z) n (fd f)) z := by
  have h : HasDerivAt (coinAt b) (b/2) z := by
    convert ((((hasDerivAt_id' z).const_mul b).const_add 1).div_const 2) using 1
    all_goals first | rfl | ring
  convert (avg_deriv (coinAt b z) n f).comp z h using 1
  · rfl
  · ring

#print axioms read_deriv

theorem avg_var (hp : p ∈ Icc (0:ℝ) 1) (n : ℕ) (s : ℝ) :
    avgCount p n (fun k => (s+k-n*p)^2) ≤ s^2+(n:ℝ) := by
  induction n generalizing s with
  | zero => simp [avgCount]
  | succ n ih =>
    have hx := mul_le_mul_of_nonneg_left (ih (s-p)) (sub_nonneg.mpr hp.2)
    have hy := mul_le_mul_of_nonneg_left (ih (s+1-p)) hp.1
    rw [avgCount]
    push_cast
    rw [show (fun k : ℕ => (s+k-(n+1)*p)^2) =
      fun k : ℕ => (s-p+(k:ℝ)-n*p)^2 by funext k;ring]
    rw [show (fun k : ℕ => (s+((k:ℝ)+1)-(n+1)*p)^2) =
      fun k : ℕ => (s+1-p+(k:ℝ)-n*p)^2 by funext k;ring]
    linarith only [hx,hy,sq_nonneg (p-1/2)]

theorem avg_compare (hp : p ∈ Icc (0:ℝ) 1) {f : ℕ → ℝ} {q d a : ℝ}
    (hd : 0 ≤ d) (he : ∀ k, |f k-q| ≤ a+d*((k:ℝ)-n*p)^2) :
    |avgCount p n f-q| ≤ a+d*(n:ℝ) := by
  let r := fun k : ℕ => a+d*((k:ℝ)-n*p)^2
  have h1 := avg_var hp n 0
  simp only [zero_add,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at h1
  have hl := avg_mono hp n (f:=fun k => q-r k) (g:=f)
    (fun k _ => by unfold r;linarith only [(abs_le.mp (he k)).1])
  have hu := avg_mono hp n (f:=f) (g:=fun k => q+r k)
    (fun k _ => by unfold r;linarith only [(abs_le.mp (he k)).2])
  rw [avg_sub,avg_const] at hl
  rw [avg_add,avg_const] at hu
  have hr : avgCount p n r ≤ a + d*n := by
    unfold r
    rw [avg_add,avg_const,avg_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hd)
  rw [abs_le]; constructor <;> linarith

#print axioms avg_compare

end
end MAIS.O2.Scalar
