module

public import LogRank.OrbitCurve

/-! At an input sensitive to every coordinate, the endpoint
derivative counts those coordinates. Chebyshev extremality gives
a square bound for this count. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Orbit

open Finset Matrix Module
variable {n d k : ℕ}

open Polynomial Polynomial.Chebyshev

def base (n : ℕ) : Cube n := fun _ => false
def toggle (i : Fin n) : Cube n := fun j => decide (j=i)

theorem endpoint (f : Cube n → ℝ) : (curve f).eval 1 = f (base n) := by
  induction n with
  | zero =>
    rw [curve,eval_C,show (Fin.elim0 : Cube 0) = base 0 from Subsingleton.elim _ _]
  | succ n ih =>
    have he : (Fin.cons false (base n) : Cube (n+1)) = base (n+1) := by
      funext i
      cases i using Fin.cases <;> simp [base]
    simpa only [curve,weight,eval_add,eval_mul,eval_sub,eval_one,eval_X,
      sub_self,mul_zero,zero_mul,add_zero,piece,he] using ih (piece f false)

theorem curve_range {f : Cube n → ℝ} (h : ∀ z, f z ∈ Set.Icc (0:ℝ) 1)
    (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) : (curve f).eval x ∈ Set.Icc (0:ℝ) 1 := by
  induction n with
  | zero => simpa only [curve,eval_C] using h Fin.elim0
  | succ n ih =>
    have ht (b : Bool) := ih (f := piece f b) (fun z => h _)
    have hw : weight.eval x ∈ Set.Icc (0:ℝ) 1 := by
      rw [weight,eval_mul,eval_C,eval_sub,eval_one,eval_X]
      exact ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
    have hu := sub_nonneg.mpr hw.2
    rw [curve,eval_add,eval_mul,eval_sub]
    exact ⟨by nlinarith only [mul_nonneg hu (ht false).1,mul_nonneg hw.1 (ht true).1],
      by nlinarith only [mul_nonneg hu (sub_nonneg.mpr (ht false).2),
        mul_nonneg hw.1 (sub_nonneg.mpr (ht true).2)]⟩

theorem sensitivity {f : Cube n → ℝ} (h : f (base n) = 1)
    (hs : ∀ i, f (toggle i) = 0) : 2*(derivative (curve f)).eval 1 = n := by
  induction n with
  | zero => simp [curve]
  | succ n ih =>
    have ha : piece f false (base n) = 1 := by
      have he : (Fin.cons false (base n) : Cube (n+1)) = base (n+1) := by
        funext j; cases j using Fin.cases <;> simp [base]
      rw [piece,he,h]
    have hb : piece f true (base n) = 0 := by
      have he : (Fin.cons true (base n) : Cube (n+1)) = toggle 0 := by
        funext j; cases j using Fin.cases <;> simp [base,toggle]
      rw [piece,he,hs]
    have hc (i : Fin n) : piece f false (toggle i) = 0 := by
      have he : (Fin.cons false (toggle i) : Cube (n+1)) = toggle i.succ := by
        funext j; cases j using Fin.cases <;> simp [toggle,(Fin.succ_ne_zero i).symm]
      rw [piece,he,hs]
    have hd := ih ha hc
    rw [curve,map_add,derivative_mul]
    simp only [eval_add,eval_mul,eval_sub,endpoint,ha,hb,weight,
      derivative_C_mul,map_sub,derivative_one,derivative_X,eval_C,eval_one,eval_X,eval_zero]
    push_cast
    linarith

theorem sensitivity_rank {f : Cube n → ℝ} (hf : ∀ z, f z ∈ Set.Icc (0:ℝ) 1)
    (h : f (base n) = 1) (hs : ∀ i, f (toggle i) = 0) (hr : (orbit f).rank < 2^(d+1)) :
    n ≤ d^2 := by
  let P := C (2:ℝ)*curve f-1
  have hd : P.degree ≤ d := by
    have hu : P.natDegree ≤ d := (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (curve_deg hr)) (by simp))
    exact degree_le_natDegree.trans (by exact_mod_cast hu)
  have hb (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) : |P.eval x| ≤ 1 := by
    rw [show P = C (2:ℝ)*curve f-1 by rfl,eval_sub,eval_mul,eval_C,eval_one,abs_le]
    have hh := curve_range hf x hx
    exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  have hx := eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) le_rfl hd hb
  simp only [Function.iterate_one,P,map_sub,derivative_C_mul,derivative_one,sub_zero,
    T_derivative_eq_U,eval_mul,eval_intCast,U_eval_one,eval_C,sensitivity h hs] at hx
  push_cast at hx
  rw [sq]
  exact_mod_cast (show (n:ℝ) ≤ d*d by linarith)

end LogRank.Orbit
