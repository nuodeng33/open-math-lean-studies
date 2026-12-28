module

public import SignBudget.LagCircuit

@[expose] public section

/-!
# Bounded reciprocal correction by residual squaring
-/

set_option autoImplicit false
open Polynomial
noncomputable section
namespace SignBudget.Lag

def improve (B U : Poly) : ℕ → Poly
  | 0 => U
  | k+1 => let y := improve B U k; y * (C 2 - B*y)

theorem improve_built {m : ℕ} {B U : Poly} {S : Pool}
    (hs : Built m S) (hb : B ∈ S) (hu : U ∈ S) (k : ℕ) :
    ∃ T, Built (m+2*k) T ∧ S ≤ T ∧ improve B U k ∈ T := by
  induction k with
  | zero => exact ⟨_,hs,le_rfl,hu⟩
  | succ k ih =>
    obtain ⟨T,ht,hst,hy⟩ := ih
    have hh := ht.gate (hst hb) hy
    have hm := hh.gate (old hy _ _) (Submodule.sub_mem _
      (hh.const_mem 2) (made _ _ _))
    rw [show m+2*(k+1)=m+2*k+1+1 by omega]
    exact ⟨_,hm, fun _ z => old (old (hst z) _ _) _ _,made _ _ _⟩

theorem residual_square (B U : Poly) (x : ℝ) (k : ℕ) :
    1-B.eval x*(improve B U k).eval x =
      (1-B.eval x*U.eval x)^(2^k : ℕ) := by
  induction k with
  | zero => simp [improve]
  | succ k ih =>
    rw [improve,pow_succ 2 k,pow_mul,← ih]
    simp only [eval_mul,eval_C,eval_sub]
    ring

theorem reciprocal_bound {n : ℕ} {z : ℝ} (hn : 0 < n)
    (h₁ : ((n:ℝ))⁻¹ ≤ z) (h₂ : z ≤ 1) :
    0 ≤ (1-z)^n ∧ (1-z)^n ≤ 1/2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < z := (inv_pos.mpr hn').trans_le h₁
  have hnz := (inv_le_iff_one_le_mul₀ hn').mp h₁
  have hlow : 2 ≤ (1+z)^n := by
    linarith [one_add_mul_le_pow (show -2 ≤ z by linarith) n]
  have hprod : (1-z)^n*(1+z)^n ≤ 1 := by
    rw [←mul_pow]
    exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr h₂) (by positivity)) (by nlinarith)
  have hpos : 0 ≤ (1-z)^n := pow_nonneg (sub_nonneg.mpr h₂) _
  exact ⟨hpos,by linarith [mul_le_mul_of_nonneg_left hlow hpos]⟩

def normalize (h : ℕ) (B Z : Poly) := improve B (C ((2:ℝ)^h)⁻¹*Z) (2*h)

theorem normalize_built {m : ℕ} {B Z : Poly} {S : Pool}
    (hs : Built m S) (hb : B ∈ S) (hz : Z ∈ S) (h : ℕ) :
    ∃ T, Built (m+4*h) T ∧ S ≤ T ∧ normalize h B Z ∈ T := by
  rw [show m+4*h=m+2*(2*h) by omega]
  exact improve_built hs hb (scale _ hz) (2*h)

theorem normalize_good {h : ℕ} {B Z : Poly} {x : ℝ}
    (h₁ : ((2:ℝ)^h)⁻¹ ≤ B.eval x * Z.eval x)
    (h₂ : B.eval x * Z.eval x ≤ (2:ℝ)^h) :
    1/2 ≤ B.eval x * (normalize h B Z).eval x ∧
      B.eval x * (normalize h B Z).eval x ≤ 1 := by
  let U := C ((2:ℝ)^h)⁻¹ * Z
  have he : B.eval x * U.eval x = (B.eval x * Z.eval x) * ((2:ℝ)^h)⁻¹ := by
    unfold U
    rw [eval_mul,eval_C]
    ring
  have ha : ((↑(2^(2*h):ℕ):ℝ))⁻¹ ≤ B.eval x * U.eval x := by
    rw [he]
    push_cast
    rw [mul_comm 2 h,pow_mul,sq,mul_inv_rev]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  have hb : B.eval x * U.eval x ≤ 1 := by
    rw [he,←div_eq_mul_inv,div_le_one (by positivity)]
    exact h₂
  obtain ⟨hl,hr⟩ := reciprocal_bound (by positivity) ha hb
  rw [← residual_square] at hl hr
  change 1/2 ≤ B.eval x*(improve B U (2*h)).eval x ∧
    B.eval x*(improve B U (2*h)).eval x ≤ 1
  constructor <;> linarith


end SignBudget.Lag
