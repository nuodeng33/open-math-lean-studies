module

public import TensorFrontiers.TR19.Reduction.Transfer

/-! Sharpness for an arbitrary positive prefix reduces to the smaller tensor ratio and the odd three-mode criterion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q d : ℕ}

namespace Reduction


/-- Fixing one argument of a length-preserving multilinear map preserves
the property. -/
theorem Preserves.tail {L : List ℕ} (h : Preserves (a :: L) k) (ha : 0 < a) :
    Preserves L k := by
  obtain ⟨f,hf⟩ := h
  let i : Fin a := ⟨0,ha⟩
  refine ⟨restrict a (shape L) f (basis i), fun x hx => ?_⟩
  erw [value_restrict]
  exact hf _ ((Extension.unit_args a (shape L) _ _).mpr ⟨vs_basis i,hx⟩)

theorem Preserves.drop_prefix {L L' : List ℕ} (h : Preserves (L ++ L') k)
    (hL : ∀ i ∈ L, 0 < i) : Preserves L' k := by
  induction L with
  | nil => exact h
  | cons a L ih =>
    obtain ⟨ha,hL'⟩ := List.forall_mem_cons.mp hL
    exact ih (Preserves.tail h ha) hL'

theorem no_odd_square (ha : 2 ≤ a) (hk : Odd k) : ¬Preserves [a,k] k := by
  intro h
  have hL : ∀ i ∈ [a,k], 0 < i := by
    simp only [List.forall_mem_cons]
    exact ⟨by omega,hk.pos,fun _ hi => (List.not_mem_nil hi).elim⟩
  have he : tau ![a,k,k] = 1 / Real.sqrt ((a:ℝ)*k) := by
    have hh := (preserves_iff [a,k] hL hk.pos).mp h
    rw [List.prod_cons,List.prod_cons,List.prod_nil,mul_one,Nat.cast_mul] at hh
    exact hh
  have hlt : a * (k - 1 : ℝ) + 1 < a * (k : ℝ) := by
    have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hp := limit_pos a hk.pos
  have hh := one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hp)
    (Real.sqrt_lt_sqrt hp.le hlt)
  exact hh.not_ge ((tau_odd_lower a k (by omega) hk).trans_eq he)

end Reduction

open Reduction

theorem tau_odd_reduction_lower (L : List ℕ) (k p : ℕ)
    (hL : ∀ i ∈ L, 0 < i) (hk : 0 < k) (hp : Odd p) :
    1 / Real.sqrt ((L.prod : ℝ) * (k * (p - 1 : ℝ) + 1)) ≤
      tau (prependMany L ![k,p,p]) :=
  (sharp L hL (Square.dims_pos hk hp.pos) (limit_pos k hp.pos)
    (allowance_bound hk hp)).1

/-- The sharpness test factors into two tensor problems. The second
asks whether the prefix variables support a length-preserving multilinear
map to dimension k. -/
theorem tau_odd_reduction (L : List ℕ) (k p : ℕ)
    (hL : ∀ i ∈ L, 0 < i) (hk : 0 < k) (hp : Odd p) :
    tau (prependMany L ![k,p,p]) =
      1 / Real.sqrt ((L.prod : ℝ) * (k * (p - 1 : ℝ) + 1)) ↔
    tau ![k,p,p] = 1 / Real.sqrt (k * (p - 1 : ℝ) + 1) ∧
      tau (prependMany L ![k]) = 1 / Real.sqrt (L.prod : ℝ) := by
  change tau (prependMany L ![k,p,p]) = 1 / Real.sqrt (L.prod * allowance k p) ↔ _
  rw [← tightPrefix_iff L hL hk hp, ← preserves_iff L hL hk]
  exact ⟨separate hL hk hp, fun h => compose_map hk hp h.1 h.2⟩

/-- The explicit neighboring-dimension criterion plus one elementary
dimension-bound test for a shorter format. -/
theorem tau_odd_reduction_iff (L : List ℕ) (k p : ℕ)
    (hL : ∀ i ∈ L, 0 < i) (hk : 0 < k) (hp : Odd p) (hp2 : 2 ≤ p) :
    tau (prependMany L ![k,p,p]) =
      1 / Real.sqrt ((L.prod : ℝ) * (k * (p - 1 : ℝ) + 1)) ↔
    k ≤ max (rho (p-1)) (rho (p+1)) ∧
      tau (prependMany L ![k]) = 1 / Real.sqrt (L.prod : ℝ) := by
  rw [tau_odd_reduction L k p hL hk hp,tau_odd_sharp_iff k p hk hp hp2]

theorem tau_odd_reduction_strict (L : List ℕ) (k p : ℕ)
    (hL : ∀ i ∈ L, 0 < i) (hk : 0 < k) (hp : Odd p) (hp2 : 2 ≤ p) :
    1 / Real.sqrt ((L.prod : ℝ) * (k * (p - 1 : ℝ) + 1)) <
      tau (prependMany L ![k,p,p]) ↔
    max (rho (p-1)) (rho (p+1)) < k ∨
      1 / Real.sqrt (L.prod : ℝ) < tau (prependMany L ![k]) := by
  have hl := tau_odd_reduction_lower L k p hL hk hp
  have hs := (sharp L hL (unary_pos hk) zero_lt_one (unary_bound hk)).1
  rw [mul_one] at hs
  have h₁ := tau_odd_reduction_iff L k p hL hk hp hp2
  rw [lt_iff_le_and_ne, and_iff_right hl, ne_eq, eq_comm, h₁, not_and_or, not_le,
    lt_iff_le_and_ne (a := 1 / Real.sqrt (L.prod : ℝ)), and_iff_right hs]
  exact or_congr Iff.rfl (not_congr eq_comm)

/-- A strict obstruction in every order at least five. For an odd cube
of odd side greater than one take a = k = p, with any further prefix. -/
theorem tau_odd_double_strict (L : List ℕ) (a k p : ℕ) (hL : ∀ i ∈ L, 0 < i)
    (ha : 2 ≤ a) (hk : Odd k) (hp : Odd p) :
    1 / Real.sqrt (((L ++ [a,k]).prod : ℝ) * (k * (p - 1 : ℝ) + 1)) <
      tau (prependMany (L ++ [a,k]) ![k,p,p]) := by
  have ht : ∀ i ∈ L ++ [a,k], 0 < i := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact hL _ hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · omega
    · exact hk.pos
  apply lt_of_le_of_ne (tau_odd_reduction_lower _ _ _ ht hk.pos hp)
  intro he
  have hx := ((tau_odd_reduction _ _ _ ht hk.pos hp).mp he.symm).2
  have hf := (preserves_iff _ ht hk.pos).mpr hx
  exact no_odd_square ha hk (hf.drop_prefix hL)

end TensorFrontiers.TR19
