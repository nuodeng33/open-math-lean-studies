module

public import LogRank.BrookWickPoly

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

omit [Fintype I] in
def prefixed (i : I) (V : Tape I n → ℝ) (x : Tape I (n+1)) : ℝ :=
  if i = x 0 then V (Match.tail x) else 0

omit [Fintype I] in
theorem prefixed_cons (i j : I) (V : Tape I n → ℝ) (x : Tape I n) :
    prefixed i V (Match.cons j x) = if i = j then V x else 0 := by
  simp [prefixed]

theorem poly_prefixed (i : I) (V : Tape I n → ℝ) :
    poly (prefixed i V) = variableAt i * poly V := by
  funext g
  rw [poly_cons]
  have he (j : I) : poly (fun y => prefixed i V (Match.cons j y)) g =
      if i = j then poly V g else 0 := by
    by_cases h : i = j
    · simp only [prefixed_cons,h,ite_true]
    simp [prefixed_cons,h,poly]
  simp only [he,mul_ite,mul_zero,Fintype.sum_ite_eq,variableAt,Pi.mul_apply]

theorem dot_prefixed (i : I) (V : Tape I n → ℝ) (U : Tape I (n+1) → ℝ) :
    prefixed i V ⬝ᵥ U = V ⬝ᵥ (fun x => U (Match.cons i x)) := by
  rw [dotProduct,Match.sum_cons]
  simp only [prefixed_cons,ite_mul,zero_mul,← ite_sum_zero,Fintype.sum_ite_eq,dotProduct]

theorem part_adjoint_poly (i : I) {U : Tape I n → ℝ} (V : Tape I m → ℝ)
    (hu : Invariant U) (hn : n ≤ d) (hm : m+1 ≤ d) :
    bracket d (part i (poly U)) (poly V) =
      bracket d (poly U) (variableAt i * poly V) := by
  rw [← poly_prefixed]
  cases n with
  | zero =>
    rw [bracket_poly_zero hn hm (by omega),poly_empty,part_const,bracket_zero_left]
  | succ n =>
    rw [part_poly i hu,
      show ((n:ℂ)+1) = (((n:ℝ)+1:ℝ):ℂ) by simp,bracket_smul_left]
    by_cases h : n = m
    · subst m
      rw [bracket_symm d _ (poly V),bracket_poly_right (by omega) (inv_cons hu i),
        bracket_symm d _ (poly (prefixed i V)),bracket_poly_right hn hu,dot_prefixed,
        Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
    rw [bracket_poly_zero (by omega) (by omega) h,mul_zero,bracket_poly_zero hn hm (by omega)]

theorem part_adjoint (i : I) (hf : Within k F) (hg : Within m G)
    (hk : k ≤ d) (hm : m+1 ≤ d) :
    bracket d (part i F) G = bracket d F (variableAt i * G) := by
  induction hf with
  | form hn hu =>
    obtain ⟨U,hU,rfl⟩ := hu.rep
    induction hg with
    | form hl hv =>
      obtain ⟨V,rfl⟩ := hv
      exact part_adjoint_poly i V hU (hn.trans hk) (by omega)
    | add hy hz iy iz =>
      rw [mul_add,bracket_add_right,bracket_add_right,iy,iz]
  | add hy hz iy iz =>
    rw [part_add i hy hz,bracket_add_left,bracket_add_left,iy,iz]

theorem creation_adjoint (i : I) (hf : Within k F) (hg : Within m G)
    (hk : k+1 ≤ d) (hm : m ≤ d) :
    bracket d (variableAt i * F) G = bracket d F (part i G) := by
  rw [bracket_symm,← part_adjoint i hg hf hm hk,bracket_symm]

end LogRank.Square.Fast.Brook
