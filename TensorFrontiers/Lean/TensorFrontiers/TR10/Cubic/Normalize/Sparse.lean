module

public import TensorFrontiers.TR10.Cubic.Normalize.Dual

/-!
# Sparse integer row certificates

An edge label e is recoverable if an integer combination of wheel rows
has a nonzero coefficient on e and all other remaining labels are earlier.
The checker visits only terms present in the claimed combination.
Coefficients need not be units since the conclusion is over the complex
numbers. No executable code compares complex numbers.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace TensorFrontiers.TR10.Cubic.Normalize.Sparse

variable {δ γ : Type}

/-- Sparse signed rows. Repeated edge labels are allowed. -/
abbrev Row (δ : Type) := List (ℤ × δ)

/-- Linear combination without a dense ambient vector. -/
def combine (rows : γ → Row δ) (terms : Row γ) : Row δ :=
  terms.flatMap fun j => (rows j.2).map fun x => (j.1 * x.1, x.2)

def coeff [DecidableEq δ] (r : Row δ) (e : δ) : ℤ :=
  (r.map fun x => if x.2 = e then x.1 else 0).sum

/-- Each remaining edge is the selected one, is earlier, or cancels.
The third branch matters only for repeated labels. -/
def pivot [DecidableEq δ] (level : δ → ℕ) (e : δ) (r : Row δ) : Bool :=
  decide (coeff r e ≠ 0) &&
    r.all fun a => decide (a.2 = e) || decide (level a.2 < level e) ||
      decide (coeff r a.2 = 0)

noncomputable def eval (q : δ → ℂ) (r : Row δ) : ℂ :=
  (r.map fun x => (x.1 : ℂ) * q x.2).sum

theorem eval_cons (q : δ → ℂ) (n : ℤ) (e : δ) (r : Row δ) :
    eval q ((n,e) :: r) = (n : ℂ) * q e + eval q r := by
  simp [eval]

theorem eval_append (q : δ → ℂ) (r s : Row δ) :
    eval q (r ++ s) = eval q r + eval q s := by
  simp [eval]

theorem eval_scale (q : δ → ℂ) (r : Row δ) (n : ℤ) :
    eval q (r.map fun x => (n * x.1, x.2)) = (n : ℂ) * eval q r := by
  induction r with
  | nil => simp [eval]
  | cons a r ih =>
    rcases a with ⟨m,e⟩
    simp only [List.map_cons, eval_cons, ih, Int.cast_mul, mul_add, mul_assoc]

theorem eval_combination {q : δ → ℂ} {rows : γ → Row δ}
    (h : ∀ j, eval q (rows j) = 0) (terms : Row γ) :
    eval q (combine rows terms) = 0 := by
  induction terms with
  | nil => simp [combine, eval]
  | cons a r ih =>
    rw [combine, List.flatMap_cons, eval_append, eval_scale, h, mul_zero, zero_add]
    exact ih

variable [DecidableEq δ]

theorem coeff_outside {r : Row δ} {e : δ} (h : ∀ x ∈ r, x.2 ≠ e) : coeff r e = 0 := by
  induction r with
  | nil => simp [coeff]
  | cons a r ih =>
    have ha := h a List.mem_cons_self
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [coeff, List.map_cons, List.sum_cons, ha, ite_false, zero_add]
    exact hr

theorem eval_sum [Fintype δ] (q : δ → ℂ) (r : Row δ) :
    eval q r = ∑ e, (coeff r e : ℂ) * q e := by
  induction r with
  | nil => simp [eval, coeff]
  | cons a r ih =>
    rcases a with ⟨m,i⟩
    have he (j : δ) : coeff ((m,i) :: r) j = (if i = j then m else 0) + coeff r j := by
      simp only [coeff, List.map_cons, List.sum_cons]
    rw [eval_cons, ih]
    simp only [he, Int.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Fintype.sum_eq_single i]
    · simp
    intro j hj
    simp [Ne.symm hj]

theorem pivot_sound [Fintype δ] {level : δ → ℕ} {e : δ} {r : Row δ} {q : δ → ℂ}
    (hp : pivot level e r = true) (h : eval q r = 0)
    (he : ∀ j, level j < level e → q j = 0) : q e = 0 := by
  simp only [pivot, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at hp
  have hh (j : δ) (hj : j ≠ e) : (coeff r j : ℂ) * q j = 0 := by
    by_cases hz : coeff r j = 0
    · simp [hz]
    have hm : ∃ a ∈ r, a.2 = j := by
      by_contra hn
      exact hz (coeff_outside fun a ha h' => hn ⟨a,ha,h'⟩)
    obtain ⟨a, ha, haj⟩ := hm
    have hv := hp.2 a ha
    rw [haj] at hv
    have hl := (hv.resolve_right hz).resolve_left hj
    rw [he j hl, mul_zero]
  rw [eval_sum, Fintype.sum_eq_single e hh] at h
  exact (mul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hp.1)

end TensorFrontiers.TR10.Cubic.Normalize.Sparse
