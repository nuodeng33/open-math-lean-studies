module

public import SignCompetition.Shape

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Polynomial SignBudget
namespace SignCompetition.Four

open SignBudget.Pencil.Compiler

/-- The six registers are 1, x and the successive products y, z, u, v.
Unbuilt registers are supplied as zeros when evaluating an operand. -/
private def combine (b : ℕ → ℝ) (x y z u v : ℝ) : ℝ :=
  b 0 + b 1 * x + b 2 * y + b 3 * z + b 4 * u + b 5 * v

private theorem step_wire (c : ℕ → ℕ → ℝ) (x : ℝ) (j : ℕ) (y : ℝ)
    (he : line j (wire x c j) (c (2*j)) * line j (wire x c j) (c (2*j+1)) = y) :
    wire x c (j+1) = fun i => if i = j+2 then y else wire x c j i := by
  funext i
  rw [wire, he]

private theorem eval_four (c : ℕ → ℕ → ℝ) (x y z u v : ℝ)
    (hy : combine (c 0) x 0 0 0 0 * combine (c 1) x 0 0 0 0 = y)
    (hz : combine (c 2) x y 0 0 0 * combine (c 3) x y 0 0 0 = z)
    (hu : combine (c 4) x y z 0 0 * combine (c 5) x y z 0 0 = u)
    (hv : combine (c 6) x y z u 0 * combine (c 7) x y z u 0 = v) :
    (program 4 (encode 4 c)).eval x = combine (c 8) x y z u v := by
  rw [program_encode]
  change evalRingHom x _ = _
  have hw : (fun j i => evalRingHom x (weights c j i)) = c := by
    funext j i
    exact eval_C
  rw [readout_map, hw, show evalRingHom x X = x from eval_X]
  have h₀ : wire x c 0 = fun i => if i = 0 then 1 else x := by funext i; rfl
  have h₁ := step_wire c x 0 y (by
    simpa [line, Finset.sum_range_succ, combine, h₀] using hy)
  have h₂ := step_wire c x 1 z (by
    simpa [line, Finset.sum_range_succ, combine, h₀, h₁] using hz)
  have h₃ := step_wire c x 2 u (by
    simpa [line, Finset.sum_range_succ, combine, h₀, h₁, h₂] using hu)
  have h₄ := step_wire c x 3 v (by
    simpa [line, Finset.sum_range_succ, combine, h₀, h₁, h₂, h₃] using hv)
  simp [readout, line, Finset.sum_range_succ, combine, h₀, h₁, h₂, h₃, h₄]

namespace Seed

/-- Express a row in the raw basis by absorbing the translation of its linear term. -/
def centered (a b₀ b₁ b₂ b₄ b₈ b₁₆ : ℝ) : ℕ → ℝ
  | 0 => b₀ + a * b₁
  | 1 => b₁
  | 2 => b₂
  | 3 => b₄
  | 4 => b₈
  | 5 => b₁₆
  | _ => 0

private theorem combine_centered (a b₀ b₁ b₂ b₄ b₈ b₁₆ x y z u v : ℝ) :
    combine (centered a b₀ b₁ b₂ b₄ b₈ b₁₆) x y z u v =
      b₀ + b₁ * (x+a) + b₂ * y + b₄ * z + b₈ * u + b₁₆ * v := by
  simp [combine, centered]
  ring

private theorem continuous_centered {T : Type*} [TopologicalSpace T]
    {a b₀ b₁ b₂ b₄ b₈ b₁₆ : T → ℝ} (i : ℕ)
    (ha : Continuous a) (h₀ : Continuous b₀) (h₁ : Continuous b₁)
    (h₂ : Continuous b₂) (h₄ : Continuous b₄) (h₈ : Continuous b₈)
    (h₁₆ : Continuous b₁₆) :
    Continuous (fun t => centered (a t) (b₀ t) (b₁ t) (b₂ t) (b₄ t) (b₈ t) (b₁₆ t) i) := by
  rcases i with _ | _ | _ | _ | _ | _ | i <;> simp only [centered] <;> fun_prop

/-- Gate three uses s = 1 and t = -α/2. -/
def third (a : ℝ) (h : Top) (α σ : ℝ) : ℕ → ℝ :=
  centered a 0 (h 5 / 2 - σ * α / 2) (h 6 / 2 + σ) 1 0 0

private def N (h : Top) (α X : ℝ) : ℝ :=
  (X^4 + (h 6 / 2 + 1) * X^2 + (h 5 / 2 - α / 2) * X) *
  (X^4 + (h 6 / 2 - 1) * X^2 + (h 5 / 2 + α / 2) * X)

private def D (h : Top) (e F G X : ℝ) : ℝ :=
  e * X^4 + (F + e * h 6 / 2) * X^2 + (G + e * h 5 / 2) * X

/-- Remove the quadratic and quartic coefficients of N and add ±D. -/
def fourth (a : ℝ) (h : Top) (α e F G σ : ℝ) : ℕ → ℝ :=
  centered a (h 0 + e^2 / 2)
    (h 1 + σ * (G + e * h 5 / 2))
    (h 2 - ((h 5 / 2)^2 - (α / 2)^2) + σ * (F + e * h 6 / 2))
    (h 4 - ((h 6 / 2)^2 - 1) + σ * e) 1 0

/-- The final row adds Q - e⁴/4 and scales the entire output by l. -/
def lastRow (l a : ℝ) (h : Top) (r : Low) (e F G : ℝ) : ℕ → ℝ :=
  centered a (l * (r 0 - e^2 * h 0 - e^4 / 4))
    (l * (r 1 - e^2 * h 1))
    (l * (r 2 - e^2 * h 2 + (G + e * h 5 / 2)^2))
    (l * (r 4 - e^2 * h 4 + (F + e * h 6 / 2)^2)) 0 l

def rows (l a : ℝ) (h : Top) (r : Low) (α e F G : ℝ) : ℕ → ℕ → ℝ
  | 0 | 1 => centered a 0 1 0 0 0 0
  | 2 | 3 => centered a 0 0 1 0 0 0
  | 4 => third a h α 1
  | 5 => third a h α (-1)
  | 6 => fourth a h α e F G 1
  | 7 => fourth a h α e F G (-1)
  | 8 => lastRow l a h r e F G
  | _ => fun _ => 0

end Seed

open Seed

/-- An explicit section in the original padded coefficient space. -/
def seed (l a : ℝ) (h : Top) (r : Low) (α e F G : ℝ) : Params 4 :=
  encode 4 (rows l a h r α e F G)

theorem continuous_seed {T : Type*} [TopologicalSpace T] {l a : T → ℝ}
    {h : T → Top} {r : T → Low} {α e F G : T → ℝ}
    (hl : Continuous l) (ha : Continuous a) (hh : Continuous h) (hr : Continuous r)
    (hα : Continuous α) (he : Continuous e) (hF : Continuous F) (hG : Continuous G) :
    Continuous (fun t => seed (l t) (a t) (h t) (r t) (α t) (e t) (F t) (G t)) := by
  apply continuous_pi
  intro k
  unfold seed encode
  generalize k.val / (4+2) = j
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  all_goals simp only [rows, third, fourth, lastRow]
  all_goals first | exact continuous_const | apply continuous_centered <;> fun_prop

private theorem fourth_eval (a : ℝ) (h : Top) (α e F G σ x : ℝ) :
    combine (fourth a h α e F G σ) x ((x+a)^2) ((x+a)^4) (N h α (x+a)) 0 =
      high h α (x+a) + e^2 / 2 + σ * D h e F G (x+a) := by
  rw [fourth, combine_centered]
  generalize x + a = X
  unfold N high D
  ring

private theorem square_correction (H e d : ℝ) :
    (H + e^2 / 2)^2 - d^2 = H^2 + (e^2 * H - d^2 + e^4 / 4) := by
  ring

private theorem lastRow_eval (l a : ℝ) (h : Top) (r : Low) (α e F G x : ℝ) :
    combine (lastRow l a h r e F G) x ((x+a)^2) ((x+a)^4) (N h α (x+a))
      ((high h α (x+a) + e^2 / 2)^2 - (D h e F G (x+a))^2) =
        l * model h r α e F G (x+a) := by
  rw [lastRow, combine_centered, square_correction, model, shape]
  generalize x + a = X
  generalize high h α X ^ 2 = W
  unfold low high D
  ring

theorem seed_eval (l a : ℝ) (h : Top) (r : Low) (α e F G x : ℝ) :
    (program 4 (seed l a h r α e F G)).eval x = l * model h r α e F G (x+a) := by
  unfold seed
  refine (eval_four _ x ((x+a)^2) ((x+a)^4) (N h α (x+a))
    ((high h α (x+a) + e^2 / 2)^2 - (D h e F G (x+a))^2)
    ?_ ?_ ?_ ?_).trans (lastRow_eval l a h r α e F G x)
  · simp only [rows, combine_centered]
    ring
  · simp only [rows, combine_centered]
    ring
  · simp only [rows, third, combine_centered]
    generalize x + a = X
    unfold N
    ring
  · simp only [rows, fourth_eval]
    ring

end SignCompetition.Four
