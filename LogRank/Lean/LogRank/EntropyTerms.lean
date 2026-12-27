module

public import LogRank.InteractionSquare

/-! A finite sum of nonnegative product terms. Each coefficient
pays the sum of the two relative entropies, multiplied by the
coefficient itself. Signed one-input terms are free. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

/-- Densities in this product are relative to the two reference laws. -/
def atom (p : X → ℝ) (q : Y → ℝ) (u : X → ℝ) (v : Y → ℝ) :=
  pair (u / p) (v / q)

/-- An explicit finite representation with total charge at most c.
Neither the number of terms nor the sum of coefficients is capped. -/
inductive Pays (p : X → ℝ) (q : Y → ℝ) : (X → Y → ℝ) → ℝ → Prop
  | offset (A : X → ℝ) (B : Y → ℝ) : Pays p q (fun i j => A i + B j) 0
  | term {u : X → ℝ} {v : Y → ℝ} {a : ℝ} (hu : Law u) (hv : Law v) (ha : 0 ≤ a) :
      Pays p q (a • atom p q u v) (a * (relative u p + relative v q))
  | add {S T : X → Y → ℝ} {c d : ℝ} (h : Pays p q S c) (k : Pays p q T d) :
      Pays p q (S+T) (c+d)
  | mono {S : X → Y → ℝ} {c d : ℝ} (h : Pays p q S c) (hk : c ≤ d) :
      Pays p q S d

variable {Z : X → Y → ℝ} {c : ℝ}

omit [Nonempty X] [Nonempty Y] in
theorem Pays.zero (p : X → ℝ) (q : Y → ℝ) : Pays p q 0 0 := by
  have he : (0 : X → Y → ℝ) = (fun _ _ => (0 : ℝ) + 0) := by funext x y; exact (zero_add _).symm
  rw [he]
  exact .offset (fun _ => 0) (fun _ => 0)

omit [Nonempty X] [Nonempty Y] in
theorem Pays.scale (e : Pays p q Z c) {t : ℝ} (ht : 0 ≤ t) : Pays p q (t • Z) (t*c) := by
  induction e with
  | offset A B =>
    rw [mul_zero]
    have he : t • (fun i j => A i + B j) =
        (fun i j => t*A i + t*B j) := by funext i j; exact mul_add _ _ _
    rw [he]
    exact .offset _ _
  | term hu hv ha =>
    rw [smul_smul,← mul_assoc]
    exact .term hu hv (mul_nonneg ht ha)
  | add _ _ h k =>
    rw [smul_add,mul_add]
    exact h.add k
  | mono _ he h => exact h.mono (mul_le_mul_of_nonneg_left he ht)

omit [Nonempty X] [Nonempty Y] in
theorem atom_value (h : ∀ x, 0 < p x) (k : ∀ y, 0 < q y)
    (u : X → ℝ) (v : Y → ℝ) (W : X → Y → ℝ) :
    expectation (atom p q u v * W) p q = expectation W u v := by
  have he : pair p q * (atom p q u v * W) = pair u v * W := by
    funext x y
    simp only [atom,pair,Pi.mul_apply,Pi.div_apply]
    field_simp [(h x).ne',(k y).ne']
  rw [expectation,he,expectation]

end LogRank.Signal
